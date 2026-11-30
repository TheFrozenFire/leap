import Probe.Mutual
import Probe.Decode

/-!
# Evaluator Vertical-Cut Contracts (`ideas/kernel-contract.md`, `ideas/kernel-refinement.md` §§2–4)

Typed postconditions for one returning call across the vertical cut of the 178-definition
mutual evaluator block, bundled as `CutContract W : MutualTuple → Prop` together with its
CCPO admissibility proof `admissible_CutContract`.
-/

namespace Probe

open Aeneas Aeneas.Std Result
open Metalean
open Probe.Mutual

/-! ### Flat-CPO admissibility for `Aeneas.Result` -/

section
unseal Result
theorem admissible_result_ok {α : Type _} (P : α → Prop) :
    @Lean.Order.admissible (Result α) inferInstance
      (fun r => ∀ a, r = Result.ok a → P a) := by
  intro c hchain hmem a ha
  exact hmem (Result.ok a) (Aeneas.Data.Coinductive.ITree.csup_ret_mem hchain ha) a rfl
end

theorem admissible_pi_prop {α : Type _} {β : Type _} {iβ : Lean.Order.CCPO β}
    {P : α → β → Prop}
    (h : ∀ a, @Lean.Order.admissible β iβ (P a)) :
    @Lean.Order.admissible β iβ (fun x => ∀ a, P a x) := by
  intro c hc hmem a
  exact h a c hc (fun x hx => hmem x hx a)

theorem admissible_imp_const {β : Type _} {iβ : Lean.Order.CCPO β}
    {Q : Prop} {P : β → Prop}
    (h : Q → @Lean.Order.admissible β iβ P) :
    @Lean.Order.admissible β iβ (fun x => Q → P x) := by
  intro c hc hmem hq
  exact h hq c hc (fun x hx => hmem x hx hq)

theorem admissible_and {β : Type _} [Lean.Order.CCPO β]
    {P Q : β → Prop}
    (hP : @Lean.Order.admissible β _ P)
    (hQ : @Lean.Order.admissible β _ Q) :
    @Lean.Order.admissible β _ (fun x => P x ∧ Q x) := by
  intro c hc hmem
  exact ⟨hP c hc (fun x hx => (hmem x hx).1), hQ c hc (fun x hx => (hmem x hx).2)⟩

/-! ### Universe-equality soundness hypothesis (already proved in `LeapRefinement/Levels/Compare.lean`) -/

def LevelEqSound (W : EvalWorld) : Prop :=
  ∀ (levels : Kernel.verified_arena.Arena Kernel.level_ast.Univ) (a b : U32)
    (u v : Level W.ps.length),
    Kernel.verified_universe.equivalent levels a b = Result.ok true →
    UnivDenotes (arenaCell levels) W.ps W.hnodup a u →
    UnivDenotes (arenaCell levels) W.ps W.hnodup b v →
    u = v

/-! ### Static metadata well-formedness (Lemma 2) -/

def MetaWF (W : EvalWorld) (metas : Nat → Option Kernel.scope_backend.Meta) : Prop :=
  ∀ (e : U32) (m : Kernel.scope_backend.Meta),
    metas e.val = some m →
    (m.key_support = .Closed → ∀ i, ¬ LooseIn W.nodes e i) ∧
    (m.key_support = .Masked → ∀ i, LooseIn W.nodes e i →
      i < 64 ∧ ((m.support_or_bound.val >>> i) % 2) = 1) ∧
    (∀ mask : U64, Kernel.scope_backend.Meta.mask m = Result.ok mask →
      (mask &&& 1#u64) = 0#u64 → ¬ LooseIn W.nodes e 0)

/-! ### Environment representation & typing bundles -/

def EnvBoundRep (W : EvalWorld) (s : Kernel.nbe.Store)
    {n : Nat} (Γ : Ctx W.ζ W.ps.length 0 n)
    (env : Kernel.nbe.EnvId) (k : Nat) (e : U32)
    (σ : Subst W.ζ W.ps.length k n) : Prop :=
  ∀ i : Fin k, LooseIn W.nodes e (k - 1 - i.val) →
    (∃ u, EnvChainGet s.envs.val env (k - 1 - i.val) u ∧ u ≠ Kernel.nbe.UNUSED) ∧
    (∀ u, EnvChainGet s.envs.val env (k - 1 - i.val) u → RepR W s Γ u (σ i))

def EnvBoundTyped (W : EvalWorld) (s : Kernel.nbe.Store)
    {n : Nat} (Γ : Ctx W.ζ W.ps.length 0 n)
    (env : Kernel.nbe.EnvId) (k : Nat) (e : U32)
    (σ : Subst W.ζ W.ps.length k n) : Prop :=
  ∀ i : Fin k, LooseIn W.nodes e (k - 1 - i.val) →
    ∀ u, EnvChainGet s.envs.val env (k - 1 - i.val) u →
      ∃ (hu : u.val < s.vals.val.length) (lvl : U32) (ty : Kernel.nbe.V) (hlvl : lvl.val < n),
        (s.vals.val[u.val]'hu).val = .Neutral (.Var lvl ty) 0#u32 ∧
        σ i = .var ⟨lvl.val, hlvl⟩ ∧
        RepR W s Γ ty (Ctx.get ⟨lvl.val, hlvl⟩ Γ)

/-- Vertical-cut key-environment compatibility: every compound `Lam`/`Pi` node reachable from `e`
has `key_support = .Closed` (so `fast_key_env` resolves directly to `ROOT`), or `key_support = .Masked`
matching the current environment's presence bitmask (no `prune`/`sparse_key` needed). -/
def CutKeyOK (metas : Nat → Option Kernel.scope_backend.Meta)
    (nodes : Nat → Option Kernel.expr_ast.Node) (e : U32) : Prop :=
  ∀ (m : Kernel.scope_backend.Meta),
    metas e.val = some m →
    (match nodes e.val with
     | some (.Lam _ _) | some (.Pi _ _) => m.key_support = .Closed
     | _ => True)

/-- Deep version of `CutKeyOK` for every subexpression of `e`. -/
inductive CutExprClosedComp (metas : Nat → Option Kernel.scope_backend.Meta)
    (nodes : Nat → Option Kernel.expr_ast.Node) : Nat → U32 → Prop where
  | bound {bd : Nat} {e idx : U32} : nodes e.val = some (.Bound idx) → CutExprClosedComp metas nodes bd e
  | sort {bd : Nat} {e l : U32} : nodes e.val = some (.«Sort» l) → CutExprClosedComp metas nodes bd e
  | lam {bd : Nat} {e t b : U32} :
      nodes e.val = some (.Lam t b) →
      (∃ m, metas e.val = some m ∧ m.key_support = .Closed) →
      CutExprClosedComp metas nodes bd t →
      CutExprClosedComp metas nodes bd b →
      CutExprClosedComp metas nodes (bd + 1) e
  | pi {bd : Nat} {e t b : U32} :
      nodes e.val = some (.Pi t b) →
      (∃ m, metas e.val = some m ∧ m.key_support = .Closed) →
      CutExprClosedComp metas nodes bd t →
      CutExprClosedComp metas nodes bd b →
      CutExprClosedComp metas nodes (bd + 1) e

/-! ### Value shape helpers -/

def IsSortVal (s : Kernel.nbe.Store) (v : Kernel.nbe.V) : Prop :=
  ∃ (hv : v.val < s.vals.val.length) (l : U32), (s.vals.val[v.val]'hv).val = .«Sort» l

def IsPiVal (s : Kernel.nbe.Store) (v : Kernel.nbe.V) : Prop :=
  ∃ (hv : v.val < s.vals.val.length),
    match (s.vals.val[v.val]'hv).val with
    | .Pi _ _ _ | .LamType _ _ _ => True
    | _ => False

def IsVarVal (s : Kernel.nbe.Store) (v : Kernel.nbe.V) : Prop :=
  ∃ (hv : v.val < s.vals.val.length) (lvl : U32) (ty : Kernel.nbe.V),
    (s.vals.val[v.val]'hv).val = .Neutral (.Var lvl ty) 0#u32

def IsCutWhnfVal (s : Kernel.nbe.Store) (v : Kernel.nbe.V) : Prop :=
  ∃ (hv : v.val < s.vals.val.length),
    match (s.vals.val[v.val]'hv).val with
    | .«Sort» _ | .Pi _ _ _ | .Lam _ _ _ | .LamType _ _ _ => True
    | .Neutral (.Var _ _) sp => sp = 0#u32
    | _ => False

/-! ### Store and Engine invariants (`ideas/kernel-refinement.md` §3) -/

structure StoreInv (W : EvalWorld) (s : Kernel.nbe.Store) : Prop where
  acyclic : StoreAcyclic s
  uLevelsInMem : s.u.levels.base.len = 0#usize ∧ s.u.levels.base.values.val = [] ∧ s.u.levels.base.flat = none
  uLevelsAcyclic : ∀ (i : Nat) (hi : i < s.u.levels.tail.val.length),
    match s.u.levels.tail.val[i]'hi with
    | .Succ a => a.val < i
    | .Max a b | .IMax a b => a.val < i ∧ b.val < i
    | _ => True
  sortLevelsInBounds : ∀ (v : Nat) (hv : v < s.vals.val.length) (l : U32),
    (s.vals.val[v]'hv).val = .«Sort» l → l.val < s.u.levels.tail.val.length
  zeroLevel : arenaCell s.u.levels 0 = some .Zero
  instsEpoch : s.insts.epoch ≠ 0#u32
  extendedInv : EnvIndexInv s.extended
  unusedZero : ∃ (h0 : 0 < s.vals.val.length), (s.vals.val[0]'h0).val = .Unused
  rootEnv : ∃ (h0 : 0 < s.envs.val.length),
    (s.envs.val[0]'h0).len = 0#u32 ∧
    (s.envs.val[0]'h0).subst = Kernel.nbe.NONE ∧
    (s.envs.val[0]'h0).frame_start = Kernel.nbe.NONE ∧
    (s.envs.val[0]'h0).presence = 0#u64 ∧
    (s.envs.val[0]'h0).base = Kernel.nbe.ROOT ∧
    (s.envs.val[0]'h0).value = Kernel.nbe.UNUSED
  valEnvsInBounds : ∀ (v : Nat) (hv : v < s.vals.val.length),
    match (s.vals.val[v]'hv).val with
    | .Pi _ env _ | .Lam _ env _ | .LamType _ env _ => env.val < s.envs.val.length
    | _ => True
  envNodesInv : ∀ (e : Nat) (he : e < s.envs.val.length),
    e ≠ 0 →
    let n := s.envs.val[e]'he
    n.parent.val < e ∧ n.base.val < s.envs.val.length ∧ n.value.val < s.vals.val.length ∧
    (∀ k, k < 63 → ConsChainEnv s.envs.val n.parent k →
      n.len.val = k + 1 ∧ n.subst = Kernel.nbe.NONE ∧ n.frame_start = Kernel.nbe.NONE)
  envBaseZero : ∀ (e : Kernel.nbe.EnvId) (k : Nat),
    ConsChainEnv s.envs.val e k →
    ∃ (he : e.val < s.envs.val.length) (hb : (s.envs.val[e.val]'he).base.val < s.envs.val.length),
      (s.envs.val[(s.envs.val[e.val]'he).base.val]'hb).len = 0#u32 ∧
      (s.envs.val[(s.envs.val[e.val]'he).base.val]'hb).frame_start = Kernel.nbe.NONE
  propVal : s.prop_val ≠ Kernel.nbe.UNUSED →
    ∃ (hv : s.prop_val.val < s.vals.val.length),
      (s.vals.val[s.prop_val.val]'hv).val = .«Sort» 0#u32
  sortsInv : TableInv s.sorts (fun kw v =>
    ∀ l : U32, kw = Array.make 2#usize [0#u32, l] →
      ∃ (hv : v.val < s.vals.val.length), (s.vals.val[v.val]'hv).val = .«Sort» l)
  varsInv : TableInv s.vars (fun kw v =>
    ∀ lvl ty : U32, kw = Array.make 2#usize [lvl, ty] →
      ∃ (hv : v.val < s.vals.val.length),
        (s.vals.val[v.val]'hv).val = .Neutral (.Var lvl ty) 0#u32)
  importedInv : TableInv s.imported (fun kw r =>
    ∀ l : U32, kw = Array.make 2#usize [0#u32, l] →
      ∀ u, UnivDenotes W.srcLevels W.ps W.hnodup l u →
        UnivDenotes (arenaCell s.u.levels) W.ps W.hnodup r u)
  constsInv : TableInv s.consts (fun kw v =>
    ∀ e : U32, kw = Array.make 2#usize [Kernel.nbe.NONE, e] →
      ∀ l u, W.nodes e.val = some (.«Sort» l) →
        UnivDenotes W.srcLevels W.ps W.hnodup l u →
        ∃ (hv : v.val < s.vals.val.length) (l' : U32),
          (s.vals.val[v.val]'hv).val = .«Sort» l' ∧
          UnivDenotes (arenaCell s.u.levels) W.ps W.hnodup l' u)
  evalInv : TableInv s.eval (fun kw v =>
    ∀ (env : Kernel.nbe.EnvId) (e : U32), kw = Array.make 2#usize [env, e] →
      ∀ {s' : Kernel.nbe.Store}, StoreExtends s s' →
        (∀ {k n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n}
          {r : Expr W.ζ W.ps.length k} {σ : Subst W.ζ W.ps.length k n},
          ConsChainEnv s'.envs.val env k →
          CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup e r →
          EnvBoundRep W s' Γ env k e σ →
          RepR W s' Γ v (r.subst σ)) ∧
        IsCutWhnfVal s' v)
  inferInv : TableInv s.infer (fun kw p =>
    ∀ (env : Kernel.nbe.EnvId) (e : U32), kw = Array.make 2#usize [env, e] →
      ∀ {s' : Kernel.nbe.Store}, StoreExtends s s' →
        (∀ {k n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n}
          {r : Expr W.ζ W.ps.length k} {σ : Subst W.ζ W.ps.length k n},
          W.E[Γ] ⊢ ok →
          ConsChainEnv s'.envs.val env k →
          CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup e r →
          EnvBoundRep W s' Γ env k e σ →
          EnvBoundTyped W s' Γ env k e σ →
          (p.2 ≠ 0#u32 → ∃ T, W.E[Γ] ⊢ r.subst σ : T ∧ RepR W s' Γ p.1 T) ∧
          ((∃ T₀, W.E[Γ] ⊢ r.subst σ : T₀) → ∃ T, W.E[Γ] ⊢ r.subst σ : T ∧ RepR W s' Γ p.1 T)) ∧
        (∀ d b, W.nodes e.val = some (.Pi d b) → IsSortVal s' p.1) ∧
        (∀ d b, W.nodes e.val = some (.Lam d b) →
          ∃ (hp : p.1.val < s'.vals.val.length) (dv : Kernel.nbe.V),
            (s'.vals.val[p.1.val]'hp).val = .LamType dv env b ∧ IsCutWhnfVal s' dv ∧
            (∀ {n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n} {d₀ : Expr W.ζ W.ps.length 0},
              env = Kernel.nbe.ROOT → CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup d d₀ →
              RepR W s' Γ dv d₀.wkClosed)) ∧
        IsCutWhnfVal s' p.1)
  instsInv : LossyInv s.insts (fun key val =>
    ∀ (p a : Kernel.nbe.V), Kernel.table.pack p a = Result.ok key →
      ∀ {s' : Kernel.nbe.Store}, StoreExtends s s' →
        ∀ {n k : Nat} {Γ : Ctx W.ζ W.ps.length 0 n}
          {dom body : U32} {env : Kernel.nbe.EnvId}
          {b : Expr W.ζ W.ps.length (k + 1)}
          {σ : Subst W.ζ W.ps.length k n} {arg : Expr W.ζ W.ps.length n}
          (hv : p.val < s'.vals.val.length),
          (s'.vals.val[p.val]'hv).val = .Pi dom env body →
          ConsChainEnv s'.envs.val env k →
          CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup body b →
          (∀ i : Fin k, LooseIn W.nodes body (k - 1 - i.val + 1) →
            ∃ u, EnvChainGet s'.envs.val env (k - 1 - i.val) u ∧ u ≠ Kernel.nbe.UNUSED) →
          (∀ i : Fin k, LooseIn W.nodes body (k - 1 - i.val + 1) →
            ∀ u, EnvChainGet s'.envs.val env (k - 1 - i.val) u → RepR W s' Γ u (σ i)) →
          (LooseIn W.nodes body 0 → a ≠ Kernel.nbe.UNUSED ∧ RepR W s' Γ a arg) →
          RepR W s' Γ val ((b.subst σ.lift).inst arg))
  equalInv : ∀ (i : Nat) (hi : i < s.equal.val.length),
    TableInv (s.equal.val[i]'hi) (fun kw _ =>
      ∀ x y : Kernel.nbe.V, kw = Array.make 2#usize [x, y] → StrongConvPost W s x y)
  levelEqsInv : ∀ p ∈ s.level_eqs.contents.entries, p.2 = true →
    ∀ {s' : Kernel.nbe.Store}, StoreExtends s s' →
      ∀ u v, UnivDenotes (arenaCell s'.u.levels) W.ps W.hnodup p.1.1 u →
        UnivDenotes (arenaCell s'.u.levels) W.ps W.hnodup p.1.2 v → u = v
  whnfDomainInv : ∀ (v : Nat) (hv : v < s.vals.val.length),
    let slot := s.vals.val[v]'hv
    slot.whnf_or_domain ≠ Kernel.nbe.NONE →
    match slot.val with
    | .Lam d env _ | .Pi d env _ =>
      ∀ {s' : Kernel.nbe.Store}, StoreExtends s s' →
        ∀ {k n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n}
          {r : Expr W.ζ W.ps.length k} {σ : Subst W.ζ W.ps.length k n},
          ConsChainEnv s'.envs.val env k →
          CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup d r →
          EnvBoundRep W s' Γ env k d σ →
          RepR W s' Γ slot.whnf_or_domain (r.subst σ)
    | .Neutral (.Var _ _) sp => sp = 0#u32 → slot.whnf_or_domain.val = v
    | _ => True
  redInv : ∀ (v : Nat) (hv : v < s.vals.val.length),
    let slot := s.vals.val[v]'hv
    match slot.val with
    | .Neutral (.Var _ _) sp => sp = 0#u32 → slot.red = Kernel.nbe.NONE ∨ slot.red = 4294967294#u32
    | _ => True

noncomputable def engineMetas (en : Kernel.nbe.Engine) (e : Nat) : Option Kernel.scope_backend.Meta :=
  match en.meta.val[e]? with
  | some m => some m
  | none => arenaCell en.t.scope.meta e

noncomputable def engineNodes (en : Kernel.nbe.Engine) (e : Nat) : Option Kernel.expr_ast.Node :=
  match en.nodes.val[e]? with
  | some n => some n
  | none => arenaCell en.t.scope.nodes e

structure EngineWF (W : EvalWorld) (en : Kernel.nbe.Engine) : Prop where
  storeInv : StoreInv W en.s
  firstTrial : en.first_trial_env = Kernel.nbe.NONE
  noLocals : en.locals.val = []
  scopeNZ : en.scope ≠ 0#u32
  paramsEq : en.params.val = W.ps
  nodesMatch : ∀ e : Nat, engineNodes en e = W.nodes e
  srcLevelsMatch : ∀ l : Nat, arenaCell en.t.u.levels l = W.srcLevels l
  metaWF : MetaWF W (engineMetas en)

structure EngineExtends (en en' : Kernel.nbe.Engine) : Prop where
  store : StoreExtends en.s en'.s
  tEq : en'.t = en.t
  nodesEq : en'.nodes = en.nodes
  metaEq : en'.meta = en.meta
  envEq : en'.env = en.env
  localsEq : en'.locals = en.locals
  paramsEq : en'.params = en.params
  scopeEq : en'.scope = en.scope
  unsafeEq : en'.unsafe_ = en.unsafe_
  firstTrialEq : en'.first_trial_env = en.first_trial_env
  dEq : en'.d = en.d

theorem EngineExtends.refl (en : Kernel.nbe.Engine) : EngineExtends en en where
  store := .refl en.s
  tEq := rfl; nodesEq := rfl; metaEq := rfl; envEq := rfl
  localsEq := rfl; paramsEq := rfl; scopeEq := rfl; unsafeEq := rfl
  firstTrialEq := rfl; dEq := rfl

theorem EngineExtends.trans {e₁ e₂ e₃ : Kernel.nbe.Engine}
    (h₁ : EngineExtends e₁ e₂) (h₂ : EngineExtends e₂ e₃) : EngineExtends e₁ e₃ where
  store := h₁.store.trans h₂.store
  tEq := h₂.tEq.trans h₁.tEq
  nodesEq := h₂.nodesEq.trans h₁.nodesEq
  metaEq := h₂.metaEq.trans h₁.metaEq
  envEq := h₂.envEq.trans h₁.envEq
  localsEq := h₂.localsEq.trans h₁.localsEq
  paramsEq := h₂.paramsEq.trans h₁.paramsEq
  scopeEq := h₂.scopeEq.trans h₁.scopeEq
  unsafeEq := h₂.unsafeEq.trans h₁.unsafeEq
  firstTrialEq := h₂.firstTrialEq.trans h₁.firstTrialEq
  dEq := h₂.dEq.trans h₁.dEq

/-- Variant of `EngineExtends` allowing `d` to advance (used by `conv_pis` inner loop before
`conv_pis` restores `d := self.d`). -/
structure EngineExtendsLoose (en en' : Kernel.nbe.Engine) : Prop where
  store : StoreExtends en.s en'.s
  tEq : en'.t = en.t
  nodesEq : en'.nodes = en.nodes
  metaEq : en'.meta = en.meta
  envEq : en'.env = en.env
  localsEq : en'.locals = en.locals
  paramsEq : en'.params = en.params
  scopeEq : en'.scope = en.scope
  unsafeEq : en'.unsafe_ = en.unsafe_
  firstTrialEq : en'.first_trial_env = en.first_trial_env

theorem EngineExtends.toLoose {e₁ e₂ : Kernel.nbe.Engine} (h : EngineExtends e₁ e₂) :
    EngineExtendsLoose e₁ e₂ where
  store := h.store; tEq := h.tEq; nodesEq := h.nodesEq; metaEq := h.metaEq
  envEq := h.envEq; localsEq := h.localsEq; paramsEq := h.paramsEq
  scopeEq := h.scopeEq; unsafeEq := h.unsafeEq; firstTrialEq := h.firstTrialEq

theorem EngineExtendsLoose.trans {e₁ e₂ e₃ : Kernel.nbe.Engine}
    (h₁ : EngineExtendsLoose e₁ e₂) (h₂ : EngineExtendsLoose e₂ e₃) : EngineExtendsLoose e₁ e₃ where
  store := h₁.store.trans h₂.store
  tEq := h₂.tEq.trans h₁.tEq
  nodesEq := h₂.nodesEq.trans h₁.nodesEq
  metaEq := h₂.metaEq.trans h₁.metaEq
  envEq := h₂.envEq.trans h₁.envEq
  localsEq := h₂.localsEq.trans h₁.localsEq
  paramsEq := h₂.paramsEq.trans h₁.paramsEq
  scopeEq := h₂.scopeEq.trans h₁.scopeEq
  unsafeEq := h₂.unsafeEq.trans h₁.unsafeEq
  firstTrialEq := h₂.firstTrialEq.trans h₁.firstTrialEq

/-! ### Vertical-cut conversion eligibility (`CutConvEligible`) -/

/-- Values whose `lam_domain` and `instantiate` stay inside the `Sort`/`Pi`/`LamType` vertical cut. -/
def CutPiValue (W : EvalWorld) (metas : Nat → Option Kernel.scope_backend.Meta)
    (s : Kernel.nbe.Store) (v : Kernel.nbe.V) : Prop :=
  ∃ (hv : v.val < s.vals.val.length),
    match (s.vals.val[v.val]'hv).val with
    | .Pi d env body =>
      ∃ k bd, k < 63 ∧ ConsChainEnv s.envs.val env k ∧
        CutExprClosedComp metas W.nodes bd d ∧ CutExprClosedComp metas W.nodes bd body ∧
        (∀ i, ¬ LooseIn W.nodes d i) ∧ (∀ i, ¬ LooseIn W.nodes body (i + 1))
    | .LamType dv env body =>
      ∃ k bd, k + (bd + 1) ≤ 63 ∧ ConsChainEnv s.envs.val env k ∧
        IsCutWhnfVal s dv ∧ CutExprClosedComp metas W.nodes bd body ∧
        (∀ i, ¬ LooseIn W.nodes body (i + 1))
    | _ => False

/-- Vertical-cut conversion scope indexed by `Pi`-nesting rank `rank`:
- `rank = 0`: either `x = y`, or both `x` and `y` are `Val.Sort _`.
- `rank + 1`: `x = y`, or both `Val.Sort _`, or both are `CutPiValue` whose domains and
  instantiated bodies stay in `CutConvEligible rank`. -/
def CutConvEligible (W : EvalWorld) (metas : Nat → Option Kernel.scope_backend.Meta)
    (s : Kernel.nbe.Store) : Nat → Kernel.nbe.V → Kernel.nbe.V → Prop
  | 0, x, y => x = y ∨ (IsSortVal s x ∧ IsSortVal s y)
  | rank + 1, x, y =>
    x = y ∨
    (IsSortVal s x ∧ IsSortVal s y) ∨
    (CutPiValue W metas s x ∧ CutPiValue W metas s y ∧
      (∀ s' d₁ d₂, StoreExtends s s' →
        (∀ (hx : x.val < s'.vals.val.length), match (s'.vals.val[x.val]'hx).val with
          | .LamType dv _ _ => d₁ = dv
          | .Pi dom env _ => ∀ {k n} {Γ : Ctx W.ζ W.ps.length 0 n} {r : Expr W.ζ W.ps.length k} {σ : Subst W.ζ W.ps.length k n},
              ConsChainEnv s'.envs.val env k → CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup dom r →
              EnvBoundRep W s' Γ env k dom σ → RepR W s' Γ d₁ (r.subst σ)
          | _ => False) →
        (∀ (hy : y.val < s'.vals.val.length), match (s'.vals.val[y.val]'hy).val with
          | .LamType dv _ _ => d₂ = dv
          | .Pi dom env _ => ∀ {k n} {Γ : Ctx W.ζ W.ps.length 0 n} {r : Expr W.ζ W.ps.length k} {σ : Subst W.ζ W.ps.length k n},
              ConsChainEnv s'.envs.val env k → CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup dom r →
              EnvBoundRep W s' Γ env k dom σ → RepR W s' Γ d₂ (r.subst σ)
          | _ => False) →
        CutConvEligible W metas s' rank d₁ d₂) ∧
      (∀ s' u b₁ b₂, StoreExtends s s' →
        (∀ (hx : x.val < s'.vals.val.length), match (s'.vals.val[x.val]'hx).val with
          | .Pi _ env body =>
            ∀ {k n} {Γ : Ctx W.ζ W.ps.length 0 n} {b : Expr W.ζ W.ps.length (k + 1)} {σ : Subst W.ζ W.ps.length k n} {arg : Expr W.ζ W.ps.length n},
              ConsChainEnv s'.envs.val env k → CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup body b →
              (∀ i : Fin k, LooseIn W.nodes body (k - 1 - i.val + 1) →
                ∃ w, EnvChainGet s'.envs.val env (k - 1 - i.val) w ∧ w ≠ Kernel.nbe.UNUSED) →
              (∀ i : Fin k, LooseIn W.nodes body (k - 1 - i.val + 1) →
                ∀ w, EnvChainGet s'.envs.val env (k - 1 - i.val) w → RepR W s' Γ w (σ i)) →
              (LooseIn W.nodes body 0 → u ≠ Kernel.nbe.UNUSED ∧ RepR W s' Γ u arg) →
              RepR W s' Γ b₁ ((b.subst σ.lift).inst arg)
          | .LamType dv env body =>
            (W.nodes body.val = some (.Bound 0#u32) → (∃ (hu : u.val < s'.vals.val.length) (lvl : U32), (s'.vals.val[u.val]'hu).val = .Neutral (.Var lvl dv) 0#u32) → b₁ = dv) ∧
            (∀ l, W.nodes body.val = some (.«Sort» l) → IsSortVal s' b₁) ∧
            (∀ d' b', W.nodes body.val = some (.Pi d' b') → IsSortVal s' b₁)
          | _ => False) →
        (∀ (hy : y.val < s'.vals.val.length), match (s'.vals.val[y.val]'hy).val with
          | .Pi _ env body =>
            ∀ {k n} {Γ : Ctx W.ζ W.ps.length 0 n} {b : Expr W.ζ W.ps.length (k + 1)} {σ : Subst W.ζ W.ps.length k n} {arg : Expr W.ζ W.ps.length n},
              ConsChainEnv s'.envs.val env k → CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup body b →
              (∀ i : Fin k, LooseIn W.nodes body (k - 1 - i.val + 1) →
                ∃ w, EnvChainGet s'.envs.val env (k - 1 - i.val) w ∧ w ≠ Kernel.nbe.UNUSED) →
              (∀ i : Fin k, LooseIn W.nodes body (k - 1 - i.val + 1) →
                ∀ w, EnvChainGet s'.envs.val env (k - 1 - i.val) w → RepR W s' Γ w (σ i)) →
              (LooseIn W.nodes body 0 → u ≠ Kernel.nbe.UNUSED ∧ RepR W s' Γ u arg) →
              RepR W s' Γ b₂ ((b.subst σ.lift).inst arg)
          | .LamType dv env body =>
            (W.nodes body.val = some (.Bound 0#u32) → (∃ (hu : u.val < s'.vals.val.length) (lvl : U32), (s'.vals.val[u.val]'hu).val = .Neutral (.Var lvl dv) 0#u32) → b₂ = dv) ∧
            (∀ l, W.nodes body.val = some (.«Sort» l) → IsSortVal s' b₂) ∧
            (∀ d' b', W.nodes body.val = some (.Pi d' b') → IsSortVal s' b₂)
          | _ => False) →
        CutConvEligible W metas s' rank b₁ b₂))

/-! ### Per-function contracts (`ideas/kernel-contract.md` & `ideas/kernel-refinement.md` §§2–4) -/

/-- `eval` / `eval_leaf` / `eval_memo` / `eval_compound` postcondition. -/
def EvalSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.EnvId → U32 →
      Result ((core.result.Result Kernel.nbe.V Kernel.nbe.Failure) × Kernel.nbe.Engine)) : Prop :=
  ∀ en env e,
    EngineWF W en →
    (∃ bd, CutExprClosedComp (engineMetas en) W.nodes bd e) →
    (∃ k, ConsChainEnv en.s.envs.val env k) →
    ∀ res en', fn en env e = Result.ok (res, en') →
      EngineExtends en en' ∧ EngineWF W en' ∧
      (∀ v, res = .Ok v →
        (∀ {k n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n}
          {r : Expr W.ζ W.ps.length k} {σ : Subst W.ζ W.ps.length k n},
          ConsChainEnv en.s.envs.val env k →
          CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup e r →
          EnvBoundRep W en.s Γ env k e σ →
          RepR W en'.s Γ v (r.subst σ)) ∧
        ((∀ i u, LooseIn W.nodes e i → EnvChainGet en.s.envs.val env i u → IsCutWhnfVal en.s u) →
          IsCutWhnfVal en'.s v))

/-- `eval_leaf` precondition restricts to `Sort` (leaves in the cut). -/
def EvalLeafSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.EnvId → U32 →
      Result ((core.result.Result Kernel.nbe.V Kernel.nbe.Failure) × Kernel.nbe.Engine)) : Prop :=
  ∀ en env e,
    EngineWF W en →
    (∃ l, W.nodes e.val = some (.«Sort» l)) →
    (∃ k, ConsChainEnv en.s.envs.val env k) →
    ∀ res en', fn en env e = Result.ok (res, en') →
      EngineExtends en en' ∧ EngineWF W en' ∧
      (∀ v, res = .Ok v →
        (∀ {k n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n}
          {r : Expr W.ζ W.ps.length k} {σ : Subst W.ζ W.ps.length k n},
          ConsChainEnv en.s.envs.val env k →
          CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup e r →
          EnvBoundRep W en.s Γ env k e σ →
          RepR W en'.s Γ v (r.subst σ)) ∧
        IsCutWhnfVal en'.s v)

/-- `eval_memo` / `eval_compound` precondition restricts to `Lam` or `Pi`. -/
def EvalCompSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.EnvId → U32 →
      Result ((core.result.Result Kernel.nbe.V Kernel.nbe.Failure) × Kernel.nbe.Engine)) : Prop :=
  ∀ en env e,
    EngineWF W en →
    (∃ bd, CutExprClosedComp (engineMetas en) W.nodes bd e) →
    (∃ d b, W.nodes e.val = some (.Lam d b) ∨ W.nodes e.val = some (.Pi d b)) →
    (∃ k, ConsChainEnv en.s.envs.val env k) →
    ∀ res en', fn en env e = Result.ok (res, en') →
      EngineExtends en en' ∧ EngineWF W en' ∧
      (∀ v, res = .Ok v →
        (∀ {k n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n}
          {r : Expr W.ζ W.ps.length k} {σ : Subst W.ζ W.ps.length k n},
          ConsChainEnv en.s.envs.val env k →
          CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup e r →
          EnvBoundRep W en.s Γ env k e σ →
          RepR W en'.s Γ v (r.subst σ)) ∧
        IsCutWhnfVal en'.s v)

/-- `whnf` / `whnf_walk` postcondition on vertical-cut values (`Sort`/`Pi`/`Lam`/`LamType`/`Var`). -/
def WhnfSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V →
      Result ((core.result.Result Kernel.nbe.V Kernel.nbe.Failure) × Kernel.nbe.Engine)) : Prop :=
  ∀ en v,
    EngineWF W en →
    IsCutWhnfVal en.s v →
    ∀ res en', fn en v = Result.ok (res, en') →
      EngineExtends en en' ∧ EngineWF W en' ∧
      (∀ v', res = .Ok v' → v' = v)

def WhnfWalkSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V →
      Result ((core.result.Result Kernel.nbe.V Kernel.nbe.Failure) × Kernel.nbe.Engine)) : Prop :=
  ∀ en v,
    EngineWF W en →
    IsVarVal en.s v →
    ∀ res en', fn en v = Result.ok (res, en') →
      EngineExtends en en' ∧ EngineWF W en' ∧
      (∀ v', res = .Ok v' → v' = v)

def WhnfWalkLoop0Spec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V → Kernel.nbe.V →
      smallvec.SmallVec (Array Kernel.nbe.V 8#usize) Kernel.nbe.V →
      Kernel.env.Environment →
      Result (_root_.Sum (Kernel.nbe.Engine × Kernel.nbe.V ×
        smallvec.SmallVec (Array Kernel.nbe.V 8#usize) Kernel.nbe.V × U32)
        ((core.result.Result Kernel.nbe.V Kernel.nbe.Failure) × Kernel.nbe.Engine))) : Prop :=
  ∀ en v0 v1 trail env0,
    EngineWF W en →
    IsVarVal en.s v1 →
    (∀ x ∈ trail.data.val, x = v1) →
    ∀ res, fn en v0 v1 trail env0 = Result.ok res →
      match res with
      | .inl (en', cur, trail', _) =>
        EngineExtends en en' ∧ EngineWF W en' ∧ cur = v1 ∧
        ∀ x ∈ trail'.data.val, x = v1
      | .inr (r, en') =>
        EngineExtends en en' ∧ EngineWF W en' ∧
        ∀ v', r = .Ok v' → v' = v1

def StepSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V → Bool →
      Result ((core.result.Result (Option Kernel.nbe.V) Kernel.nbe.Failure) × Kernel.nbe.Engine)) : Prop :=
  ∀ en v b,
    EngineWF W en →
    IsVarVal en.s v →
    ∀ res en', fn en v b = Result.ok (res, en') →
      EngineExtends en en' ∧ EngineWF W en' ∧
      (∀ opt, res = .Ok opt → opt = none)

def StepCSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine.step.closure → Kernel.nbe.Engine →
      Result ((core.result.Result (Option Kernel.nbe.V) Kernel.nbe.Failure) × Kernel.nbe.Engine)) : Prop :=
  ∀ h sp v b en,
    EngineWF W en →
    (∃ lvl ty, h = .Var lvl ty) →
    ∀ res en', fn (h, sp, v, b) en = Result.ok (res, en') →
      EngineExtends en en' ∧ EngineWF W en' ∧
      (∀ opt, res = .Ok opt → opt = none)

def SortLevelSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V →
      Result ((core.result.Result U32 Kernel.nbe.Failure) × Kernel.nbe.Engine)) : Prop :=
  ∀ en t,
    EngineWF W en →
    IsCutWhnfVal en.s t →
    ∀ res en', fn en t = Result.ok (res, en') →
      EngineExtends en en' ∧ EngineWF W en' ∧
      (∀ l, res = .Ok l →
        ∃ (ht : t.val < en'.s.vals.val.length), (en'.s.vals.val[t.val]'ht).val = .«Sort» l)

def SourceSortLevelSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V → Kernel.nbe.EnvId → U32 →
      Result ((core.result.Result U32 Kernel.nbe.Failure) × Kernel.nbe.Engine)) : Prop :=
  ∀ en t env src,
    EngineWF W en →
    IsCutWhnfVal en.s t →
    ∀ res en', fn en t env src = Result.ok (res, en') →
      EngineExtends en en' ∧ EngineWF W en' ∧
      (∀ l, res = .Ok l →
        ∃ (ht : t.val < en'.s.vals.val.length), (en'.s.vals.val[t.val]'ht).val = .«Sort» l)

def HeadTypeSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.Head →
      Result ((core.result.Result Kernel.nbe.V Kernel.nbe.Failure) × Kernel.nbe.Engine)) : Prop :=
  ∀ en lvl ty,
    EngineWF W en →
    ∀ res en', fn en (.Var lvl ty) = Result.ok (res, en') →
      EngineExtends en en' ∧ EngineWF W en' ∧ res = .Ok ty

def ValueTypeSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V →
      Result ((core.result.Result Kernel.nbe.V Kernel.nbe.Failure) × Kernel.nbe.Engine)) : Prop :=
  ∀ en v lvl ty,
    EngineWF W en →
    (∃ (hv : v.val < en.s.vals.val.length),
      (en.s.vals.val[v.val]'hv).val = .Neutral (.Var lvl ty) 0#u32) →
    ∀ res en', fn en v = Result.ok (res, en') →
      EngineExtends en en' ∧ EngineWF W en' ∧
      (∀ t, res = .Ok t → t = ty)

def LamDomainSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V →
      Result ((core.result.Result Kernel.nbe.V Kernel.nbe.Failure) × Kernel.nbe.Engine)) : Prop :=
  ∀ en v,
    EngineWF W en →
    CutPiValue W (engineMetas en) en.s v →
    ∀ res en', fn en v = Result.ok (res, en') →
      EngineExtends en en' ∧ EngineWF W en' ∧
      (∀ d, res = .Ok d →
        ∀ (hv : v.val < en'.s.vals.val.length),
          match (en'.s.vals.val[v.val]'hv).val with
          | .LamType dv _ _ => d = dv
          | .Pi dom env _ =>
            ∀ {k n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n}
              {r : Expr W.ζ W.ps.length k} {σ : Subst W.ζ W.ps.length k n},
              ConsChainEnv en'.s.envs.val env k →
              CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup dom r →
              EnvBoundRep W en'.s Γ env k dom σ →
              RepR W en'.s Γ d (r.subst σ)
          | _ => True)

/-- `infer` postcondition (`ideas/kernel-contract.md` §3):
- When `check = true`: FULL typing `E[Γ] ⊢ r.subst σ : T ∧ RepR ... v T`!
- When `check = false`: CONDITIONAL typing `(∃ T₀, E[Γ] ⊢ r.subst σ : T₀) → ∃ T, E[Γ] ⊢ r.subst σ : T ∧ RepR ... v T`!
- Plus value shape witness (`Bound 0` → `dv`, `Sort`/`Pi` → `IsSortVal`, `Lam` → `LamType`) and `IsCutWhnfVal`. -/
def InferPost (W : EvalWorld) (en en' : Kernel.nbe.Engine) (check1 : Bool)
    (env : Kernel.nbe.EnvId) (e : U32) (res : core.result.Result Kernel.nbe.V Kernel.nbe.Failure) : Prop :=
  EngineExtends en en' ∧ EngineWF W en' ∧
  (∀ v, res = .Ok v →
    (∀ {k n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n}
      {r : Expr W.ζ W.ps.length k} {σ : Subst W.ζ W.ps.length k n},
      en.d.val = n →
      W.E[Γ] ⊢ ok →
      ConsChainEnv en.s.envs.val env k →
      CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup e r →
      EnvBoundRep W en.s Γ env k e σ →
      EnvBoundTyped W en.s Γ env k e σ →
      (check1 = true → ∃ T, W.E[Γ] ⊢ r.subst σ : T ∧ RepR W en'.s Γ v T) ∧
      ((∃ T₀, W.E[Γ] ⊢ r.subst σ : T₀) → ∃ T, W.E[Γ] ⊢ r.subst σ : T ∧ RepR W en'.s Γ v T)) ∧
    -- Concrete shape witnesses for `CutConvEligible` and `source_sort_level`:
    (∀ l, W.nodes e.val = some (.«Sort» l) → IsSortVal en'.s v) ∧
    (∀ d b, W.nodes e.val = some (.Pi d b) → IsSortVal en'.s v) ∧
    (∀ d b, W.nodes e.val = some (.Lam d b) →
      ∃ (hv : v.val < en'.s.vals.val.length) (dv : Kernel.nbe.V) (env' : Kernel.nbe.EnvId),
        (env' = env ∨ env' = Kernel.nbe.ROOT) ∧
        (en'.s.vals.val[v.val]'hv).val = .LamType dv env' b ∧ IsCutWhnfVal en'.s dv ∧
        (∀ {n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n} {d₀ : Expr W.ζ W.ps.length 0},
          env' = Kernel.nbe.ROOT → CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup d d₀ →
          RepR W en'.s Γ dv d₀.wkClosed)) ∧
    (W.nodes e.val = some (.Bound 0#u32) →
      ∀ u, EnvChainGet en.s.envs.val env 0 u →
        ∀ (hu : u.val < en.s.vals.val.length) lvl dv,
          (en.s.vals.val[u.val]'hu).val = .Neutral (.Var lvl dv) 0#u32 → v = dv) ∧
    ((∀ i u, LooseIn W.nodes e i → EnvChainGet en.s.envs.val env i u →
        ∃ (hu : u.val < en.s.vals.val.length) (lvl : U32) (dv : Kernel.nbe.V),
          (en.s.vals.val[u.val]'hu).val = .Neutral (.Var lvl dv) 0#u32 ∧ IsCutWhnfVal en.s dv) →
      IsCutWhnfVal en'.s v))

def InferSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Bool → Kernel.nbe.EnvId → U32 →
      Result ((core.result.Result Kernel.nbe.V Kernel.nbe.Failure) × Kernel.nbe.Engine)) : Prop :=
  ∀ en check1 env e,
    EngineWF W en →
    (∃ k bd, k + bd ≤ 63 ∧ ConsChainEnv en.s.envs.val env k ∧ CutExprClosedComp (engineMetas en) W.nodes bd e) →
    (∀ i u, LooseIn W.nodes e i → EnvChainGet en.s.envs.val env i u →
      ∃ (hu : u.val < en.s.vals.val.length) (lvl : U32) (dv : Kernel.nbe.V),
        (en.s.vals.val[u.val]'hu).val = .Neutral (.Var lvl dv) 0#u32 ∧ IsCutWhnfVal en.s dv) →
    ∀ res en', fn en check1 env e = Result.ok (res, en') →
      InferPost W en en' check1 env e res

def InferCompSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Bool → Kernel.nbe.EnvId → U32 →
      Result ((core.result.Result Kernel.nbe.V Kernel.nbe.Failure) × Kernel.nbe.Engine)) : Prop :=
  ∀ en check1 env e,
    EngineWF W en →
    (∃ k bd, k + bd ≤ 63 ∧ ConsChainEnv en.s.envs.val env k ∧ CutExprClosedComp (engineMetas en) W.nodes bd e) →
    (∃ d b, W.nodes e.val = some (.Lam d b) ∨ W.nodes e.val = some (.Pi d b)) →
    (∀ i u, LooseIn W.nodes e i → EnvChainGet en.s.envs.val env i u →
      ∃ (hu : u.val < en.s.vals.val.length) (lvl : U32) (dv : Kernel.nbe.V),
        (en.s.vals.val[u.val]'hu).val = .Neutral (.Var lvl dv) 0#u32 ∧ IsCutWhnfVal en.s dv) →
    ∀ res en', fn en check1 env e = Result.ok (res, en') →
      InferPost W en en' check1 env e res

def InstantiateSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V → Kernel.nbe.V →
      Result ((core.result.Result Kernel.nbe.V Kernel.nbe.Failure) × Kernel.nbe.Engine)) : Prop :=
  ∀ en p a,
    EngineWF W en →
    CutPiValue W (engineMetas en) en.s p →
    ((a = Kernel.nbe.UNUSED ∧ ∀ (hp : p.val < en.s.vals.val.length),
        match (en.s.vals.val[p.val]'hp).val with
        | .LamType _ _ body => ¬ LooseIn W.nodes body 0
        | _ => True) ∨
      ∃ (ha : a.val < en.s.vals.val.length) (lvl : U32) (dv : Kernel.nbe.V),
        (en.s.vals.val[a.val]'ha).val = .Neutral (.Var lvl dv) 0#u32 ∧ IsCutWhnfVal en.s dv) →
    ∀ res en', fn en p a = Result.ok (res, en') →
      EngineExtends en en' ∧ EngineWF W en' ∧
      (∀ val, res = .Ok val →
        ∀ (hp : p.val < en'.s.vals.val.length),
          match (en'.s.vals.val[p.val]'hp).val with
          | .Pi _ env body =>
            ∀ {k n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n}
              {b : Expr W.ζ W.ps.length (k + 1)}
              {σ : Subst W.ζ W.ps.length k n} {arg : Expr W.ζ W.ps.length n},
              ConsChainEnv en'.s.envs.val env k →
              CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup body b →
              (∀ i : Fin k, LooseIn W.nodes body (k - 1 - i.val + 1) →
                ∃ w, EnvChainGet en'.s.envs.val env (k - 1 - i.val) w ∧ w ≠ Kernel.nbe.UNUSED) →
              (∀ i : Fin k, LooseIn W.nodes body (k - 1 - i.val + 1) →
                ∀ w, EnvChainGet en'.s.envs.val env (k - 1 - i.val) w → RepR W en'.s Γ w (σ i)) →
              (LooseIn W.nodes body 0 → a ≠ Kernel.nbe.UNUSED ∧ RepR W en'.s Γ a arg) →
              RepR W en'.s Γ val ((b.subst σ.lift).inst arg)
          | .LamType dv env body =>
            (∀ {k n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n}
              {D : Expr W.ζ W.ps.length n}
              {b : Expr W.ζ W.ps.length (k + 1)} {B : Expr W.ζ W.ps.length (n + 1)}
              {σ : Subst W.ζ W.ps.length k n},
              en.d.val = n + 1 →
              W.E[Γ.snoc D] ⊢ ok →
              ConsChainEnv en'.s.envs.val env k →
              CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup body b →
              (∀ i : Fin k, LooseIn W.nodes body (k - 1 - i.val + 1) →
                ∃ w, EnvChainGet en'.s.envs.val env (k - 1 - i.val) w ∧ w ≠ Kernel.nbe.UNUSED) →
              (∀ i : Fin k, LooseIn W.nodes body (k - 1 - i.val + 1) →
                ∀ w, EnvChainGet en'.s.envs.val env (k - 1 - i.val) w → RepR W en'.s Γ w (σ i)) →
              (∀ i : Fin k, LooseIn W.nodes body (k - 1 - i.val + 1) →
                ∀ w, EnvChainGet en'.s.envs.val env (k - 1 - i.val) w →
                  ∃ (hw : w.val < en'.s.vals.val.length) (lvl : U32) (ty : Kernel.nbe.V) (hlvl : lvl.val < n),
                    (en'.s.vals.val[w.val]'hw).val = .Neutral (.Var lvl ty) 0#u32 ∧
                    σ i = .var ⟨lvl.val, hlvl⟩ ∧ RepR W en'.s Γ ty (Ctx.get ⟨lvl.val, hlvl⟩ Γ)) →
              (LooseIn W.nodes body 0 →
                ∃ (ha : a.val < en'.s.vals.val.length) (lvl : U32),
                  (en'.s.vals.val[a.val]'ha).val = .Neutral (.Var lvl dv) 0#u32 ∧
                  lvl.val = n ∧ RepR W en'.s Γ dv D) →
              W.E[Γ.snoc D] ⊢ b.subst σ.lift : B →
              ∃ B', W.E[Γ.snoc D] ⊢ b.subst σ.lift : B' ∧ RepR W en'.s (Γ.snoc D) val B') ∧
            (W.nodes body.val = some (.Bound 0#u32) →
              (∃ (ha : a.val < en'.s.vals.val.length) (lvl : U32),
                (en'.s.vals.val[a.val]'ha).val = .Neutral (.Var lvl dv) 0#u32) → val = dv) ∧
            (∀ l, W.nodes body.val = some (.«Sort» l) → IsSortVal en'.s val) ∧
            (∀ d' b', W.nodes body.val = some (.Pi d' b') → IsSortVal en'.s val)
          | _ => True)

/-- `conv_types` / `conv` / `conv_pis` postcondition (**Lemma 1 `StrongConvPost`**). -/
def ConvSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V → Kernel.nbe.V →
      Result ((core.result.Result Bool Kernel.nbe.Failure) × Kernel.nbe.Engine)) : Prop :=
  ∀ en x y rank,
    EngineWF W en →
    CutConvEligible W (engineMetas en) en.s rank x y →
    ∀ res en', fn en x y = Result.ok (res, en') →
      EngineExtends en en' ∧ EngineWF W en' ∧
      (res = .Ok true → StrongConvPost W en'.s x y)

def ConvStepSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V → Kernel.nbe.V →
      Result ((core.result.Result Kernel.nbe.Step Kernel.nbe.Failure) × Kernel.nbe.Engine)) : Prop :=
  ∀ en x y rank,
    EngineWF W en →
    CutConvEligible W (engineMetas en) en.s rank x y →
    x ≠ y →
    ∀ res en', fn en x y = Result.ok (res, en') →
      EngineExtends en en' ∧ EngineWF W en' ∧
      (res = .Ok (.Done true) → StrongConvPost W en'.s x y) ∧
      (∀ a b, res = .Ok (.Next a b) →
        CutConvEligible W (engineMetas en') en'.s rank a b ∧
        (∀ s', StoreExtends en'.s s' → StrongConvPost W s' a b → StrongConvPost W s' x y))

def ConvLoop0Spec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V → Kernel.nbe.V → Kernel.nbe.V → Kernel.nbe.V →
      smallvec.SmallVec (Array U64 4#usize) U64 → Usize → Kernel.env.Environment →
      Result (_root_.Sum (Kernel.nbe.Engine × Kernel.nbe.V × Kernel.nbe.V ×
        smallvec.SmallVec (Array U64 4#usize) U64 × Bool)
        ((core.result.Result Bool Kernel.nbe.Failure) × Kernel.nbe.Engine))) : Prop :=
  ∀ en x y x1 y1 visited eager env0 rank,
    EngineWF W en →
    CutConvEligible W (engineMetas en) en.s rank x1 y1 →
    (∀ s', StoreExtends en.s s' → StrongConvPost W s' x1 y1 →
      StrongConvPost W s' x y ∧
      ∀ k ∈ visited.data.val, ∀ a b, Kernel.table.pack a b = Result.ok k → StrongConvPost W s' a b) →
    ∀ res, fn en x y x1 y1 visited eager env0 = Result.ok res →
      match res with
      | .inl (en', _, _, visited', verdict) =>
        EngineExtends en en' ∧ EngineWF W en' ∧
        (verdict = true →
          StrongConvPost W en'.s x y ∧
          ∀ k ∈ visited'.data.val, ∀ a b, Kernel.table.pack a b = Result.ok k → StrongConvPost W en'.s a b)
      | .inr (r, en') =>
        EngineExtends en en' ∧ EngineWF W en' ∧
        (r = .Ok true → StrongConvPost W en'.s x y)

def ConvPisSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V → Kernel.nbe.V →
      Result ((core.result.Result Bool Kernel.nbe.Failure) × Kernel.nbe.Engine)) : Prop :=
  ∀ en x y rank,
    EngineWF W en →
    CutPiValue W (engineMetas en) en.s x →
    CutPiValue W (engineMetas en) en.s y →
    CutConvEligible W (engineMetas en) en.s (rank + 1) x y →
    ∀ res en', fn en x y = Result.ok (res, en') →
      EngineExtends en en' ∧ EngineWF W en' ∧
      (res = .Ok true → StrongConvPost W en'.s x y)

def ConvPisLoopSpec (W : EvalWorld)
    (fn : Kernel.nbe.V → Kernel.nbe.V → Kernel.nbe.Engine → U32 →
      Result ((core.result.Result Bool Kernel.nbe.Failure) × Kernel.nbe.V × Kernel.nbe.V × Kernel.nbe.Engine)) : Prop :=
  ∀ x y en d0 rank,
    EngineWF W en →
    CutPiValue W (engineMetas en) en.s x →
    CutPiValue W (engineMetas en) en.s y →
    CutConvEligible W (engineMetas en) en.s (rank + 1) x y →
    ∀ res vx vy en', fn x y en d0 = Result.ok (res, vx, vy, en') →
      EngineExtendsLoose en en' ∧ EngineWF W en' ∧
      (res = .Ok true → StrongConvPost W en'.s x y)

/-! ### Closure wrapper specs (trivial 1-line forwarding to their target functions) -/

def EvalMemoCSpec (W : EvalWorld) {C : Type}
    (unpack : C → Kernel.nbe.EnvId × U32)
    (fn : C → Kernel.nbe.Engine →
      Result ((core.result.Result Kernel.nbe.V Kernel.nbe.Failure) × Kernel.nbe.Engine)) : Prop :=
  ∀ c en,
    let (env, e) := unpack c
    EngineWF W en →
    (∃ bd, CutExprClosedComp (engineMetas en) W.nodes bd e) →
    (∃ d b, W.nodes e.val = some (.Lam d b) ∨ W.nodes e.val = some (.Pi d b)) →
    (∃ k, ConsChainEnv en.s.envs.val env k) →
    ∀ res en', fn c en = Result.ok (res, en') →
      EngineExtends en en' ∧ EngineWF W en' ∧
      (∀ v, res = .Ok v →
        (∀ {k n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n}
          {r : Expr W.ζ W.ps.length k} {σ : Subst W.ζ W.ps.length k n},
          ConsChainEnv en.s.envs.val env k →
          CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup e r →
          EnvBoundRep W en.s Γ env k e σ →
          RepR W en'.s Γ v (r.subst σ)) ∧
        IsCutWhnfVal en'.s v)

def InferCSpec (W : EvalWorld) {C : Type}
    (unpack : C → Bool × Kernel.nbe.EnvId × U32)
    (fn : C → Kernel.nbe.Engine →
      Result ((core.result.Result Kernel.nbe.V Kernel.nbe.Failure) × Kernel.nbe.Engine)) : Prop :=
  ∀ c en,
    let (check1, env, e) := unpack c
    EngineWF W en →
    (∃ k bd, k + bd ≤ 63 ∧ ConsChainEnv en.s.envs.val env k ∧ CutExprClosedComp (engineMetas en) W.nodes bd e) →
    (∃ d b, W.nodes e.val = some (.Lam d b) ∨ W.nodes e.val = some (.Pi d b)) →
    (∀ i u, LooseIn W.nodes e i → EnvChainGet en.s.envs.val env i u →
      ∃ (hu : u.val < en.s.vals.val.length) (lvl : U32) (dv : Kernel.nbe.V),
        (en.s.vals.val[u.val]'hu).val = .Neutral (.Var lvl dv) 0#u32 ∧ IsCutWhnfVal en.s dv) →
    ∀ res en', fn c en = Result.ok (res, en') →
      InferPost W en en' check1 env e res

def InferCompPairCSpec (W : EvalWorld) {C : Type}
    (unpack : C → Kernel.nbe.EnvId × U32)
    (fn : C → (Kernel.nbe.Engine × Kernel.nbe.V) →
      Result ((core.result.Result Kernel.nbe.V Kernel.nbe.Failure) × Kernel.nbe.Engine)) : Prop :=
  ∀ c en x,
    let (env, body) := unpack c
    EngineWF W en →
    (∃ k bd, k + (bd + 1) ≤ 63 ∧ ConsChainEnv en.s.envs.val env k ∧ CutExprClosedComp (engineMetas en) W.nodes bd body) →
    (∃ (hx : x.val < en.s.vals.val.length) (lvl : U32) (dv : Kernel.nbe.V),
      (en.s.vals.val[x.val]'hx).val = .Neutral (.Var lvl dv) 0#u32 ∧ IsCutWhnfVal en.s dv) →
    (∀ i u, LooseIn W.nodes body (i + 1) → EnvChainGet en.s.envs.val env i u →
      ∃ (hu : u.val < en.s.vals.val.length) (lvl : U32) (dv : Kernel.nbe.V),
        (en.s.vals.val[u.val]'hu).val = .Neutral (.Var lvl dv) 0#u32 ∧ IsCutWhnfVal en.s dv) →
    ∀ res en', fn c (en, x) = Result.ok (res, en') →
      EngineExtends en en' ∧ EngineWF W en' ∧
      (∀ v, res = .Ok v →
        ∀ {k n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n}
          {D : Expr W.ζ W.ps.length n}
          {b : Expr W.ζ W.ps.length (k + 1)} {σ : Subst W.ζ W.ps.length k n},
          en.d.val = n + 1 →
          W.E[Γ.snoc D] ⊢ ok →
          ConsChainEnv en.s.envs.val env k →
          CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup body b →
          (∀ i : Fin k, LooseIn W.nodes body (k - 1 - i.val + 1) →
            (∃ u, EnvChainGet en.s.envs.val env (k - 1 - i.val) u ∧ u ≠ Kernel.nbe.UNUSED) ∧
            (∀ u, EnvChainGet en.s.envs.val env (k - 1 - i.val) u → RepR W en.s Γ u (σ i))) →
          (∀ i : Fin k, LooseIn W.nodes body (k - 1 - i.val + 1) →
            ∀ u, EnvChainGet en.s.envs.val env (k - 1 - i.val) u →
              ∃ (hu : u.val < en.s.vals.val.length) (lvl : U32) (ty : Kernel.nbe.V) (hlvl : lvl.val < n),
                (en.s.vals.val[u.val]'hu).val = .Neutral (.Var lvl ty) 0#u32 ∧
                σ i = .var ⟨lvl.val, hlvl⟩ ∧ RepR W en.s Γ ty (Ctx.get ⟨lvl.val, hlvl⟩ Γ)) →
          (∃ (hx : x.val < en.s.vals.val.length) (lvl : U32) (dv : Kernel.nbe.V),
            (en.s.vals.val[x.val]'hx).val = .Neutral (.Var lvl dv) 0#u32 ∧
            lvl.val = n ∧ RepR W en.s Γ dv D) →
          ∃ B, W.E[Γ.snoc D] ⊢ b.subst σ.lift : B ∧ RepR W en'.s (Γ.snoc D) v B)

def InferCompC4Spec (W : EvalWorld)
    (fn : Kernel.nbe.Engine.infer_compound.closure_4 → (Kernel.nbe.Engine × Kernel.nbe.V) →
      Result ((core.result.Result U32 Kernel.nbe.Failure) × Kernel.nbe.Engine)) : Prop :=
  ∀ env check1 body en x,
    EngineWF W en →
    (∃ k bd, k + (bd + 1) ≤ 63 ∧ ConsChainEnv en.s.envs.val env k ∧ CutExprClosedComp (engineMetas en) W.nodes bd body) →
    (∃ (hx : x.val < en.s.vals.val.length) (lvl : U32) (dv : Kernel.nbe.V),
      (en.s.vals.val[x.val]'hx).val = .Neutral (.Var lvl dv) 0#u32 ∧ IsCutWhnfVal en.s dv) →
    (∀ i u, LooseIn W.nodes body (i + 1) → EnvChainGet en.s.envs.val env i u →
      ∃ (hu : u.val < en.s.vals.val.length) (lvl : U32) (dv : Kernel.nbe.V),
        (en.s.vals.val[u.val]'hu).val = .Neutral (.Var lvl dv) 0#u32 ∧ IsCutWhnfVal en.s dv) →
    ∀ res en', fn (env, check1, body) (en, x) = Result.ok (res, en') →
      EngineExtends en en' ∧ EngineWF W en' ∧
      (∀ l, res = .Ok l →
        l.val < en'.s.u.levels.tail.val.length ∧
        ∀ {k n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n}
          {D : Expr W.ζ W.ps.length n}
          {b : Expr W.ζ W.ps.length (k + 1)} {σ : Subst W.ζ W.ps.length k n},
          en.d.val = n + 1 →
          W.E[Γ.snoc D] ⊢ ok →
          ConsChainEnv en.s.envs.val env k →
          CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup body b →
          (∀ i : Fin k, LooseIn W.nodes body (k - 1 - i.val + 1) →
            (∃ u, EnvChainGet en.s.envs.val env (k - 1 - i.val) u ∧ u ≠ Kernel.nbe.UNUSED) ∧
            (∀ u, EnvChainGet en.s.envs.val env (k - 1 - i.val) u → RepR W en.s Γ u (σ i))) →
          (∀ i : Fin k, LooseIn W.nodes body (k - 1 - i.val + 1) →
            ∀ u, EnvChainGet en.s.envs.val env (k - 1 - i.val) u →
              ∃ (hu : u.val < en.s.vals.val.length) (lvl : U32) (ty : Kernel.nbe.V) (hlvl : lvl.val < n),
                (en.s.vals.val[u.val]'hu).val = .Neutral (.Var lvl ty) 0#u32 ∧
                σ i = .var ⟨lvl.val, hlvl⟩ ∧ RepR W en.s Γ ty (Ctx.get ⟨lvl.val, hlvl⟩ Γ)) →
          (∃ (hx : x.val < en.s.vals.val.length) (lvl : U32) (dv : Kernel.nbe.V),
            (en.s.vals.val[x.val]'hx).val = .Neutral (.Var lvl dv) 0#u32 ∧
            lvl.val = n ∧ RepR W en.s Γ dv D) →
          (check1 = true → ∃ u, UnivDenotes (arenaCell en'.s.u.levels) W.ps W.hnodup l u ∧
            W.E[Γ.snoc D] ⊢ b.subst σ.lift : .sort u) ∧
          ((∃ T₀, W.E[Γ.snoc D] ⊢ b.subst σ.lift : T₀) →
            ∃ u, UnivDenotes (arenaCell en'.s.u.levels) W.ps W.hnodup l u ∧
              W.E[Γ.snoc D] ⊢ b.subst σ.lift : .sort u))

def ConvCSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine.conv.closure → Kernel.nbe.Engine →
      Result ((core.result.Result Kernel.nbe.Step Kernel.nbe.Failure) × Kernel.nbe.Engine)) : Prop :=
  ∀ x y en rank,
    EngineWF W en →
    CutConvEligible W (engineMetas en) en.s rank x y →
    x ≠ y →
    ∀ res en', fn (x, y) en = Result.ok (res, en') →
      EngineExtends en en' ∧ EngineWF W en' ∧
      (res = .Ok (.Done true) → StrongConvPost W en'.s x y) ∧
      (∀ a b, res = .Ok (.Next a b) →
        CutConvEligible W (engineMetas en') en'.s rank a b ∧
        (∀ s', StoreExtends en'.s s' → StrongConvPost W s' a b → StrongConvPost W s' x y))

def ConvPisCSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine.conv_pis.closure → Unit →
      Result ((core.result.Result Bool Kernel.nbe.Failure) × Kernel.nbe.Engine.conv_pis.closure ×
        (Kernel.nbe.Engine.conv_pis.closure → Kernel.nbe.Engine.conv_pis.closure) ×
        (Kernel.nbe.Engine.conv_pis.closure → Kernel.nbe.Engine.conv_pis.closure) ×
        (Kernel.nbe.Engine.conv_pis.closure → Kernel.nbe.Engine.conv_pis.closure))) : Prop :=
  ∀ x y en d0 rank,
    EngineWF W en →
    CutPiValue W (engineMetas en) en.s x →
    CutPiValue W (engineMetas en) en.s y →
    CutConvEligible W (engineMetas en) en.s (rank + 1) x y →
    ∀ res c' b1 b2 b3, fn (x, y, en, d0) () = Result.ok (res, c', b1, b2, b3) →
      let (_, _, en', _) := b3 c'
      EngineExtendsLoose en en' ∧ EngineWF W en' ∧
      (res = .Ok true → StrongConvPost W en'.s x y)

/-! ### Master vertical-cut invariant across the 178-definition mutual block -/

structure CutContract (W : EvalWorld) (f : MutualTuple) : Prop where
  eval           : EvalSpec W (proj_eval f)
  eval_leaf      : EvalLeafSpec W (proj_eval_leaf f)
  eval_memo      : EvalCompSpec W (proj_eval_memo f)
  eval_memo_c    : EvalMemoCSpec W id (proj_eval_memo_c f)
  eval_memo_c1   : EvalMemoCSpec W id (proj_eval_memo_c1 f)
  eval_memo_c2   : EvalMemoCSpec W id (proj_eval_memo_c2 f)
  eval_compound  : EvalCompSpec W (proj_eval_compound f)
  whnf           : WhnfSpec W (proj_whnf f)
  whnf_walk      : WhnfWalkSpec W (proj_whnf_walk f)
  whnf_walk_loop0 : WhnfWalkLoop0Spec W (proj_whnf_walk_loop0 f)
  step           : StepSpec W (proj_step f)
  step_c         : StepCSpec W (proj_step_c f)
  sort_level     : SortLevelSpec W (proj_sort_level f)
  source_sort_level : SourceSortLevelSpec W (proj_source_sort_level f)
  head_type      : HeadTypeSpec W (proj_head_type f)
  value_type     : ValueTypeSpec W (proj_value_type f)
  lam_domain     : LamDomainSpec W (proj_lam_domain f)
  instantiate    : InstantiateSpec W (proj_instantiate f)
  infer          : InferSpec W (proj_infer f)
  infer_c        : InferCSpec W (fun p => (true, p.1, p.2)) (proj_infer_c f)
  infer_c1       : InferCSpec W id (proj_infer_c1 f)
  infer_c2       : InferCSpec W id (proj_infer_c2 f)
  infer_compound : InferCompSpec W (proj_infer_compound f)
  infer_compound_c  : InferCompPairCSpec W id (proj_infer_compound_c f)
  infer_compound_c2 : InferCompPairCSpec W id (proj_infer_compound_c2 f)
  infer_compound_c4 : InferCompC4Spec W (proj_infer_compound_c4 f)
  conv_types     : ConvSpec W (proj_conv_types f)
  conv           : ConvSpec W (proj_conv f)
  conv_loop0     : ConvLoop0Spec W (proj_conv_loop0 f)
  conv_c         : ConvCSpec W (proj_conv_c f)
  conv_step      : ConvStepSpec W (proj_conv_step f)
  conv_pis       : ConvPisSpec W (proj_conv_pis f)
  conv_pis_c     : ConvPisCSpec W (proj_conv_pis_c f)
  conv_pis_loop  : ConvPisLoopSpec W (proj_conv_pis_loop f)

/-! ### Admissibility of `CutContract W` -/

theorem admissible_result_pair {A B : Type _} (P : A → B → Prop) :
    @Lean.Order.admissible (Result (A × B)) inferInstance
      (fun r => ∀ a b, r = Result.ok (a, b) → P a b) := by
  have h := admissible_result_ok (fun p : A × B => P p.1 p.2)
  intro c hc hmem a b hab
  exact h c hc (fun x hx p hp => hmem x hx p.1 p.2 hp) (a, b) hab

theorem admissible_result_quad {A B C D : Type _} (P : A → B → C → D → Prop) :
    @Lean.Order.admissible (Result (A × B × C × D)) inferInstance
      (fun r => ∀ a b c d, r = Result.ok (a, b, c, d) → P a b c d) := by
  have h := admissible_result_ok (fun p : A × B × C × D => P p.1 p.2.1 p.2.2.1 p.2.2.2)
  intro c hc hmem a b c0 d hab
  exact h c hc (fun x hx p hp => hmem x hx p.1 p.2.1 p.2.2.1 p.2.2.2 hp) (a, b, c0, d) hab

theorem admissible_result_quint {A B C D E : Type _} (P : A → B → C → D → E → Prop) :
    @Lean.Order.admissible (Result (A × B × C × D × E)) inferInstance
      (fun r => ∀ a b c d e, r = Result.ok (a, b, c, d, e) → P a b c d e) := by
  have h := admissible_result_ok (fun p : A × B × C × D × E => P p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  intro c hc hmem a b c0 d e hab
  exact h c hc (fun x hx p hp => hmem x hx p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 hp) (a, b, c0, d, e) hab

theorem admissible_apply_arg {A : Type} {B : Type} {iB : Lean.Order.CCPO B}
    (a : A) {P : B → Prop} (h : @Lean.Order.admissible B iB P) :
    @Lean.Order.admissible (A → B) (@Lean.Order.instCCPOPi A (fun _ => B) (fun _ => iB))
      (fun fn => P (fn a)) :=
  @Lean.Order.admissible_apply A (fun _ => B) (fun _ => iB) (fun _ b => P b) a h

/-- Every component of `CutContract W` is CCPO-admissible, hence `CutContract W` itself is
CCPO-admissible on the 178-component `MutualTuple`! -/
theorem admissible_CutContract (W : EvalWorld) :
    @Lean.Order.admissible MutualTuple instCCPO_mutual (CutContract W) := by
  intro c hc hmem
  constructor
  · exact admissible_proj_eval (EvalSpec W)
      (admissible_pi_prop fun en => admissible_pi_prop fun env => admissible_pi_prop fun e =>
        admissible_imp_const fun _ => admissible_imp_const fun _ => admissible_imp_const fun _ =>
        (admissible_apply_arg en (admissible_apply_arg env (admissible_apply_arg e (admissible_result_pair _)))))
      c hc (fun x hx => (hmem x hx).eval)
  · exact admissible_proj_eval_leaf (EvalLeafSpec W)
      (admissible_pi_prop fun en => admissible_pi_prop fun env => admissible_pi_prop fun e =>
        admissible_imp_const fun _ => admissible_imp_const fun _ => admissible_imp_const fun _ =>
        (admissible_apply_arg en (admissible_apply_arg env (admissible_apply_arg e (admissible_result_pair _)))))
      c hc (fun x hx => (hmem x hx).eval_leaf)
  · exact admissible_proj_eval_memo (EvalCompSpec W)
      (admissible_pi_prop fun en => admissible_pi_prop fun env => admissible_pi_prop fun e =>
        admissible_imp_const fun _ => admissible_imp_const fun _ => admissible_imp_const fun _ =>
        admissible_imp_const fun _ => (admissible_apply_arg en (admissible_apply_arg env (admissible_apply_arg e (admissible_result_pair _)))))
      c hc (fun x hx => (hmem x hx).eval_memo)
  · exact admissible_proj_eval_memo_c (EvalMemoCSpec W id)
      (admissible_pi_prop fun cl => admissible_pi_prop fun en =>
        admissible_imp_const fun _ => admissible_imp_const fun _ => admissible_imp_const fun _ =>
        admissible_imp_const fun _ => (admissible_apply_arg cl (admissible_apply_arg en (admissible_result_pair _))))
      c hc (fun x hx => (hmem x hx).eval_memo_c)
  · exact admissible_proj_eval_memo_c1 (EvalMemoCSpec W id)
      (admissible_pi_prop fun cl => admissible_pi_prop fun en =>
        admissible_imp_const fun _ => admissible_imp_const fun _ => admissible_imp_const fun _ =>
        admissible_imp_const fun _ => (admissible_apply_arg cl (admissible_apply_arg en (admissible_result_pair _))))
      c hc (fun x hx => (hmem x hx).eval_memo_c1)
  · exact admissible_proj_eval_memo_c2 (EvalMemoCSpec W id)
      (admissible_pi_prop fun cl => admissible_pi_prop fun en =>
        admissible_imp_const fun _ => admissible_imp_const fun _ => admissible_imp_const fun _ =>
        admissible_imp_const fun _ => (admissible_apply_arg cl (admissible_apply_arg en (admissible_result_pair _))))
      c hc (fun x hx => (hmem x hx).eval_memo_c2)
  · exact admissible_proj_eval_compound (EvalCompSpec W)
      (admissible_pi_prop fun en => admissible_pi_prop fun env => admissible_pi_prop fun e =>
        admissible_imp_const fun _ => admissible_imp_const fun _ => admissible_imp_const fun _ =>
        admissible_imp_const fun _ => (admissible_apply_arg en (admissible_apply_arg env (admissible_apply_arg e (admissible_result_pair _)))))
      c hc (fun x hx => (hmem x hx).eval_compound)
  · exact admissible_proj_whnf (WhnfSpec W)
      (admissible_pi_prop fun en => admissible_pi_prop fun v =>
        admissible_imp_const fun _ => admissible_imp_const fun _ =>
        (admissible_apply_arg en (admissible_apply_arg v (admissible_result_pair _))))
      c hc (fun x hx => (hmem x hx).whnf)
  · exact admissible_proj_whnf_walk (WhnfWalkSpec W)
      (admissible_pi_prop fun en => admissible_pi_prop fun v =>
        admissible_imp_const fun _ => admissible_imp_const fun _ =>
        (admissible_apply_arg en (admissible_apply_arg v (admissible_result_pair _))))
      c hc (fun x hx => (hmem x hx).whnf_walk)
  · exact admissible_proj_whnf_walk_loop0 (WhnfWalkLoop0Spec W)
      (admissible_pi_prop fun en => admissible_pi_prop fun v0 => admissible_pi_prop fun v1 =>
        admissible_pi_prop fun tr => admissible_pi_prop fun e0 =>
        admissible_imp_const fun _ => admissible_imp_const fun _ => admissible_imp_const fun _ =>
        (admissible_apply_arg en (admissible_apply_arg v0 (admissible_apply_arg v1 (admissible_apply_arg tr (admissible_apply_arg e0 (admissible_result_ok _)))))))
      c hc (fun x hx => (hmem x hx).whnf_walk_loop0)
  · exact admissible_proj_step (StepSpec W)
      (admissible_pi_prop fun en => admissible_pi_prop fun v => admissible_pi_prop fun b =>
        admissible_imp_const fun _ => admissible_imp_const fun _ =>
        (admissible_apply_arg en (admissible_apply_arg v (admissible_apply_arg b (admissible_result_pair _)))))
      c hc (fun x hx => (hmem x hx).step)
  · exact admissible_proj_step_c (StepCSpec W)
      (admissible_pi_prop fun h => admissible_pi_prop fun sp => admissible_pi_prop fun v =>
        admissible_pi_prop fun b => admissible_pi_prop fun en =>
        admissible_imp_const fun _ => admissible_imp_const fun _ =>
        admissible_apply_arg (h, sp, v, b) (admissible_apply_arg en (admissible_result_pair _)))
      c hc (fun x hx => (hmem x hx).step_c)
  · exact admissible_proj_sort_level (SortLevelSpec W)
      (admissible_pi_prop fun en => admissible_pi_prop fun t =>
        admissible_imp_const fun _ => admissible_imp_const fun _ =>
        (admissible_apply_arg en (admissible_apply_arg t (admissible_result_pair _))))
      c hc (fun x hx => (hmem x hx).sort_level)
  · exact admissible_proj_source_sort_level (SourceSortLevelSpec W)
      (admissible_pi_prop fun en => admissible_pi_prop fun t =>
        admissible_pi_prop fun env => admissible_pi_prop fun src =>
        admissible_imp_const fun _ => admissible_imp_const fun _ =>
        (admissible_apply_arg en (admissible_apply_arg t (admissible_apply_arg env (admissible_apply_arg src (admissible_result_pair _))))))
      c hc (fun x hx => (hmem x hx).source_sort_level)
  · exact admissible_proj_head_type (HeadTypeSpec W)
      (admissible_pi_prop fun en => admissible_pi_prop fun lvl => admissible_pi_prop fun ty =>
        admissible_imp_const fun _ =>
        admissible_apply_arg en (admissible_apply_arg (Kernel.nbe.Head.Var lvl ty) (admissible_result_pair _)))
      c hc (fun x hx => (hmem x hx).head_type)
  · exact admissible_proj_value_type (ValueTypeSpec W)
      (admissible_pi_prop fun en => admissible_pi_prop fun v =>
        admissible_pi_prop fun lvl => admissible_pi_prop fun ty =>
        admissible_imp_const fun _ => admissible_imp_const fun _ =>
        (admissible_apply_arg en (admissible_apply_arg v (admissible_result_pair _))))
      c hc (fun x hx => (hmem x hx).value_type)
  · exact admissible_proj_lam_domain (LamDomainSpec W)
      (admissible_pi_prop fun en => admissible_pi_prop fun v =>
        admissible_imp_const fun _ => admissible_imp_const fun _ =>
        (admissible_apply_arg en (admissible_apply_arg v (admissible_result_pair _))))
      c hc (fun x hx => (hmem x hx).lam_domain)
  · exact admissible_proj_instantiate (InstantiateSpec W)
      (admissible_pi_prop fun en => admissible_pi_prop fun p => admissible_pi_prop fun a =>
        admissible_imp_const fun _ => admissible_imp_const fun _ => admissible_imp_const fun _ =>
        (admissible_apply_arg en (admissible_apply_arg p (admissible_apply_arg a (admissible_result_pair _)))))
      c hc (fun x hx => (hmem x hx).instantiate)
  · exact admissible_proj_infer (InferSpec W)
      (admissible_pi_prop fun en => admissible_pi_prop fun chk =>
        admissible_pi_prop fun env => admissible_pi_prop fun e =>
        admissible_imp_const fun _ => admissible_imp_const fun _ =>
        admissible_imp_const fun _ =>
        (admissible_apply_arg en (admissible_apply_arg chk (admissible_apply_arg env (admissible_apply_arg e (admissible_result_pair _))))))
      c hc (fun x hx => (hmem x hx).infer)
  · exact admissible_proj_infer_c (InferCSpec W (fun p => (true, p.1, p.2)))
      (admissible_pi_prop fun cl => admissible_pi_prop fun en =>
        admissible_imp_const fun _ => admissible_imp_const fun _ =>
        admissible_imp_const fun _ => admissible_imp_const fun _ =>
        (admissible_apply_arg cl (admissible_apply_arg en (admissible_result_pair _))))
      c hc (fun x hx => (hmem x hx).infer_c)
  · exact admissible_proj_infer_c1 (InferCSpec W id)
      (admissible_pi_prop fun cl => admissible_pi_prop fun en =>
        admissible_imp_const fun _ => admissible_imp_const fun _ =>
        admissible_imp_const fun _ => admissible_imp_const fun _ =>
        (admissible_apply_arg cl (admissible_apply_arg en (admissible_result_pair _))))
      c hc (fun x hx => (hmem x hx).infer_c1)
  · exact admissible_proj_infer_c2 (InferCSpec W id)
      (admissible_pi_prop fun cl => admissible_pi_prop fun en =>
        admissible_imp_const fun _ => admissible_imp_const fun _ =>
        admissible_imp_const fun _ => admissible_imp_const fun _ =>
        (admissible_apply_arg cl (admissible_apply_arg en (admissible_result_pair _))))
      c hc (fun x hx => (hmem x hx).infer_c2)
  · exact admissible_proj_infer_compound (InferCompSpec W)
      (admissible_pi_prop fun en => admissible_pi_prop fun chk =>
        admissible_pi_prop fun env => admissible_pi_prop fun e =>
        admissible_imp_const fun _ => admissible_imp_const fun _ =>
        admissible_imp_const fun _ => admissible_imp_const fun _ =>
        (admissible_apply_arg en (admissible_apply_arg chk (admissible_apply_arg env (admissible_apply_arg e (admissible_result_pair _))))))
      c hc (fun x hx => (hmem x hx).infer_compound)
  · exact admissible_proj_infer_compound_c (InferCompPairCSpec W id)
      (admissible_pi_prop fun cl => admissible_pi_prop fun en => admissible_pi_prop fun x =>
        admissible_imp_const fun _ => admissible_imp_const fun _ =>
        admissible_imp_const fun _ => admissible_imp_const fun _ =>
        admissible_apply_arg cl (admissible_apply_arg (en, x) (admissible_result_pair _)))
      c hc (fun x hx => (hmem x hx).infer_compound_c)
  · exact admissible_proj_infer_compound_c2 (InferCompPairCSpec W id)
      (admissible_pi_prop fun cl => admissible_pi_prop fun en => admissible_pi_prop fun x =>
        admissible_imp_const fun _ => admissible_imp_const fun _ =>
        admissible_imp_const fun _ => admissible_imp_const fun _ =>
        admissible_apply_arg cl (admissible_apply_arg (en, x) (admissible_result_pair _)))
      c hc (fun x hx => (hmem x hx).infer_compound_c2)
  · exact admissible_proj_infer_compound_c4 (InferCompC4Spec W)
      (admissible_pi_prop fun env => admissible_pi_prop fun chk => admissible_pi_prop fun body =>
        admissible_pi_prop fun en => admissible_pi_prop fun x =>
        admissible_imp_const fun _ => admissible_imp_const fun _ =>
        admissible_imp_const fun _ => admissible_imp_const fun _ =>
        admissible_apply_arg (env, chk, body) (admissible_apply_arg (en, x) (admissible_result_pair _)))
      c hc (fun x hx => (hmem x hx).infer_compound_c4)
  · exact admissible_proj_conv_types (ConvSpec W)
      (admissible_pi_prop fun en => admissible_pi_prop fun x => admissible_pi_prop fun y =>
        admissible_pi_prop fun rank => admissible_imp_const fun _ => admissible_imp_const fun _ =>
        (admissible_apply_arg en (admissible_apply_arg x (admissible_apply_arg y (admissible_result_pair _)))))
      c hc (fun x hx => (hmem x hx).conv_types)
  · exact admissible_proj_conv (ConvSpec W)
      (admissible_pi_prop fun en => admissible_pi_prop fun x => admissible_pi_prop fun y =>
        admissible_pi_prop fun rank => admissible_imp_const fun _ => admissible_imp_const fun _ =>
        (admissible_apply_arg en (admissible_apply_arg x (admissible_apply_arg y (admissible_result_pair _)))))
      c hc (fun x hx => (hmem x hx).conv)
  · exact admissible_proj_conv_loop0 (ConvLoop0Spec W)
      (admissible_pi_prop fun en => admissible_pi_prop fun x => admissible_pi_prop fun y =>
        admissible_pi_prop fun x1 => admissible_pi_prop fun y1 => admissible_pi_prop fun vis =>
        admissible_pi_prop fun eager => admissible_pi_prop fun e0 => admissible_pi_prop fun rank =>
        admissible_imp_const fun _ => admissible_imp_const fun _ => admissible_imp_const fun _ =>
        (admissible_apply_arg en (admissible_apply_arg x (admissible_apply_arg y (admissible_apply_arg x1 (admissible_apply_arg y1 (admissible_apply_arg vis (admissible_apply_arg eager (admissible_apply_arg e0 (admissible_result_ok _))))))))))
      c hc (fun x hx => (hmem x hx).conv_loop0)
  · exact admissible_proj_conv_c (ConvCSpec W)
      (admissible_pi_prop fun x => admissible_pi_prop fun y => admissible_pi_prop fun en =>
        admissible_pi_prop fun rank => admissible_imp_const fun _ => admissible_imp_const fun _ =>
        admissible_imp_const fun _ => admissible_apply_arg (x, y) (admissible_apply_arg en (admissible_result_pair _)))
      c hc (fun x hx => (hmem x hx).conv_c)
  · exact admissible_proj_conv_step (ConvStepSpec W)
      (admissible_pi_prop fun en => admissible_pi_prop fun x => admissible_pi_prop fun y =>
        admissible_pi_prop fun rank => admissible_imp_const fun _ => admissible_imp_const fun _ =>
        admissible_imp_const fun _ => (admissible_apply_arg en (admissible_apply_arg x (admissible_apply_arg y (admissible_result_pair _)))))
      c hc (fun x hx => (hmem x hx).conv_step)
  · exact admissible_proj_conv_pis (ConvPisSpec W)
      (admissible_pi_prop fun en => admissible_pi_prop fun x => admissible_pi_prop fun y =>
        admissible_pi_prop fun rank => admissible_imp_const fun _ => admissible_imp_const fun _ =>
        admissible_imp_const fun _ => admissible_imp_const fun _ =>
        (admissible_apply_arg en (admissible_apply_arg x (admissible_apply_arg y (admissible_result_pair _)))))
      c hc (fun x hx => (hmem x hx).conv_pis)
  · exact admissible_proj_conv_pis_c (ConvPisCSpec W)
      (admissible_pi_prop fun x => admissible_pi_prop fun y => admissible_pi_prop fun en =>
        admissible_pi_prop fun d0 => admissible_pi_prop fun rank =>
        admissible_imp_const fun _ => admissible_imp_const fun _ =>
        admissible_imp_const fun _ => admissible_imp_const fun _ =>
        admissible_apply_arg (x, y, en, d0) (admissible_apply_arg () (admissible_result_quint _)))
      c hc (fun x hx => (hmem x hx).conv_pis_c)
  · exact admissible_proj_conv_pis_loop (ConvPisLoopSpec W)
      (admissible_pi_prop fun x => admissible_pi_prop fun y => admissible_pi_prop fun en =>
        admissible_pi_prop fun d0 => admissible_pi_prop fun rank =>
        admissible_imp_const fun _ => admissible_imp_const fun _ =>
        admissible_imp_const fun _ => admissible_imp_const fun _ =>
        (admissible_apply_arg x (admissible_apply_arg y (admissible_apply_arg en (admissible_apply_arg d0 (admissible_result_quad _))))))
      c hc (fun x hx => (hmem x hx).conv_pis_loop)

end Probe
