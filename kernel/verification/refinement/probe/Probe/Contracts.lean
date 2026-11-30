import Probe.Decode
import Probe.Mutual
import Probe.Tactics

/-!
# Restated Evaluator Contracts, Split `StoreInv`, and Step-One Induction Harness

Addresses every finding of both reviews (`evaluator-probe-neon.md` and
`review-fable-probe-ec397c0c62.md`) and the blueprint author's clarifications:

1. **One definition per postcondition**, defined in `Probe.Decode` and shared verbatim between
   the cache invariants (`CachesInv`) and the function specifications.
2. **Split `StoreInv`** into `StoreCore` (non-circular structural/interning invariant in
   `Probe.Decode`) and `CachesInv` (semantic cache invariants), so `StrongConvPost` and cache
   invariants quantify over compatible `StoreCore` extensions without circularity or bare
   extensions.
3. **Blueprint postconditions only**:
   - `EvalPost` / `WhnfPost` / `DomainPost` / `InstPost` are conditional typed equalities
     (no exact-reading shortcut, no `IsCutWhnfVal`).
   - `InferFullPost` constructs `ExprDenotes`, typing, and alternate-reading agreement
     (yielding `TypedRead` directly at root, no assumed reading, no concrete result-shape
     clauses like `env' = env ∨ env' = ROOT`).
   - `StrongConvPost` has NO eligibility premise (`CutConvEligible` deleted) and NO `A ≃ B`
     premise.
   - Partial rigid assignment `ρ : Nat → Option (Var n)` universally quantified over all
     well-formed `Γ` (no `en.d = n`, no closed-term strengthening).
   - Scope stamps (`s.scopes`, `ANY_SCOPE`, `en.scope`) and `level_allowed` check tracked
     explicitly (no `sortLevelsValid`).
4. **Isolated `StepOneSlice` section**: clearly separates the temporary cut-boundary reachability
   guards (needed only while the remaining 152 of 178 mutual components are unproved) from the
   blueprint postconditions and cache invariants.
5. **`admissible_StepOneContract`** proved in one line by `admissible_struct`.
-/

open Aeneas Aeneas.Std Metalean Leap.EndStatement Leap.Refinement.Levels Leap.Refinement.Terms
open Probe.Mutual Probe.Tactics

namespace Probe

/-! ### 1. Semantic Cache Invariants (`CachesInv`) and `StoreInv` -/

/-- Semantic invariants for all evaluator caches in `Kernel.nbe.Store`. Every field directly
reuses the authoritative operation postcondition from `Probe.Decode`. -/
structure CachesInv (W : EvalWorld) (s : Kernel.nbe.Store) : Prop where
  evalInv : TableInv s.eval fun env e v => EvalPost W s env e v
  constsInv : TableInv s.consts fun sub e v =>
    ∀ env : U32,
      (∃ (he : env.val < s.envs.val.length),
        let nd := s.envs.val[env.val]'he
        nd.subst = sub ∧ nd.len = 0#u32) →
      EvalPost W s env e v
  inferInv : TableInv s.infer fun env e p =>
    InferOnlyPost W s env e p.1 ∧
    ((p.2 = ANY_SCOPE ∧ W.unsafe_ = false) ∨
      (p.2 ≠ 0#u32 ∧ p.2 ≠ ANY_SCOPE ∧ ScopeMatches s p.2 W.ps W.unsafe_ W.partial_) →
      InferFullPost W s env e p.1)
  constInferInv : TableInv s.const_infer fun _ e entry =>
    ∃ cname us, W.nodes e.val = some (.Const cname us) ∧
      ConstTypePost W s cname entry.2.1 entry.1 ∧
      (entry.2.2 ≠ 0#u32 ∧ ScopeMatches s entry.2.2 W.ps W.unsafe_ W.partial_ →
        ConstCheckPost W s cname entry.2.1)
  constTypesInv : HashMapInv s.const_types fun k vt => ConstTypePost W s k.1 k.2 vt
  instsInv : LossyInv s.insts fun p a res => InstPost W s p a res
  whnfOrDomainInv : ∀ v : U32, (hv : v.val < s.vals.val.length) →
    let sl := s.vals.val[v.val]'hv
    sl.whnf_or_domain ≠ NONE_U32 →
    match sl.val with
    | .Neutral _ _ => WhnfPost W s v sl.whnf_or_domain
    | .Lam _ _ _ | .Pi _ _ _ | .LamType _ _ _ => DomainPost W s v sl.whnf_or_domain
    | _ => True
  redInv : ∀ v : U32, (hv : v.val < s.vals.val.length) →
    let sl := s.vals.val[v.val]'hv
    sl.red ≠ NONE_U32 → sl.red ≠ STUCK_U32 → WhnfPost W s v sl.red
  typesInv : HashMapInv s.types fun v vt => InferValPost W s v vt
  equalInv : ∀ idx : Fin 2,
    TableInv (s.equal.val[idx.val]'(by rw [s.equal.property]; exact idx.isLt)) fun x y _ =>
      StrongConvPost W s x y
  levelEqsInv : HashMapInv s.level_eqs fun p b =>
    b = true → ∀ u₁ u₂,
      UnivDenotes (arenaCell s.u.levels) W.ps W.hnodup p.1 u₁ →
      UnivDenotes (arenaCell s.u.levels) W.ps W.hnodup p.2 u₂ →
      u₁ = u₂

/-- Complete store invariant: structural `StoreCore` + semantic `CachesInv`. -/
structure StoreInv (W : EvalWorld) (s : Kernel.nbe.Store) : Prop extends
    StoreCore W s, CachesInv W s

/-! ### 2. Engine Invariant (`EngineWF`) and Extension (`EngineExtends`) -/

/-- Well-formedness of an `nbe.Engine` relative to `EvalWorld W`. -/
structure EngineWF (W : EvalWorld) (en : Kernel.nbe.Engine) : Prop where
  store : StoreInv W en.s
  declSound : EnvDeclSound W en.env
  nodesAgree : ∀ i, i < en.nodes.val.length → en.nodes.val[i]? = W.nodes i
  arenaNodesAgree : ∀ i, arenaCell en.t.scope.nodes i = W.nodes i
  metaAgree : ∀ i, i < en.meta.val.length → en.meta.val[i]? = W.meta i
  arenaMetaAgree : ∀ i, arenaCell en.t.scope.meta i = W.meta i
  srcLevelsWF : LevelArenaWF en.t.u.levels
  srcLevelsAgree : ∀ i, arenaCell en.t.u.levels i = W.srcLevels i
  metaWF : MetaWF W
  paramsEq : en.params.val = W.ps
  unsafeEq : en.unsafe_ = W.unsafe_
  scopeValid : en.scope ≠ 0#u32 ∧ en.scope ≠ ANY_SCOPE ∧
    ScopeMatches en.s en.scope W.ps W.unsafe_ W.partial_
  noTrial : en.first_trial_env = NONE_U32
  noLocals : en.locals.val = []

/-- Monotone engine transition preserving ambient configuration and extending the store. -/
structure EngineExtends (en en' : Kernel.nbe.Engine) : Prop where
  nodesEq : en'.nodes = en.nodes
  metaEq : en'.meta = en.meta
  envEq : en'.env = en.env
  paramsEq : en'.params = en.params
  unsafeEq : en'.unsafe_ = en.unsafe_
  scopeEq : en'.scope = en.scope
  dEq : en'.d = en.d
  depthEq : en'.depth = en.depth
  depthLimitEq : en'.depth_limit = en.depth_limit
  firstTrialEq : en'.first_trial_env = en.first_trial_env
  localsEq : en'.locals = en.locals
  storeExt : StoreExtends en.s en'.s

theorem EngineExtends.refl (en : Kernel.nbe.Engine) : EngineExtends en en where
  nodesEq := rfl
  metaEq := rfl
  envEq := rfl
  paramsEq := rfl
  unsafeEq := rfl
  scopeEq := rfl
  dEq := rfl
  depthEq := rfl
  depthLimitEq := rfl
  firstTrialEq := rfl
  localsEq := rfl
  storeExt := StoreExtends.refl en.s

theorem EngineExtends.trans {en₁ en₂ en₃ : Kernel.nbe.Engine}
    (h₁₂ : EngineExtends en₁ en₂) (h₂₃ : EngineExtends en₂ en₃) : EngineExtends en₁ en₃ where
  nodesEq := h₂₃.nodesEq.trans h₁₂.nodesEq
  metaEq := h₂₃.metaEq.trans h₁₂.metaEq
  envEq := h₂₃.envEq.trans h₁₂.envEq
  paramsEq := h₂₃.paramsEq.trans h₁₂.paramsEq
  unsafeEq := h₂₃.unsafeEq.trans h₁₂.unsafeEq
  scopeEq := h₂₃.scopeEq.trans h₁₂.scopeEq
  dEq := h₂₃.dEq.trans h₁₂.dEq
  depthEq := h₂₃.depthEq.trans h₁₂.depthEq
  depthLimitEq := h₂₃.depthLimitEq.trans h₁₂.depthLimitEq
  firstTrialEq := h₂₃.firstTrialEq.trans h₁₂.firstTrialEq
  localsEq := h₂₃.localsEq.trans h₁₂.localsEq
  storeExt := h₁₂.storeExt.trans h₂₃.storeExt

/-! ### 3. Step-One Slice Reachability Guards (Isolated from Blueprint Postconditions)

These predicates restrict the mutual induction ONLY while the remaining 152 of 178 mutual
components are not yet proved. They do NOT appear inside `RepR`, `StoreInv`, `EvalPost`,
`WhnfPost`, `InferFullPost`, `InferOnlyPost`, `DomainPost`, `ConstTypePost`, or `StrongConvPost`.
-/

/-- Value-shape invariant of stores produced on the step-one path (`P`, `idProp`, `D`):
every allocated value is `Unused`, `Sort`, `Pi`, or a bare rigid `Neutral (Var _ _) 0`. -/
def StepOneVals (s : Kernel.nbe.Store) : Prop :=
  ∀ i (hi : i < s.vals.val.length),
    match (s.vals.val[i]'hi).val with
    | .Unused | .«Sort» _ | .Pi _ _ _ => True
    | .Neutral (.Var _ _) sp => sp = 0#u32
    | _ => False

/-- Expressions evaluated by `eval` on the step-one path (`Sort`, closed `Pi` of `Sort`s). -/
inductive StepOneEvalExpr (W : EvalWorld) : U32 → Prop where
  | sort {e l} :
      W.nodes e.val = some (.«Sort» l) →
      StepOneEvalExpr W e
  | pi {e d b} :
      W.nodes e.val = some (.Pi d b) →
      (∀ i, ¬ LooseIn W.nodes e i) →
      ¬ HasFree W.nodes e →
      StepOneEvalExpr W d →
      StepOneEvalExpr W b →
      StepOneEvalExpr W e

/-- Canonical `Sort 0` handle uniqueness in a step-one store: every `Val::Sort 0` slot is
interned to the same handle (`s.sorts` / `s.prop_val`), and level `0` is the only level in
`s.u.levels` denoting `.zero`. -/
structure StepOneStore (W : EvalWorld) (s : Kernel.nbe.Store) : Prop where
  vals : StepOneVals s
  sortsUnique : ∀ v₁ v₂ : U32,
    slotVal s v₁ = some (.«Sort» 0#u32) →
    slotVal s v₂ = some (.«Sort» 0#u32) → v₁ = v₂
  zeroLevelUnique : ∀ l : U32,
    UnivDenotes (arenaCell s.u.levels) W.ps W.hnodup l .zero → l = 0#u32
  piBodiesInEval : ∀ i (hi : i < s.vals.val.length),
    ∀ dom env body, (s.vals.val[i]'hi).val = .Pi dom env body →
      StepOneEvalExpr W dom ∧ StepOneEvalExpr W body ∧
      ¬ HasFree W.nodes dom ∧ ¬ HasFree W.nodes body

/-- Expressions inferred by `infer` on the step-one path (`Bound`, `Sort`, monomorphic `Const`,
or closed `App` with non-`Lam` head whose domain and argument both have type `Prop`, matching
`D : Prop := idProp P`). -/
inductive StepOneInferExpr (W : EvalWorld) : U32 → Prop where
  | bound {e idx} :
      W.nodes e.val = some (.Bound idx) →
      StepOneInferExpr W e
  | sort {e l} :
      W.nodes e.val = some (.«Sort» l) →
      StepOneInferExpr W e
  | constMono {e cname} :
      W.nodes e.val = some (.Const cname none) →
      StepOneInferExpr W e
  | app {e f a} :
      W.nodes e.val = some (.App f a) →
      (∀ i, ¬ LooseIn W.nodes e i) →
      ¬ HasFree W.nodes e →
      (∀ d b, W.nodes f.val ≠ some (.Lam d b)) →
      StepOneInferExpr W f →
      StepOneInferExpr W a →
      (∀ f' T,
        ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup .nil (fun _ => none) f f' →
        (W.E[.nil] ⊢[W.K] f' : T) →
        ∃ (B : Expr W.ζ W.ps.length 1) (u : Level W.ps.length),
          W.E[.nil] ⊢[W.K] T ≡ .forallE (.sort .zero) B : .sort u) →
      (∀ a',
        ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup .nil (fun _ => none) a a' →
        W.E[.nil] ⊢[W.K] a' : .sort .zero) →
      StepOneInferExpr W e

/-- Combined engine invariant for the step-one slice: full blueprint `EngineWF` + `StepOneStore`. -/
def StepOneEngineWF (W : EvalWorld) (en : Kernel.nbe.Engine) : Prop :=
  EngineWF W en ∧ StepOneStore W en.s

/-- Declarations in `en.env` on the step-one path have monomorphic `StepOneEvalExpr` types
(satisfied by `P : Prop` and `idProp : Prop → Prop`). -/
def StepOneEnvDecls (W : EvalWorld) (env : Kernel.env.Environment) : Prop :=
  ∀ n d, Kernel.env.Environment.get env n = Result.ok (core.result.Result.Ok d) →
    d.params.val = [] ∧ StepOneEvalExpr W d.ty

/-- Step-one environment entries only hold `UNUSED_V` or bare rigids `Neutral (Var _ _) 0`. -/
def StepOneEnvEntries (s : Kernel.nbe.Store) (env : U32) : Prop :=
  ∃ k sub get, EnvDenotes s env k sub get ∧
    ∀ i u, get i = some u →
      u = UNUSED_V ∨ ∃ lvl ty, slotVal s u = some (.Neutral (.Var lvl ty) 0#u32)

/-- Step-one argument well-typedness at `Prop`: ensures `dom` and `at` both represent `.sort .zero`
so `conv_types(dom, at)` hits `x == y` on `D := idProp P` without needing `conv_cold`. -/
def StepOneArgPropMatch (W : EvalWorld) (s : Kernel.nbe.Store) (env a dom : U32) : Prop :=
  ∀ {n k : Nat} (Γ : Ctx W.ζ W.ps.length 0 n) (ρ : Nat → Option (Var n))
    (σ : Subst W.ζ W.ps.length k n),
    CtxWFR W.E W.K Γ →
    EnvRepOn W s Γ ρ env W.ps W.hnodup k Level.param σ (LooseIn W.nodes a) →
    (RepR W s Γ ρ dom (.sort .zero) ∧
      ∀ a', ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup
        (varTele k) (fun _ => none) a a' →
        W.E[Γ] ⊢[W.K] a'.subst σ : .sort .zero)

/-! ### 4. Per-Component Specifications (Exact Blueprint Postconditions) -/

/-- Helper: every returning call (`Ok` or Rust `Err`) preserves `StepOneEngineWF` and
`EngineExtends`. -/
def PreservesEngine (W : EvalWorld) (en en' : Kernel.nbe.Engine) : Prop :=
  StepOneEngineWF W en' ∧ EngineExtends en en'

def EvalSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.EnvId → U32 →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en env e,
    StepOneEngineWF W en →
    StepOneEnvDecls W en.env →
    env.val < en.s.envs.val.length →
    EnvRigidsBelow en.s en.d.val env →
    StepOneEvalExpr W e →
    ∀ r en', fn en env e = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      ∀ v, r = .Ok v → EvalPost W en'.s env e v

def EvalLeafSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.EnvId → U32 →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en env e,
    StepOneEngineWF W en →
    StepOneEnvDecls W en.env →
    env.val < en.s.envs.val.length →
    EnvRigidsBelow en.s en.d.val env →
    (∃ l, W.nodes e.val = some (.«Sort» l)) →
    ∀ r en', fn en env e = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      ∀ v, r = .Ok v → EvalPost W en'.s env e v

def EvalMemoSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.EnvId → U32 →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en env e,
    StepOneEngineWF W en →
    StepOneEnvDecls W en.env →
    env.val < en.s.envs.val.length →
    EnvRigidsBelow en.s en.d.val env →
    (∃ d b, W.nodes e.val = some (.Pi d b) ∧ StepOneEvalExpr W e) →
    ∀ r en', fn en env e = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      ∀ v, r = .Ok v → EvalPost W en'.s env e v

def EvalMemoC2Spec (W : EvalWorld)
    (fn : Kernel.nbe.Engine.eval_memo.closure_2 → Kernel.nbe.Engine →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ c en,
    let (env, e) := (c : Kernel.nbe.EnvId × U32)
    StepOneEngineWF W en →
    StepOneEnvDecls W en.env →
    env.val < en.s.envs.val.length →
    EnvRigidsBelow en.s en.d.val env →
    (∃ d b, W.nodes e.val = some (.Pi d b) ∧ StepOneEvalExpr W e) →
    ∀ r en', fn c en = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      ∀ v, r = .Ok v → EvalPost W en'.s env e v

def EvalCompoundSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.EnvId → U32 →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en env e,
    StepOneEngineWF W en →
    StepOneEnvDecls W en.env →
    env.val < en.s.envs.val.length →
    EnvRigidsBelow en.s en.d.val env →
    (∃ d b, W.nodes e.val = some (.Pi d b) ∧ StepOneEvalExpr W e) →
    ∀ r en', fn en env e = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      ∀ v, r = .Ok v → EvalPost W en'.s env e v

def WhnfSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en v,
    StepOneEngineWF W en →
    v.val < en.s.vals.val.length →
    ValRigidsBelow en.s en.d.val v →
    ∀ r en', fn en v = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      ∀ w, r = .Ok w → WhnfPost W en'.s v w

def WhnfWalkSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  WhnfSpec W fn

def WhnfWalkLoop0Spec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V → Kernel.nbe.V →
      smallvec.SmallVec (Array Kernel.nbe.V 8#usize) Kernel.nbe.V →
      Kernel.env.Environment →
      Result (Sum (Kernel.nbe.Engine × Kernel.nbe.V ×
        smallvec.SmallVec (Array Kernel.nbe.V 8#usize) Kernel.nbe.V × U32)
        (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine))) : Prop :=
  ∀ en v cur trail envRef,
    StepOneEngineWF W en →
    v.val < en.s.vals.val.length →
    cur.val < en.s.vals.val.length →
    ValRigidsBelow en.s en.d.val cur →
    (∀ u ∈ trail.data.val, u.val < en.s.vals.val.length ∧ WhnfPost W en.s u cur) →
    ∀ res, fn en v cur trail envRef = Result.ok res →
      match res with
      | .inl (en', cur', trail', _) =>
        PreservesEngine W en en' ∧
        WhnfPost W en'.s cur cur' ∧
        (∀ u ∈ trail'.data.val, u.val < en'.s.vals.val.length ∧ WhnfPost W en'.s u cur')
      | .inr (r, en') =>
        PreservesEngine W en en' ∧
        ∀ w, r = .Ok w → WhnfPost W en'.s cur w

def StepSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V → Bool →
      Result (core.result.Result (Option Kernel.nbe.V) Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en v whnfFlag,
    StepOneEngineWF W en →
    v.val < en.s.vals.val.length →
    ValRigidsBelow en.s en.d.val v →
    ∀ r en', fn en v whnfFlag = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      ∀ w, r = .Ok (some w) → WhnfPost W en'.s v w

def StepCSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine.step.closure → Kernel.nbe.Engine →
      Result (core.result.Result (Option Kernel.nbe.V) Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ c en,
    let (head, sp, v, _) := (c : Kernel.nbe.Head × U32 × Kernel.nbe.V × Bool)
    StepOneEngineWF W en →
    v.val < en.s.vals.val.length →
    slotVal en.s v = some (.Neutral head sp) →
    ValRigidsBelow en.s en.d.val v →
    ∀ r en', fn c en = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      ∀ w, r = .Ok (some w) → WhnfPost W en'.s v w

def LamDomainSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en v,
    StepOneEngineWF W en →
    StepOneEnvDecls W en.env →
    v.val < en.s.vals.val.length →
    ValRigidsBelow en.s en.d.val v →
    ∀ r en', fn en v = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      ∀ dv, r = .Ok dv → DomainPost W en'.s v dv

def TyValueSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.Ty →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en t,
    StepOneEngineWF W en →
    StepOneEnvDecls W en.env →
    (match t with
     | .Value v => v.val < en.s.vals.val.length ∧ ValRigidsBelow en.s en.d.val v
     | .Term env e => env.val < en.s.envs.val.length ∧ EnvRigidsBelow en.s en.d.val env ∧
         StepOneEvalExpr W e) →
    ∀ r en', fn en t = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      ∀ v, r = .Ok v →
        v.val < en'.s.vals.val.length ∧
        ValRigidsBelow en'.s en'.d.val v ∧
        ∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
          WorldCompat W W' → StoreExtends en'.s s' → StoreCore W' s' →
          ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
            (T : Expr W'.ζ W'.ps.length n),
            CtxWFR W'.E W'.K Γ →
            TyRep W' s' Γ ρ t T →
            ∃ T' : Expr W'.ζ W'.ps.length n,
              RepR W' s' Γ ρ v T' ∧
              ∀ S, (W'.E[Γ] ⊢[W'.K] T : S) → (W'.E[Γ] ⊢[W'.K] T ≡ T' : S)

def TyPiSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.Ty →
      Result (core.result.Result Kernel.nbe.Pi Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en t,
    StepOneEngineWF W en →
    StepOneEnvDecls W en.env →
    (match t with
     | .Value v => v.val < en.s.vals.val.length ∧ ValRigidsBelow en.s en.d.val v
     | .Term env e => env.val < en.s.envs.val.length ∧ EnvRigidsBelow en.s en.d.val env ∧
         StepOneEvalExpr W e) →
    ∀ r en', fn en t = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      ∀ pi, r = .Ok pi →
        (match pi with
         | .Term env d b => env.val < en'.s.envs.val.length ∧ EnvRigidsBelow en'.s en'.d.val env ∧
             StepOneEvalExpr W d ∧ StepOneEvalExpr W b
         | .Closure p env b => p.val < en'.s.vals.val.length ∧ ValRigidsBelow en'.s en'.d.val p ∧
             env.val < en'.s.envs.val.length ∧ EnvRigidsBelow en'.s en'.d.val env ∧
             (∃ dom, slotVal en'.s p = some (.Pi dom env b))
         | .Value p => p.val < en'.s.vals.val.length ∧ ValRigidsBelow en'.s en'.d.val p) ∧
        ∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
          WorldCompat W W' → StoreExtends en'.s s' → StoreCore W' s' →
          ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
            (T : Expr W'.ζ W'.ps.length n),
            CtxWFR W'.E W'.K Γ →
            TyRep W' s' Γ ρ t T →
            (∃ S, W'.E[Γ] ⊢[W'.K] T : S) →
            ∃ (D : Expr W'.ζ W'.ps.length n) (B : Expr W'.ζ W'.ps.length (n + 1)),
              PiRep W' s' Γ ρ pi D B ∧
              ∀ S, (W'.E[Γ] ⊢[W'.K] T : S) → (W'.E[Γ] ⊢[W'.K] T ≡ .forallE D B : S)

def PiDomainSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.Pi →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en pi,
    StepOneEngineWF W en →
    StepOneEnvDecls W en.env →
    (match pi with
     | .Term env d _ => env.val < en.s.envs.val.length ∧ EnvRigidsBelow en.s en.d.val env ∧
         StepOneEvalExpr W d
     | .Closure p _ _ | .Value p => p.val < en.s.vals.val.length ∧ ValRigidsBelow en.s en.d.val p) →
    ∀ r en', fn en pi = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      ∀ dv, r = .Ok dv →
        dv.val < en'.s.vals.val.length ∧
        ValRigidsBelow en'.s en'.d.val dv ∧
        ∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
          WorldCompat W W' → StoreExtends en'.s s' → StoreCore W' s' →
          ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
            (D : Expr W'.ζ W'.ps.length n) (B : Expr W'.ζ W'.ps.length (n + 1)),
            CtxWFR W'.E W'.K Γ →
            PiRep W' s' Γ ρ pi D B →
            ∃ D' : Expr W'.ζ W'.ps.length n,
              RepR W' s' Γ ρ dv D' ∧
              ∀ u, (W'.E[Γ] ⊢[W'.K] D : .sort u) → (W'.E[Γ] ⊢[W'.K] D ≡ D' : .sort u)

def PiApplySpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.Pi → Kernel.nbe.V →
      Result (core.result.Result Kernel.nbe.Ty Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en pi a,
    StepOneEngineWF W en →
    StepOneEnvDecls W en.env →
    a.val < en.s.vals.val.length →
    ValRigidsBelow en.s en.d.val a →
    (match pi with
     | .Term env _ b => env.val < en.s.envs.val.length ∧ EnvRigidsBelow en.s en.d.val env ∧
         StepOneEvalExpr W b
     | .Closure p env b => p.val < en.s.vals.val.length ∧ env.val < en.s.envs.val.length ∧
         EnvRigidsBelow en.s en.d.val env ∧ (∃ dom, slotVal en.s p = some (.Pi dom env b))
     | .Value _ => False) →
    ∀ r en', fn en pi a = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      ∀ t', r = .Ok t' →
        (match t' with
         | .Value v => v.val < en'.s.vals.val.length ∧ ValRigidsBelow en'.s en'.d.val v
         | .Term env' e' => env'.val < en'.s.envs.val.length ∧ EnvRigidsBelow en'.s en'.d.val env' ∧
             StepOneEvalExpr W e') ∧
        ∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
          WorldCompat W W' → StoreExtends en'.s s' → StoreCore W' s' →
          ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
            (D a' : Expr W'.ζ W'.ps.length n) (B : Expr W'.ζ W'.ps.length (n + 1)),
            CtxWFR W'.E W'.K Γ →
            PiRep W' s' Γ ρ pi D B →
            (RepR W' s' Γ ρ a a' ∨ (a = UNUSED_V ∧ ∀ b₁ b₂ : Expr W'.ζ W'.ps.length n,
              B.subst (Subst.id.extend b₁) = B.subst (Subst.id.extend b₂))) →
            ∃ R : Expr W'.ζ W'.ps.length n,
              TyRep W' s' Γ ρ t' R ∧
              ∀ u', (W'.E[Γ] ⊢[W'.K] B.subst (Subst.id.extend a') : .sort u') →
                (W'.E[Γ] ⊢[W'.K] B.subst (Subst.id.extend a') ≡ R : .sort u')

def ConstTypeSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → U32 → Kernel.nbe.List →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en cname lsIdx,
    StepOneEngineWF W en →
    StepOneEnvDecls W en.env →
    lsIdx.val < en.s.lists.val.length →
    ∀ r en', fn en cname lsIdx = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      ∀ vt, r = .Ok vt → ConstTypePost W en'.s cname lsIdx vt

def HeadTypeSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.Head →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en h,
    StepOneEngineWF W en →
    StepOneEnvDecls W en.env →
    (match h with
     | .Var lvl ty => lvl.val < en.d.val ∧ ty.val < en.s.vals.val.length ∧ ValRigidsBelow en.s en.d.val ty
     | .Const _ lsIdx _ => lsIdx.val < en.s.lists.val.length
     | _ => False) →
    ∀ r en', fn en h = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      ∀ vt, r = .Ok vt →
        vt.val < en'.s.vals.val.length ∧
        ValRigidsBelow en'.s en'.d.val vt ∧
        ∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
          WorldCompat W W' → StoreExtends en'.s s' → StoreCore W' s' →
          ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
            (e T : Expr W'.ζ W'.ps.length n),
            CtxWFR W'.E W'.K Γ →
            HeadRep W' s' Γ ρ h e →
            (W'.E[Γ] ⊢[W'.K] e : T) →
            ∃ T' : Expr W'.ζ W'.ps.length n,
              RepR W' s' Γ ρ vt T' ∧ (W'.E[Γ] ⊢[W'.K] e : T')

def ValueTypeSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en v,
    StepOneEngineWF W en →
    StepOneEnvDecls W en.env →
    v.val < en.s.vals.val.length →
    ValRigidsBelow en.s en.d.val v →
    (∃ lvl ty, slotVal en.s v = some (.Neutral (.Var lvl ty) 0#u32)) →
    ∀ r en', fn en v = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      ∀ vt, r = .Ok vt → InferValPost W en'.s v vt

def SortLevelSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V →
      Result (core.result.Result U32 Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en v,
    StepOneEngineWF W en →
    v.val < en.s.vals.val.length →
    ValRigidsBelow en.s en.d.val v →
    ∀ r en', fn en v = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      ∀ l, r = .Ok l → SortLevelPost W en'.s v l

def SourceSortLevelSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V → Kernel.nbe.EnvId → U32 →
      Result (core.result.Result U32 Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en v env src,
    StepOneEngineWF W en →
    v.val < en.s.vals.val.length →
    ValRigidsBelow en.s en.d.val v →
    ∀ r en', fn en v env src = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      ∀ l, r = .Ok l → SortLevelPost W en'.s v l

/-- Conversion spec: NO `CutConvEligible` and NO `A ≃ B` premise. Postcondition is the full
blueprint `StrongConvPost`. The `x = y` guard is solely the step-one cut boundary while `conv`
itself is not yet proved. -/
def ConvTypesSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V → Kernel.nbe.V →
      Result (core.result.Result Bool Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en x y,
    StepOneEngineWF W en →
    x.val < en.s.vals.val.length →
    y.val < en.s.vals.val.length →
    x = y →
    ∀ r en', fn en x y = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      (r = .Ok true → StrongConvPost W en'.s x y)

def CheckArgumentSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → U32 → Kernel.nbe.EnvId → U32 → Kernel.nbe.V →
      Kernel.nbe.Ty → Usize →
      Result (core.result.Result Unit Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en e env a dom fn_type rem,
    StepOneEngineWF W en →
    StepOneEnvDecls W en.env →
    env.val < en.s.envs.val.length →
    EnvRigidsBelow en.s en.d.val env →
    StepOneEnvEntries en.s env →
    dom.val < en.s.vals.val.length →
    ValRigidsBelow en.s en.d.val dom →
    StepOneInferExpr W a →
    StepOneArgPropMatch W en.s env a dom →
    ∀ r en', fn en e env a dom fn_type rem = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      (r = .Ok () →
        ∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
          WorldCompat W W' → StoreExtends en'.s s' → StoreCore W' s' →
          ∀ {n k : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
            (σ : Subst W'.ζ W'.ps.length k n) (D : Expr W'.ζ W'.ps.length n)
            (u : Level W'.ps.length),
            CtxWFR W'.E W'.K Γ →
            EnvRepOn W' s' Γ ρ env W'.ps W'.hnodup k Level.param σ (LooseIn W'.nodes a) →
            EnvTypedOn W' Γ σ (LooseIn W'.nodes a) →
            RepR W' s' Γ ρ dom D →
            (W'.E[Γ] ⊢[W'.K] D : .sort u) →
            ∃ a' : Expr W'.ζ W'.ps.length k,
              ExprDenotes W'.E W'.K W'.B W'.nodes W'.srcLevels W'.ps W'.hnodup
                (varTele k) (fun _ => none) a a' ∧
              (W'.E[Γ] ⊢[W'.K] a'.subst σ : D) ∧
              (∀ a₂ : Expr W'.ζ W'.ps.length k,
                ExprDenotes W'.E W'.K W'.B W'.nodes W'.srcLevels W'.ps W'.hnodup
                  (varTele k) (fun _ => none) a a₂ →
                (W'.E[Γ] ⊢[W'.K] a'.subst σ ≡ a₂.subst σ : D)))

def InferSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Bool → Kernel.nbe.EnvId → U32 →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en check env e,
    StepOneEngineWF W en →
    StepOneEnvDecls W en.env →
    env.val < en.s.envs.val.length →
    EnvRigidsBelow en.s en.d.val env →
    StepOneEnvEntries en.s env →
    StepOneInferExpr W e →
    check = true →
    ∀ r en', fn en check env e = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      ∀ vt, r = .Ok vt → InferOnlyPost W en'.s env e vt ∧ InferFullPost W en'.s env e vt

/-- Remaining peeled-application arguments in application order (head applied left-to-right). -/
def appSpineNode (nodes : Nat → Option Kernel.expr_ast.Node) : U32 → List U32 → U32 → Prop
  | head, [], cur => cur = head
  | head, a :: rest, cur => ∃ f, nodes cur.val = some (.App f a) ∧ appSpineNode nodes head rest f

def InferCompoundSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Bool → Kernel.nbe.EnvId → U32 →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en check env e,
    StepOneEngineWF W en →
    StepOneEnvDecls W en.env →
    env.val < en.s.envs.val.length →
    EnvRigidsBelow en.s en.d.val env →
    StepOneEnvEntries en.s env →
    (∃ f a, W.nodes e.val = some (.App f a) ∧ StepOneInferExpr W e) →
    check = true →
    ∀ r en', fn en check env e = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      ∀ vt, r = .Ok vt → InferOnlyPost W en'.s env e vt ∧ InferFullPost W en'.s env e vt

def InferC2Spec (W : EvalWorld)
    (fn : Kernel.nbe.Engine.infer.closure_2 → Kernel.nbe.Engine →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ c en,
    let (check, key, e) := (c : Bool × Kernel.nbe.EnvId × U32)
    StepOneEngineWF W en →
    StepOneEnvDecls W en.env →
    key.val < en.s.envs.val.length →
    EnvRigidsBelow en.s en.d.val key →
    StepOneEnvEntries en.s key →
    (∃ f a, W.nodes e.val = some (.App f a) ∧ StepOneInferExpr W e) →
    check = true →
    ∀ r en', fn c en = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      ∀ vt, r = .Ok vt → InferOnlyPost W en'.s key e vt ∧ InferFullPost W en'.s key e vt

/-- Remaining slice elements in reverse-iteration order for `infer_compound_loop1`. -/
def remainingRevArgs
    (iter : core.iter.adapters.enumerate.Enumerate (core.iter.adapters.rev.Rev (core.slice.iter.Iter U32))) :
    List U32 :=
  (iter.iter.iter.slice.val.drop iter.iter.iter.i).reverse

def InferCompoundLoop1Spec (W : EvalWorld)
    (fn : core.iter.adapters.enumerate.Enumerate (core.iter.adapters.rev.Rev (core.slice.iter.Iter U32)) →
      Kernel.nbe.Engine → Bool → Kernel.nbe.EnvId → U32 → U32 → Slice U32 →
      Kernel.nbe.EnvId → Usize → Kernel.nbe.Ty → U32 → Kernel.env.Environment →
      Slice U32 → Slice Kernel.expr_ast.Node → Slice Kernel.scope_backend.Meta →
      Kernel.env.Environment →
      Result (Sum (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)
        (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine))) : Prop :=
  ∀ iter en check env e head args head_env args_len t i env1 args1 nodes1 meta1 env2,
    StepOneEngineWF W en →
    StepOneEnvDecls W en.env →
    env.val < en.s.envs.val.length →
    EnvRigidsBelow en.s en.d.val env →
    StepOneEnvEntries en.s env →
    check = true →
    (match t with
     | .Value v => v.val < en.s.vals.val.length ∧ ValRigidsBelow en.s en.d.val v
     | .Term tenv te => tenv.val < en.s.envs.val.length ∧ EnvRigidsBelow en.s en.d.val tenv ∧
         StepOneEvalExpr W te) →
    StepOneInferExpr W e →
    -- Current prefix expression `curPrefix` has been inferred to `t`, and applying
    -- `remainingRevArgs iter` to `curPrefix` yields `e`:
    ∀ (curPrefix : U32),
      appSpineNode W.nodes curPrefix (remainingRevArgs iter).reverse e →
      (∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
        WorldCompat W W' → StoreExtends en.s s' → StoreCore W' s' →
        ∀ {n k : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
          (σ : Subst W'.ζ W'.ps.length k n),
          CtxWFR W'.E W'.K Γ →
          EnvRepOn W' s' Γ ρ env W'.ps W'.hnodup k Level.param σ (LooseIn W'.nodes curPrefix) →
          EnvTypedOn W' Γ σ (LooseIn W'.nodes curPrefix) →
          ∃ (f' : Expr W'.ζ W'.ps.length k) (T' : Expr W'.ζ W'.ps.length n),
            ExprDenotes W'.E W'.K W'.B W'.nodes W'.srcLevels W'.ps W'.hnodup
              (varTele k) (fun _ => none) curPrefix f' ∧
            TyRep W' s' Γ ρ t T' ∧
            (W'.E[Γ] ⊢[W'.K] f'.subst σ : T') ∧
            (∀ f₂ : Expr W'.ζ W'.ps.length k,
              ExprDenotes W'.E W'.K W'.B W'.nodes W'.srcLevels W'.ps W'.hnodup
                (varTele k) (fun _ => none) curPrefix f₂ →
              (W'.E[Γ] ⊢[W'.K] f'.subst σ ≡ f₂.subst σ : T'))) →
      ∀ res, fn iter en check env e head args head_env args_len t i env1 args1 nodes1 meta1 env2 =
        Result.ok res →
        let out := match res with | .inl p => p | .inr p => p
        PreservesEngine W en out.2 ∧
        ∀ vt, out.1 = .Ok vt → InferOnlyPost W out.2.s env e vt ∧ InferFullPost W out.2.s env e vt

/-! ### 5. Simultaneous Step-One Mutual Contract & One-Line Admissibility Proof -/

/-- The 26-component simultaneous contract over `MutualTuple` for step one's actual call graph. -/
structure StepOneContract (W : EvalWorld) (f : MutualTuple) : Prop where
  whnf_walk            : WhnfWalkSpec W (proj_whnf_walk f)
  whnf_walk_loop0      : WhnfWalkLoop0Spec W (proj_whnf_walk_loop0 f)
  step                 : StepSpec W (proj_step f)
  step_c               : StepCSpec W (proj_step_c f)
  eval                 : EvalSpec W (proj_eval f)
  eval_leaf            : EvalLeafSpec W (proj_eval_leaf f)
  eval_memo            : EvalMemoSpec W (proj_eval_memo f)
  eval_memo_c2         : EvalMemoC2Spec W (proj_eval_memo_c2 f)
  eval_compound        : EvalCompoundSpec W (proj_eval_compound f)
  pi_apply             : PiApplySpec W (proj_pi_apply f)
  infer                : InferSpec W (proj_infer f)
  infer_compound       : InferCompoundSpec W (proj_infer_compound f)
  source_sort_level    : SourceSortLevelSpec W (proj_source_sort_level f)
  sort_level           : SortLevelSpec W (proj_sort_level f)
  whnf                 : WhnfSpec W (proj_whnf f)
  infer_compound_loop1 : InferCompoundLoop1Spec W (proj_infer_compound_loop1 f)
  check_argument       : CheckArgumentSpec W (proj_check_argument f)
  conv_types           : ConvTypesSpec W (proj_conv_types f)
  value_type           : ValueTypeSpec W (proj_value_type f)
  lam_domain           : LamDomainSpec W (proj_lam_domain f)
  pi_domain            : PiDomainSpec W (proj_pi_domain f)
  ty_pi                : TyPiSpec W (proj_ty_pi f)
  ty_value             : TyValueSpec W (proj_ty_value f)
  head_type            : HeadTypeSpec W (proj_head_type f)
  const_type           : ConstTypeSpec W (proj_const_type f)
  infer_c2             : InferC2Spec W (proj_infer_c2 f)

theorem admissible_StepOneContract (W : EvalWorld) :
    @Lean.Order.admissible MutualTuple instCCPO_mutual (StepOneContract W) := by
  admissible_struct

/-! ### 6. Outside-Mutual Entry-Point Specifications (`check_telescope`, `check_value`, `check_declaration`) -/

/-- Postcondition of `check_telescope` / `check_decl_type` (`ideas/kernel-refinement.md` Lemma 6):
constructs a `TypedRead` of `ty` as a valid type of sort `u` denoted by the returned level `l`. -/
def CheckTelescopePost (W : EvalWorld) (s : Kernel.nbe.Store) (ty l : U32) : Prop :=
  l.val < arenaLen s.u.levels ∧
  ∃ (ty' : Expr W.ζ W.ps.length 0) (u : Level W.ps.length),
    UnivDenotes (arenaCell s.u.levels) W.ps W.hnodup l u ∧
    TypedRead W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup .nil (fun _ => none) ty ty' (.sort u)

/-- Postcondition of `check_value` / `check_decl_value` returning `Ok true` (Lemma 6):
given a closed `TypedRead` of `ty` as a type `ty'`, constructs a closed `TypedRead` of `value`
at type `ty'`. -/
def CheckValuePost (W : EvalWorld) (value ty : U32) : Prop :=
  ∀ (ty' : Expr W.ζ W.ps.length 0) (u : Level W.ps.length),
    TypedRead W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup .nil (fun _ => none) ty ty' (.sort u) →
    ∃ v' : Expr W.ζ W.ps.length 0,
      TypedRead W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup .nil (fun _ => none) value v' ty'

/-- Top-level postcondition of `Kernel.check.check_declaration` returning `Ok ()` for a
declaration `d` with optional `value` and `theorem` flag:
1. Constructs a closed `TypedRead` of `d.ty` at some `.sort u` (with `u = .zero` when `theorem = true`).
2. When `value = some val`, constructs a closed `TypedRead` of `val` at `ty'`.
3. Preserves `StoreInv W store'` (and `StepOneStore W store'` on the step-one path). -/
def CheckDeclPost (W : EvalWorld) (d : Kernel.env.Decl) (value : Option U32) (thm : Bool)
    (store' : Kernel.nbe.Store) : Prop :=
  StoreInv W store' ∧
  ∃ (ty' : Expr W.ζ W.ps.length 0) (u : Level W.ps.length),
    TypedRead W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup .nil (fun _ => none) d.ty ty' (.sort u) ∧
    (thm = true → u = .zero) ∧
    (∀ val, value = some val →
      ∃ v' : Expr W.ζ W.ps.length 0,
        TypedRead W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup .nil (fun _ => none) val v' ty')

end Probe
