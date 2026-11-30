import Kernel
import LeapRefinement.Decode
import LeapRefinement.EndStatement.Syntax
import LeapRefinement.Levels.Store
import LeapRefinement.Levels.Universe
import LeapRefinement.Terms.Arena
import Metalean.Typing.Defs
import Metalean.Typing.Inversion
import Metalean.Typing.Substitution
import Metalean.Typing.InstLevel

/-!
# Restated Evaluator Representation, Decoded Environments, and Shared Postconditions

Blueprint-faithful representation layer for the extracted Rust evaluator (`Kernel.nbe.*`):

- Reuses the reviewed `Leap.EndStatement.{arenaCell, UnivDenotes, RawUnivDenotes, BindingTable,
  LocalTele, denoteCoord, ExprDenotes, TypedRead}` and `Leap.Refinement.Levels.LevelArenaWF`
  directly (no duplicated decoding relations, no `CutExprDenotes`, no `EvalWorld.sortLevelsValid`).
- Decodes all four `EnvNode` shapes (root, cons, dense frame, sparse frame) and universe
  substitutions (`SubstDenotes`) into an abstract environment relation `EnvDenotes` so `RepR`
  never hard-wires cons chains or `subst = NONE`.
- Reads rigid variables `Head::Var(lvl, ty)` through an arbitrary partial assignment
  `ρ : Nat → Option (Var n)` into an arbitrary well-formed context `Γ` (no `en.d = n`, no
  closed-term strengthening), paired with `ValRigidsBelow`/`EnvRigidsBelow` for frame lemmas.
- States `EnvIndexInv` on `s.extended` (nonzero `id`, excluding `ROOT` and self-parented
  `subst_root` nodes, `len = parent.len + 1`, `subst = parent.subst`, exact payload including
  dense collapse), `LossyWF` (`epoch ≠ 0`), and `LevelArenaWF` (`levels[0] = .Zero` in both
  level stores).
- Defines ONE authoritative postcondition per operation (`StrongConvPost`, `EvalPost`, `WhnfPost`,
  `DomainPost`, `InstPost`, `InferValPost`, `InferOnlyPost`, `InferFullPost`, `ConstTypePost`,
  `SortLevelPost`, `TyPiPost`, `CheckArgPost`, `CheckTelescopePost`, `CheckValuePost`,
  `CheckDeclPost`), shared verbatim between the function contracts and the cache invariants in
  `Contracts.lean`.
- `StrongConvPost` has NO eligibility premise and quantifies over compatible extensions
  (`WorldCompat W W'`, `StoreExtends s s'`, `StoreCore W' s'`), avoiding both circularity with
  `StoreInv` and bare-extension counterexamples.
-/

open Aeneas Aeneas.Std Metalean Metalean.Checker.Value CategoryTheory
  Leap.EndStatement Leap.Refinement.Levels Leap.Refinement.Terms

namespace Probe

/-! ### 1. Physical Sentinels and Table / Map / Index Invariants -/

def NONE_U32 : U32 := 4294967295#u32
def STUCK_U32 : U32 := 4294967294#u32
def UNUSED_V : U32 := 0#u32
def ROOT_ENV : U32 := 0#u32
def ANY_SCOPE : U32 := 4294967295#u32
def ALL_VARIABLES : U64 := 18446744073709551615#u64
def EMPTY_KEY : Array U32 2#usize := Array.make 2#usize (NONE_U32 :: NONE_U32 :: [])

def packPair (a b : U32) : Array U32 2#usize := Array.make 2#usize (a :: b :: [])

def slotKey0 {T : Type} (s : Kernel.table.Slot T) : U32 := s.key.val[0]!
def slotKey1 {T : Type} (s : Kernel.table.Slot T) : U32 := s.key.val[1]!

/-- Every occupied slot in an open-addressed `table.Table` satisfies `P k₀ k₁ val`. -/
def TableInv {T : Type} (tbl : Kernel.table.Table T) (P : U32 → U32 → T → Prop) : Prop :=
  ∀ i (hi : i < tbl.slots.val.length),
    let sl := tbl.slots.val[i]'hi
    sl.key ≠ EMPTY_KEY → P (slotKey0 sl) (slotKey1 sl) sl.value

/-- Well-formedness of a `table.Lossy` table: active epoch is nonzero (`table.rs:217,272–277`). -/
def LossyWF {T : Type} {BITS : U32} (l : Kernel.table.Lossy T BITS) : Prop :=
  l.epoch.val ≠ 0

/-- Every live slot (`slot.epoch = l.epoch`) in a `table.Lossy` satisfies `P k₀ k₁ val`
where `slot.key = (k₀.val <<< 32) ||| k₁.val`. -/
def LossyInv {T : Type} {BITS : U32} (l : Kernel.table.Lossy T BITS)
    (P : U32 → U32 → T → Prop) : Prop :=
  ∀ i (hi : i < l.slots.val.length),
    let sl := l.slots.val[i]'hi
    sl.epoch = l.epoch →
    ∀ k₀ k₁ : U32, sl.key.val = k₀.val * 2 ^ 32 + k₁.val → P k₀ k₁ sl.value

/-- Every entry `(k, v)` in a `HashMap` satisfies `P k v`. -/
def HashMapInv {K V H A : Type}
    (m : std.collections.hash.map.HashMap K V H A)
    (P : K → V → Prop) : Prop :=
  ∀ k v, (k, v) ∈ m.contents.entries → P k v

/-! ### 2. Evaluator World, Compatibility, and Environment Declaration Link -/

/-- Logical world for a checking run (`ideas/kernel-refinement.md` §2).
No `sortLevelsValid` premise: universe scoping is established per expression by `level_allowed`
in full inference and `check_constant`. -/
structure EvalWorld where
  ζ : Sigs
  E : Env ζ
  hE : EnvWF E
  K : HeadRuleSet ζ
  pre : punitEnv.as ⟶ E.as
  B : BindingTable E pre
  nodes : Nat → Option Kernel.expr_ast.Node
  «meta» : Nat → Option Kernel.scope_backend.Meta
  srcLevels : Nat → Option Kernel.level_ast.Univ
  ps : List U32
  hnodup : ps.Nodup
  unsafe_ : Bool
  partial_ : Bool

/-- Compatibility between an insertion world `W₁` and a future observation world `W₂`
(extended arenas, compatible authorization and declaration view). -/
structure WorldCompat (W₁ W₂ : EvalWorld) : Prop where
  sameSig : W₂.ζ = W₁.ζ
  sameEnv : HEq W₂.E W₁.E
  sameRules : HEq W₂.K W₁.K
  samePre : HEq W₂.pre W₁.pre
  sameBinding : HEq W₂.B W₁.B
  sameParams : W₂.ps = W₁.ps
  nodesExt : ∀ i nd, W₁.nodes i = some nd → W₂.nodes i = some nd
  metaExt : ∀ i md, W₁.meta i = some md → W₂.meta i = some md
  srcLevelsExt : ∀ i lv, W₁.srcLevels i = some lv → W₂.srcLevels i = some lv
  unsafeCompat : W₁.unsafe_ = W₂.unsafe_
  partialCompat : W₁.partial_ = W₂.partial_

theorem WorldCompat.refl (W : EvalWorld) : WorldCompat W W where
  sameSig := rfl
  sameEnv := HEq.rfl
  sameRules := HEq.rfl
  samePre := HEq.rfl
  sameBinding := HEq.rfl
  sameParams := rfl
  nodesExt := fun _ _ h => h
  metaExt := fun _ _ h => h
  srcLevelsExt := fun _ _ h => h
  unsafeCompat := rfl
  partialCompat := rfl

theorem WorldCompat.trans {W₁ W₂ W₃ : EvalWorld}
    (h₁₂ : WorldCompat W₁ W₂) (h₂₃ : WorldCompat W₂ W₃) : WorldCompat W₁ W₃ where
  sameSig := h₂₃.sameSig.trans h₁₂.sameSig
  sameEnv := h₂₃.sameEnv.trans h₁₂.sameEnv
  sameRules := h₂₃.sameRules.trans h₁₂.sameRules
  samePre := h₂₃.samePre.trans h₁₂.samePre
  sameBinding := h₂₃.sameBinding.trans h₁₂.sameBinding
  sameParams := h₂₃.sameParams.trans h₁₂.sameParams
  nodesExt := fun i nd h => h₂₃.nodesExt i nd (h₁₂.nodesExt i nd h)
  metaExt := fun i md h => h₂₃.metaExt i md (h₁₂.metaExt i md h)
  srcLevelsExt := fun i lv h => h₂₃.srcLevelsExt i lv (h₁₂.srcLevelsExt i lv h)
  unsafeCompat := h₁₂.unsafeCompat.trans h₂₃.unsafeCompat
  partialCompat := h₁₂.partialCompat.trans h₂₃.partialCompat

/-- Every authorized declaration visible through `Kernel.env.Environment.get env n` resolves in
`W.B`, has a closed well-formed source type `d.ty` under `d.params`, and its `denoteCoord`
reading at any matching level list `ls` has that instantiated type in `W.E` under `W.K`. -/
def EnvDeclSound (W : EvalWorld) (env : Kernel.env.Environment) : Prop :=
  ∀ (n : U32) (d : Kernel.env.Decl),
    Kernel.env.Environment.get env n = Result.ok (core.result.Result.Ok d) →
    (W.unsafe_ = false → d.unsafe_ = false) →
    (W.partial_ = false → d.partial = false) →
    ∃ (occ : Occurrence) (rc : RoleCoord (ζ := W.ζ)) (hnd : d.params.val.Nodup)
      (ty₀ : Expr W.ζ d.params.val.length 0) (u : Level d.params.val.length),
      W.B.resolve n = some occ ∧
      W.B.coord occ = some rc ∧
      ExprDenotes W.E W.K W.B W.nodes W.srcLevels d.params.val hnd .nil (fun _ => none) d.ty ty₀ ∧
      (W.E[.nil] ⊢[W.K] ty₀ : .sort u) ∧
      (∀ (ls : List (Level W.ps.length)) (hlen : ls.length = d.params.val.length),
        let lsFun : Param d.params.val.length → Level W.ps.length := fun i => ls[i.val]'(by omega)
        ∃ t : Expr W.ζ W.ps.length 0,
          denoteCoord W.E W.B rc ls = some t ∧
          (W.E[.nil] ⊢[W.K] t : ty₀{lsFun}))

/-! ### 3. Free Variables, `HasFree`, Metadata Soundness, and Support Re-indexing (Lemma 2(3)) -/

/-- `LooseIn nodes e i` holds when de Bruijn index `i` occurs free in node `e`. -/
inductive LooseIn (nodes : Nat → Option Kernel.expr_ast.Node) : U32 → Nat → Prop where
  | bound {e idx} :
      nodes e.val = some (.Bound idx) → LooseIn nodes e idx.val
  | appL {e f a i} :
      nodes e.val = some (.App f a) → LooseIn nodes f i → LooseIn nodes e i
  | appR {e f a i} :
      nodes e.val = some (.App f a) → LooseIn nodes a i → LooseIn nodes e i
  | lamDom {e d b i} :
      nodes e.val = some (.Lam d b) → LooseIn nodes d i → LooseIn nodes e i
  | lamBody {e d b i} :
      nodes e.val = some (.Lam d b) → LooseIn nodes b (i + 1) → LooseIn nodes e i
  | piDom {e d b i} :
      nodes e.val = some (.Pi d b) → LooseIn nodes d i → LooseIn nodes e i
  | piBody {e d b i} :
      nodes e.val = some (.Pi d b) → LooseIn nodes b (i + 1) → LooseIn nodes e i
  | letTy {e t v b i} :
      nodes e.val = some (.Let t v b) → LooseIn nodes t i → LooseIn nodes e i
  | letVal {e t v b i} :
      nodes e.val = some (.Let t v b) → LooseIn nodes v i → LooseIn nodes e i
  | letBody {e t v b i} :
      nodes e.val = some (.Let t v b) → LooseIn nodes b (i + 1) → LooseIn nodes e i
  | proj {e owner idx s i} :
      nodes e.val = some (.Proj owner idx s) → LooseIn nodes s i → LooseIn nodes e i

/-- Whether any `Node::Free` occurs inside `e`. -/
inductive HasFree (nodes : Nat → Option Kernel.expr_ast.Node) : U32 → Prop where
  | free {e fv} : nodes e.val = some (.Free fv) → HasFree nodes e
  | appL {e f a} : nodes e.val = some (.App f a) → HasFree nodes f → HasFree nodes e
  | appR {e f a} : nodes e.val = some (.App f a) → HasFree nodes a → HasFree nodes e
  | lamDom {e d b} : nodes e.val = some (.Lam d b) → HasFree nodes d → HasFree nodes e
  | lamBody {e d b} : nodes e.val = some (.Lam d b) → HasFree nodes b → HasFree nodes e
  | piDom {e d b} : nodes e.val = some (.Pi d b) → HasFree nodes d → HasFree nodes e
  | piBody {e d b} : nodes e.val = some (.Pi d b) → HasFree nodes b → HasFree nodes e
  | letTy {e t v b} : nodes e.val = some (.Let t v b) → HasFree nodes t → HasFree nodes e
  | letVal {e t v b} : nodes e.val = some (.Let t v b) → HasFree nodes v → HasFree nodes e
  | letBody {e t v b} : nodes e.val = some (.Let t v b) → HasFree nodes b → HasFree nodes e
  | proj {e owner idx s} : nodes e.val = some (.Proj owner idx s) → HasFree nodes s → HasFree nodes e

/-- Soundness of stored node metadata (`scope_backend.Meta`) with respect to `W.nodes`. -/
structure MetaWF (W : EvalWorld) : Prop where
  closedSound : ∀ e m, W.meta e.val = some m →
    m.key_support = .Closed → ∀ i, ¬ LooseIn W.nodes e i
  shortBoundZero : ∀ e m, W.meta e.val = some m →
    m.short_bound = 0#u16 → ∀ i, ¬ LooseIn W.nodes e i
  maskSound : ∀ e m, W.meta e.val = some m →
    m.short_bound.val ≤ 64 →
    ∀ i, LooseIn W.nodes e i → i < 64 ∧ (m.support_or_bound.val >>> i) % 2 = 1
  freeSound : ∀ e m, W.meta e.val = some m →
    m.free = 0#u32 → ¬ HasFree W.nodes e
  monoSound : ∀ e m, W.meta e.val = some m →
    m.polymorphic = false →
    ∀ ps' (hnd' : ps'.Nodup) {n' m' : Nat} (Ξ : LocalTele W.ζ W.ps.length n' m')
      (Ξ' : LocalTele W.ζ ps'.length n' m') (φ : U32 → Option (Var n'))
      (r : Expr W.ζ W.ps.length n'),
      ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup Ξ φ e r →
      ∃ r' : Expr W.ζ ps'.length n',
        ExprDenotes W.E W.K W.B W.nodes W.srcLevels ps' hnd' Ξ' φ e r'

/-- Variable-only source telescope of length `k` (all entries are `snocVar`, so `letSubst = id`).
For expressions without `Node::Proj`, `ExprDenotes` depends only on the binder count `k`, not on
the type annotations carried in `Ξ`. -/
def varTele {ζ : Sigs} {ℓ : Nat} : (k : Nat) → LocalTele ζ ℓ k k
  | 0 => .nil
  | k + 1 => (varTele k).snocVar (.sort .zero)

/-- Lemma 2(3) — Support re-indexing statement (`ideas/kernel-refinement.md` §3, Lemma 2):
whenever all free de Bruijn positions of `e` lie below both `k` and `k'`, any `ExprDenotes`
reading at arity `k` re-indexes to one at arity `k'` preserving every loose index in `FV(e)`,
and any two substitutions `σ` (arity `k`) and `σ'` (arity `k'`) into a common `Γ` agreeing on
`FV(e)` produce equal instances `r.subst σ = r'.subst σ'` (or typed-equal instances when `Proj`
is present under coherent typed readings). -/
def SupportReindexProp (W : EvalWorld) (ps₀ : List U32) (hnd₀ : ps₀.Nodup)
    (e : U32) (k k' : Nat) : Prop :=
  (∀ i, LooseIn W.nodes e i → i < k ∧ i < k') →
  ∀ {n : Nat} (σ : Subst W.ζ ps₀.length k n) (σ' : Subst W.ζ ps₀.length k' n),
    (∀ i (hk : i < k) (hk' : i < k'), LooseIn W.nodes e i →
      σ ⟨k - 1 - i, by omega⟩ = σ' ⟨k' - 1 - i, by omega⟩) →
    ∀ (r : Expr W.ζ ps₀.length k),
      ExprDenotes W.E W.K W.B W.nodes W.srcLevels ps₀ hnd₀ (varTele k) (fun _ => none) e r →
      ∃ r' : Expr W.ζ ps₀.length k',
        ExprDenotes W.E W.K W.B W.nodes W.srcLevels ps₀ hnd₀ (varTele k') (fun _ => none) e r' ∧
        r.subst σ = r'.subst σ'

/-! ### 4. Abstract Decoded Environments (All Four `EnvNode` Shapes + Universe Substitution) -/

/-- Accessor for the immutable `Val` payload of slot `v` in `s.vals`. -/
def slotVal (s : Kernel.nbe.Store) (v : U32) : Option Kernel.nbe.Val :=
  (s.vals.val[v.val]?).map (·.val)

/-- Decoded argument handle list of spine `sp` in `s.spines` / `s.spine_args`. -/
def spineArgs (s : Kernel.nbe.Store) (sp : U32) : Option (List U32) :=
  match s.spines.val[sp.val]? with
  | none => none
  | some spNode =>
    let st := spNode.start.val
    let ln := spNode.len.val
    if st + ln ≤ s.spine_args.val.length then
      some ((s.spine_args.val.drop st).take ln)
    else
      none

/-- Apply a list of arguments left-to-right to a head expression. -/
def applySpineExpr {ζ : Sigs} {ℓ n : Nat} (h : Expr ζ ℓ n) (args : List (Expr ζ ℓ n)) :
    Expr ζ ℓ n :=
  args.foldl Expr.app h

/-- Bit test and low-bit popcount for 64-bit sparse-frame presence masks. -/
def bitSet64 (mask : U64) (i : Nat) : Bool :=
  decide (i < 64) && ((mask.val >>> i) % 2 == 1)

def popcountBelow (mask : U64) : Nat → Nat
  | 0 => 0
  | i + 1 => popcountBelow mask i + (if bitSet64 mask i then 1 else 0)

/-- Decoding of a store universe list handle `lsIdx` into a list of `Metalean.Level`s. -/
def ListDenotes (W : EvalWorld) (s : Kernel.nbe.Store) (lsIdx : Kernel.nbe.List)
    (ls : List (Level W.ps.length)) : Prop :=
  ∃ (h : lsIdx.val < s.lists.val.length),
    List.Forall₂ (UnivDenotes (arenaCell s.u.levels) W.ps W.hnodup)
      (s.lists.val[lsIdx.val]'h).val ls

/-- Decoding of an environment's `subst` field into a source parameter list `ps₀` and level
instantiation `ls : Param ps₀.length → Level W.ps.length`:
- `substId = NONE_U32`: ambient `W.ps` with the identity level substitution `Level.param`.
- `substId ≠ NONE_U32`: entry in `s.substs` mapping formal `params` to denoted `levels`. -/
def SubstDenotes (W : EvalWorld) (s : Kernel.nbe.Store) (substId : U32)
    (ps₀ : List U32) (_hnodup₀ : ps₀.Nodup) (ls : Param ps₀.length → Level W.ps.length) : Prop :=
  (substId = NONE_U32 ∧
    ∃ (hp : ps₀ = W.ps),
      ∀ i : Param ps₀.length, ls i = Level.param (i.cast (congrArg List.length hp))) ∨
  (substId ≠ NONE_U32 ∧
    ∃ (h : substId.val < s.substs.val.length) (lvList : List (Level W.ps.length)),
      let sub := s.substs.val[substId.val]'h
      ps₀ = sub.params.val ∧
      ListDenotes W s sub.levels lvList ∧
      ∃ (hlen : lvList.length = ps₀.length),
        ∀ i : Param ps₀.length, ls i = lvList[i.val]'(by omega))

/-- Abstract decoding of an `EnvNode` across ALL FOUR Rust environment shapes (`nbe.rs:146-175`):
1. Root (`parent = id`, `len = 0`, `frame_start = NONE`, `presence = 0`).
2. Cons (`parent ≠ id`, `frame_start = NONE`, `presence = 0`).
3. Dense frame (`frame_start ≠ NONE`, `presence = 0`, `base` prefix + contiguous `frame_values`).
4. Sparse frame (`frame_start ≠ NONE`, `presence ≠ 0`, masked positions in `frame_values`). -/
inductive EnvDenotes (s : Kernel.nbe.Store) :
    U32 → Nat → U32 → (Nat → Option U32) → Prop where
  | root {id : U32} (hi : id.val < s.envs.val.length) :
      (s.envs.val[id.val]'hi).parent = id →
      (s.envs.val[id.val]'hi).len = 0#u32 →
      (s.envs.val[id.val]'hi).frame_start = NONE_U32 →
      (s.envs.val[id.val]'hi).presence = 0#u64 →
      EnvDenotes s id 0 (s.envs.val[id.val]'hi).subst (fun _ => none)
  | cons {id : U32} {k : Nat} {sub : U32} {getP : Nat → Option U32}
      (hi : id.val < s.envs.val.length) :
      (s.envs.val[id.val]'hi).parent ≠ id →
      (s.envs.val[id.val]'hi).frame_start = NONE_U32 →
      (s.envs.val[id.val]'hi).presence = 0#u64 →
      (s.envs.val[id.val]'hi).len.val = k + 1 →
      (s.envs.val[id.val]'hi).subst = sub →
      EnvDenotes s (s.envs.val[id.val]'hi).parent k sub getP →
      EnvDenotes s id (k + 1) sub
        (fun i => match i with | 0 => some (s.envs.val[id.val]'hi).value | j + 1 => getP j)
  | dense {id : U32} {kBase : Nat} {sub : U32} {getBase : Nat → Option U32}
      (hi : id.val < s.envs.val.length) :
      (s.envs.val[id.val]'hi).frame_start ≠ NONE_U32 →
      (s.envs.val[id.val]'hi).presence = 0#u64 →
      kBase ≤ (s.envs.val[id.val]'hi).len.val →
      (s.envs.val[id.val]'hi).subst = sub →
      (hbound : (s.envs.val[id.val]'hi).frame_start.val +
        ((s.envs.val[id.val]'hi).len.val - kBase) ≤ s.frame_values.val.length) →
      EnvDenotes s (s.envs.val[id.val]'hi).base kBase sub getBase →
      EnvDenotes s id (s.envs.val[id.val]'hi).len.val sub
        (fun i => if h : i < (s.envs.val[id.val]'hi).len.val - kBase then
            some (s.frame_values.val[(s.envs.val[id.val]'hi).frame_start.val + i]'(by omega))
          else
            getBase (i - ((s.envs.val[id.val]'hi).len.val - kBase)))
  | sparse {id : U32} (hi : id.val < s.envs.val.length) :
      (s.envs.val[id.val]'hi).frame_start ≠ NONE_U32 →
      (s.envs.val[id.val]'hi).presence ≠ 0#u64 →
      (s.envs.val[id.val]'hi).frame_start.val +
        popcountBelow (s.envs.val[id.val]'hi).presence 64 ≤ s.frame_values.val.length →
      EnvDenotes s id (s.envs.val[id.val]'hi).len.val (s.envs.val[id.val]'hi).subst
        (fun i => if bitSet64 (s.envs.val[id.val]'hi).presence i = true then
            s.frame_values.val[(s.envs.val[id.val]'hi).frame_start.val +
              popcountBelow (s.envs.val[id.val]'hi).presence i]?
          else
            none)

/-- One-slot extension of a decoded environment lookup map. -/
def extendGet (get : Nat → Option U32) (val : U32) : Nat → Option U32
  | 0 => some val
  | j + 1 => get j

/-- Reconciled `EnvIndex` invariant for `s.extended` (`ideas/kernel-refinement.md:72`, C2 / §2(b)):
every occupied slot holds a nonzero `extend`-allocated `EnvId` (excluding `ROOT` and
self-parented `subst_root` nodes) with `len = parent.len + 1`, `subst = parent.subst`,
and decoded environment equal to the one-slot extension of its parent (including dense collapse). -/
def EnvIndexInv (idx : Kernel.nbe.env_index.EnvIndex) (s : Kernel.nbe.Store) : Prop :=
  ∀ i (hi : i < idx.slots.val.length),
    let word := idx.slots.val[i]'hi
    word.val ≠ 0 →
    let envId : U32 := word &&& idx.id_mask
    ∃ (he : envId.val < s.envs.val.length),
      let nd := s.envs.val[envId.val]'he
      envId ≠ 0#u32 ∧
      nd.parent ≠ envId ∧
      ∃ (hp : nd.parent.val < s.envs.val.length),
        let pnd := s.envs.val[nd.parent.val]'hp
        nd.len.val = pnd.len.val + 1 ∧
        nd.subst = pnd.subst ∧
        ∀ k sub getP, EnvDenotes s nd.parent k sub getP →
          EnvDenotes s envId (k + 1) sub (extendGet getP nd.value)

/-! ### 5. Partial Rigid-Variable Assignment & Value Representation `RepR` -/

/-- Extend a partial rigid assignment `ρ : Nat → Option (Var n)` under a new binder at engine
depth `d`: maps `d` to the fresh last variable `Fin.last n`, and weakens every `lvl ≠ d`. -/
def extendRigid {n : Nat} (ρ : Nat → Option (Var n)) (d : Nat) : Nat → Option (Var (n + 1)) :=
  fun lvl => if lvl = d then some (Fin.last n) else (ρ lvl).map Fin.castSucc

/-- Restrict a partial rigid assignment to levels strictly below `d`. -/
def restrictRigid {n : Nat} (ρ : Nat → Option (Var n)) (d : Nat) : Nat → Option (Var n) :=
  fun lvl => if lvl < d then ρ lvl else none

/-- Domain of `ρ` lies strictly below `d`. -/
def RigidDomBelow {n : Nat} (ρ : Nat → Option (Var n)) (d : Nat) : Prop :=
  ∀ lvl, ρ lvl ≠ none → lvl < d

/- Structural bound: every rigid `Head::Var(lvl, ty)` reachable from value `v` (or environment
`env`) has `lvl.val < d`. Used for frame lemmas and binder-entry weakening without equating
`en.d` with `|Γ|`. -/
mutual
  inductive ValRigidsBelow (s : Kernel.nbe.Store) (d : Nat) : U32 → Prop where
    | unused {v} : slotVal s v = some .Unused → ValRigidsBelow s d v
    | sort {v l} : slotVal s v = some (.«Sort» l) → ValRigidsBelow s d v
    | nat {v i} : slotVal s v = some (.Nat i) → ValRigidsBelow s d v
    | str {v e} : slotVal s v = some (.Str e) → ValRigidsBelow s d v
    | lam {v dom env body} :
        slotVal s v = some (.Lam dom env body) →
        EnvRigidsBelow s d env →
        ValRigidsBelow s d v
    | pi {v dom env body} :
        slotVal s v = some (.Pi dom env body) →
        EnvRigidsBelow s d env →
        ValRigidsBelow s d v
    | lamType {v dv env body} :
        slotVal s v = some (.LamType dv env body) →
        ValRigidsBelow s d dv →
        EnvRigidsBelow s d env →
        ValRigidsBelow s d v
    | neuVar {v lvl ty sp argVs} :
        slotVal s v = some (.Neutral (.Var lvl ty) sp) →
        lvl.val < d →
        ValRigidsBelow s d ty →
        spineArgs s sp = some argVs →
        (∀ a ∈ argVs, ValRigidsBelow s d a) →
        ValRigidsBelow s d v
    | neuConst {v cname lsIdx cls sp argVs} :
        slotVal s v = some (.Neutral (.Const cname lsIdx cls) sp) →
        spineArgs s sp = some argVs →
        (∀ a ∈ argVs, ValRigidsBelow s d a) →
        ValRigidsBelow s d v
    | neuLocal {v id sp argVs} :
        slotVal s v = some (.Neutral (.Local id) sp) →
        spineArgs s sp = some argVs →
        (∀ a ∈ argVs, ValRigidsBelow s d a) →
        ValRigidsBelow s d v
    | neuProj {v owner idx maj sp argVs} :
        slotVal s v = some (.Neutral (.Proj owner idx maj) sp) →
        ValRigidsBelow s d maj →
        spineArgs s sp = some argVs →
        (∀ a ∈ argVs, ValRigidsBelow s d a) →
        ValRigidsBelow s d v

  inductive EnvRigidsBelow (s : Kernel.nbe.Store) (d : Nat) : U32 → Prop where
    | mk {env k sub get} :
        EnvDenotes s env k sub get →
        (∀ i u, get i = some u → ValRigidsBelow s d u) →
        EnvRigidsBelow s d env
end

/- Representation of stored values (`RepR`) and heads (`HeadRep`) in `W.E[Γ]` under a partial
rigid assignment `ρ : Nat → Option (Var n)`, using `EnvDenotes` (all four `EnvNode` shapes),
`SubstDenotes` (universe substitution), and the end statement's `ExprDenotes`. -/
mutual
  inductive HeadRep (W : EvalWorld) (s : Kernel.nbe.Store) {n : Nat}
      (Γ : Ctx W.ζ W.ps.length 0 n) (ρ : Nat → Option (Var n)) :
      Kernel.nbe.Head → Expr W.ζ W.ps.length n → Prop where
    | var {lvl ty x} :
        ρ lvl.val = some x →
        RepR W s Γ ρ ty (Γ.get x) →
        HeadRep W s Γ ρ (.Var lvl ty) (.var x)
    | const {cname lsIdx cls occ rc ls t} :
        W.B.resolve cname = some occ →
        W.B.coord occ = some rc →
        ListDenotes W s lsIdx ls →
        denoteCoord W.E W.B rc ls = some t →
        HeadRep W s Γ ρ (.Const cname lsIdx cls) t.wkClosed

  inductive RepR (W : EvalWorld) (s : Kernel.nbe.Store) {n : Nat}
      (Γ : Ctx W.ζ W.ps.length 0 n) (ρ : Nat → Option (Var n)) :
      U32 → Expr W.ζ W.ps.length n → Prop where
    | sort {v l u} :
        slotVal s v = some (.«Sort» l) →
        UnivDenotes (arenaCell s.u.levels) W.ps W.hnodup l u →
        RepR W s Γ ρ v (.sort u)
    | neutral {v h sp argVs h' argEs} :
        slotVal s v = some (.Neutral h sp) →
        HeadRep W s Γ ρ h h' →
        spineArgs s sp = some argVs →
        (hlen : argVs.length = argEs.length) →
        (∀ (i : Nat) (hi : i < argVs.length),
          RepR W s Γ ρ (argVs[i]'hi) (argEs[i]'(hlen ▸ hi))) →
        RepR W s Γ ρ v (applySpineExpr h' argEs)
    | lam {v dom env body ps₀ hnd₀ k sub get ls σ d b} (vals : Fin k → U32) :
        slotVal s v = some (.Lam dom env body) →
        EnvDenotes s env k sub get →
        SubstDenotes W s sub ps₀ hnd₀ ls →
        ExprDenotes W.E W.K W.B W.nodes W.srcLevels ps₀ hnd₀ (varTele k) (fun _ => none) dom d →
        ExprDenotes W.E W.K W.B W.nodes W.srcLevels ps₀ hnd₀ (varTele (k + 1)) (fun _ => none) body b →
        (∀ i (hi : i < k), (LooseIn W.nodes dom i ∨ LooseIn W.nodes body (i + 1)) →
          get i = some (vals ⟨i, hi⟩)) →
        (∀ i (hi : i < k), (LooseIn W.nodes dom i ∨ LooseIn W.nodes body (i + 1)) →
          RepR W s Γ ρ (vals ⟨i, hi⟩) (σ ⟨k - 1 - i, by omega⟩)) →
        RepR W s Γ ρ v (.lam ((d{ls}).subst σ) ((b{ls}).subst σ.lift))
    | pi {v dom env body ps₀ hnd₀ k sub get ls σ d b} (vals : Fin k → U32) :
        slotVal s v = some (.Pi dom env body) →
        EnvDenotes s env k sub get →
        SubstDenotes W s sub ps₀ hnd₀ ls →
        ExprDenotes W.E W.K W.B W.nodes W.srcLevels ps₀ hnd₀ (varTele k) (fun _ => none) dom d →
        ExprDenotes W.E W.K W.B W.nodes W.srcLevels ps₀ hnd₀ (varTele (k + 1)) (fun _ => none) body b →
        (∀ i (hi : i < k), (LooseIn W.nodes dom i ∨ LooseIn W.nodes body (i + 1)) →
          get i = some (vals ⟨i, hi⟩)) →
        (∀ i (hi : i < k), (LooseIn W.nodes dom i ∨ LooseIn W.nodes body (i + 1)) →
          RepR W s Γ ρ (vals ⟨i, hi⟩) (σ ⟨k - 1 - i, by omega⟩)) →
        RepR W s Γ ρ v (.forallE ((d{ls}).subst σ) ((b{ls}).subst σ.lift))
    | lamType {v dv env body ps₀ hnd₀ k sub get ls} {σ : Subst W.ζ W.ps.length k n} {D b B}
        (vals : Fin k → U32) :
        slotVal s v = some (.LamType dv env body) →
        RepR W s Γ ρ dv D →
        EnvDenotes s env k sub get →
        SubstDenotes W s sub ps₀ hnd₀ ls →
        ExprDenotes W.E W.K W.B W.nodes W.srcLevels ps₀ hnd₀ (varTele (k + 1)) (fun _ => none) body b →
        (∀ i (hi : i < k), LooseIn W.nodes body (i + 1) →
          get i = some (vals ⟨i, hi⟩)) →
        (∀ i (hi : i < k), LooseIn W.nodes body (i + 1) →
          RepR W s Γ ρ (vals ⟨i, hi⟩) (σ ⟨k - 1 - i, by omega⟩)) →
        (W.E[Γ.snoc D] ⊢[W.K] (b{ls}).subst σ.lift : B) →
        RepR W s Γ ρ v (.forallE D B)
end

/-- Support-relative environment completion: `env` decodes to `(k, sub, get)` with level
substitution `(ps₀, ls)`, and every de Bruijn position in `support` is present in `get` and
represented by the corresponding slot of `σ`. -/
def EnvRepOn (W : EvalWorld) (s : Kernel.nbe.Store) {n : Nat}
    (Γ : Ctx W.ζ W.ps.length 0 n) (ρ : Nat → Option (Var n))
    (env : U32) (ps₀ : List U32) (hnd₀ : ps₀.Nodup) (k : Nat)
    (ls : Param ps₀.length → Level W.ps.length) (σ : Subst W.ζ W.ps.length k n)
    (support : Nat → Prop) : Prop :=
  ∃ sub get,
    EnvDenotes s env k sub get ∧
    SubstDenotes W s sub ps₀ hnd₀ ls ∧
    ∀ i (hi : i < k), support i →
      ∃ u, get i = some u ∧ RepR W s Γ ρ u (σ ⟨k - 1 - i, by omega⟩)

/-- Every variable in `support` mapped by `σ` is well typed in `W.E[Γ]` under `W.K`. -/
def EnvTypedOn (W : EvalWorld) {n k : Nat} (Γ : Ctx W.ζ W.ps.length 0 n)
    (σ : Subst W.ζ W.ps.length k n) (support : Nat → Prop) : Prop :=
  ∀ i (hi : i < k), support i →
    ∃ T : Expr W.ζ W.ps.length n, W.E[Γ] ⊢[W.K] σ ⟨k - 1 - i, by omega⟩ : T

/-- Representation of a `Kernel.nbe.Ty` (`Ty.Value` or delayed `Ty.Term`). -/
def TyRep (W : EvalWorld) (s : Kernel.nbe.Store) {n : Nat}
    (Γ : Ctx W.ζ W.ps.length 0 n) (ρ : Nat → Option (Var n))
    (t : Kernel.nbe.Ty) (T : Expr W.ζ W.ps.length n) : Prop :=
  match t with
  | .Value v => RepR W s Γ ρ v T
  | .Term env e =>
    ∃ (ps₀ : List U32) (hnd₀ : ps₀.Nodup) (k : Nat)
      (ls : Param ps₀.length → Level W.ps.length) (σ : Subst W.ζ W.ps.length k n)
      (e' : Expr W.ζ ps₀.length k),
      EnvRepOn W s Γ ρ env ps₀ hnd₀ k ls σ (LooseIn W.nodes e) ∧
      ExprDenotes W.E W.K W.B W.nodes W.srcLevels ps₀ hnd₀ (varTele k) (fun _ => none) e e' ∧
      T = (e'{ls}).subst σ

/-- Representation of a `Kernel.nbe.Pi` (`Pi.Term`, `Pi.Closure`, or `Pi.Value`). -/
def PiRep (W : EvalWorld) (s : Kernel.nbe.Store) {n : Nat}
    (Γ : Ctx W.ζ W.ps.length 0 n) (ρ : Nat → Option (Var n))
    (pi : Kernel.nbe.Pi) (D : Expr W.ζ W.ps.length n) (B : Expr W.ζ W.ps.length (n + 1)) : Prop :=
  match pi with
  | .Term env d b =>
    ∃ (ps₀ : List U32) (hnd₀ : ps₀.Nodup) (k : Nat)
      (ls : Param ps₀.length → Level W.ps.length) (σ : Subst W.ζ W.ps.length k n)
      (d' : Expr W.ζ ps₀.length k) (b' : Expr W.ζ ps₀.length (k + 1)),
      EnvRepOn W s Γ ρ env ps₀ hnd₀ k ls σ (fun i => LooseIn W.nodes d i ∨ LooseIn W.nodes b (i + 1)) ∧
      ExprDenotes W.E W.K W.B W.nodes W.srcLevels ps₀ hnd₀ (varTele k) (fun _ => none) d d' ∧
      ExprDenotes W.E W.K W.B W.nodes W.srcLevels ps₀ hnd₀ (varTele (k + 1)) (fun _ => none) b b' ∧
      D = (d'{ls}).subst σ ∧ B = (b'{ls}).subst σ.lift
  | .Closure p env b =>
    RepR W s Γ ρ p (.forallE D B) ∧
    ∃ dom, slotVal s p = some (.Pi dom env b)
  | .Value p =>
    RepR W s Γ ρ p (.forallE D B)

/-! ### 6. Store Extension and Non-Circular Structural Store Invariant (`StoreCore`) -/

/-- Monotone extension of the immutable store structures (`u.levels`, `vals.val`, `envs`
structural fields, `frame_values`, `spines`, `spine_args`, `lists`, `substs`, `nats`, `locals`).
Mutable cache slots (`whnf_or_domain`, `red`, `pruned`, `pruned_before`, tables) may change. -/
structure StoreExtends (s s' : Kernel.nbe.Store) : Prop where
  uLevelsExt : ArenaExtends s.u.levels s'.u.levels
  valsLen : s.vals.val.length ≤ s'.vals.val.length
  valsSame : ∀ i (hi : i < s.vals.val.length),
    (s'.vals.val[i]'(by omega)).val = (s.vals.val[i]'hi).val
  envsLen : s.envs.val.length ≤ s'.envs.val.length
  envsSame : ∀ i (hi : i < s.envs.val.length),
    let n₀ := s.envs.val[i]'hi
    let n₁ := s'.envs.val[i]'(by omega)
    n₁.parent = n₀.parent ∧ n₁.value = n₀.value ∧ n₁.len = n₀.len ∧
    n₁.subst = n₀.subst ∧ n₁.frame_start = n₀.frame_start ∧
    n₁.base = n₀.base ∧ n₁.presence = n₀.presence
  frameValsLen : s.frame_values.val.length ≤ s'.frame_values.val.length
  frameValsSame : ∀ i (hi : i < s.frame_values.val.length),
    s'.frame_values.val[i]'(by omega) = s.frame_values.val[i]'hi
  spinesLen : s.spines.val.length ≤ s'.spines.val.length
  spinesSame : ∀ i (hi : i < s.spines.val.length),
    s'.spines.val[i]'(by omega) = s.spines.val[i]'hi
  spineArgsLen : s.spine_args.val.length ≤ s'.spine_args.val.length
  spineArgsSame : ∀ i (hi : i < s.spine_args.val.length),
    s'.spine_args.val[i]'(by omega) = s.spine_args.val[i]'hi
  listsLen : s.lists.val.length ≤ s'.lists.val.length
  listsSame : ∀ i (hi : i < s.lists.val.length),
    s'.lists.val[i]'(by omega) = s.lists.val[i]'hi
  substsLen : s.substs.val.length ≤ s'.substs.val.length
  substsSame : ∀ i (hi : i < s.substs.val.length),
    s'.substs.val[i]'(by omega) = s.substs.val[i]'hi

theorem StoreExtends.refl (s : Kernel.nbe.Store) : StoreExtends s s where
  uLevelsExt := fun _ _ h => h
  valsLen := Nat.le_refl _
  valsSame := fun _ _ => rfl
  envsLen := Nat.le_refl _
  envsSame := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  frameValsLen := Nat.le_refl _
  frameValsSame := fun _ _ => rfl
  spinesLen := Nat.le_refl _
  spinesSame := fun _ _ => rfl
  spineArgsLen := Nat.le_refl _
  spineArgsSame := fun _ _ => rfl
  listsLen := Nat.le_refl _
  listsSame := fun _ _ => rfl
  substsLen := Nat.le_refl _
  substsSame := fun _ _ => rfl

theorem StoreExtends.trans {s₁ s₂ s₃ : Kernel.nbe.Store}
    (h₁₂ : StoreExtends s₁ s₂) (h₂₃ : StoreExtends s₂ s₃) : StoreExtends s₁ s₃ where
  uLevelsExt := fun i lv h => h₂₃.uLevelsExt i lv (h₁₂.uLevelsExt i lv h)
  valsLen := Nat.le_trans h₁₂.valsLen h₂₃.valsLen
  valsSame := fun i hi => by
    rw [h₂₃.valsSame i (by have := h₁₂.valsLen; omega), h₁₂.valsSame i hi]
  envsLen := Nat.le_trans h₁₂.envsLen h₂₃.envsLen
  envsSame := fun i hi => by
    have h1 := h₁₂.envsSame i hi
    have h2 := h₂₃.envsSame i (by have := h₁₂.envsLen; omega)
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
      h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
      h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2⟩
  frameValsLen := Nat.le_trans h₁₂.frameValsLen h₂₃.frameValsLen
  frameValsSame := fun i hi => by
    rw [h₂₃.frameValsSame i (by have := h₁₂.frameValsLen; omega), h₁₂.frameValsSame i hi]
  spinesLen := Nat.le_trans h₁₂.spinesLen h₂₃.spinesLen
  spinesSame := fun i hi => by
    rw [h₂₃.spinesSame i (by have := h₁₂.spinesLen; omega), h₁₂.spinesSame i hi]
  spineArgsLen := Nat.le_trans h₁₂.spineArgsLen h₂₃.spineArgsLen
  spineArgsSame := fun i hi => by
    rw [h₂₃.spineArgsSame i (by have := h₁₂.spineArgsLen; omega), h₁₂.spineArgsSame i hi]
  listsLen := Nat.le_trans h₁₂.listsLen h₂₃.listsLen
  listsSame := fun i hi => by
    rw [h₂₃.listsSame i (by have := h₁₂.listsLen; omega), h₁₂.listsSame i hi]
  substsLen := Nat.le_trans h₁₂.substsLen h₂₃.substsLen
  substsSame := fun i hi => by
    rw [h₂₃.substsSame i (by have := h₁₂.substsLen; omega), h₁₂.substsSame i hi]

/-- Acyclicity / allocation-order well-foundedness of store values and environments. -/
def StoreAcyclicWF (s : Kernel.nbe.Store) : Prop :=
  (∀ i (hi : i < s.vals.val.length),
    match (s.vals.val[i]'hi).val with
    | .Neutral (.Var _ ty) sp => ty.val < i ∧ sp.val < s.spines.val.length
    | .Neutral (.Proj _ _ maj) sp => maj.val < i ∧ sp.val < s.spines.val.length
    | .Neutral (.Const _ lsIdx _) sp => lsIdx.val < s.lists.val.length ∧ sp.val < s.spines.val.length
    | .Neutral (.Local id) sp => id.val < s.locals.val.length ∧ sp.val < s.spines.val.length
    | .Lam _ env _ | .Pi _ env _ => env.val < s.envs.val.length
    | .LamType dv env _ => dv.val < i ∧ env.val < s.envs.val.length
    | .«Sort» l => l.val < arenaLen s.u.levels
    | .Nat idx => idx.val < s.nats.val.length
    | .Str _ | .Unused => True) ∧
  (∀ e : U32, e.val < s.envs.val.length → ∃ k sub get, EnvDenotes s e k sub get)

/-- Scope-stamp table invariant (`nbe.rs:1406–1424`): nonzero stamps `< ANY_SCOPE`, injective on
`(params, unsafe_, partial)`, and `last_scope` agrees with `scopes` when nonzero. -/
def ScopeMatches (s : Kernel.nbe.Store) (stamp : U32)
    (ps : List U32) (unsafe_ partial_ : Bool) : Prop :=
  ∃ pv : alloc.vec.Vec U32, pv.val = ps ∧ ((pv, unsafe_, partial_), stamp) ∈ s.scopes.contents.entries

def ScopesInv (s : Kernel.nbe.Store) : Prop :=
  (∀ k stamp, (k, stamp) ∈ s.scopes.contents.entries →
    stamp ≠ 0#u32 ∧ stamp ≠ ANY_SCOPE) ∧
  (∀ k₁ k₂ stamp, (k₁, stamp) ∈ s.scopes.contents.entries → (k₂, stamp) ∈ s.scopes.contents.entries →
    k₁.1.val = k₂.1.val ∧ k₁.2.1 = k₂.2.1 ∧ k₁.2.2 = k₂.2.2) ∧
  (s.last_scope.2.2.2 ≠ 0#u32 →
    ((s.last_scope.1, s.last_scope.2.1, s.last_scope.2.2.1), s.last_scope.2.2.2) ∈ s.scopes.contents.entries)

/-- Non-circular structural store invariant (`StoreCore`): bounds, sentinels, `LevelArenaWF`
(`levels[0] = .Zero` in both stores), `StoreAcyclicWF`, `EnvIndexInv`, `LossyWF` (`epoch ≠ 0`),
`ScopesInv`, and pure structural interning tables (`sorts`, `vars`, `imported`, `prop_val`,
`subst_ids`). Contains NO semantic typing/defeq cache invariants, so operation postconditions
can quantify over `StoreCore W' s'` strictly positively. -/
structure StoreCore (W : EvalWorld) (s : Kernel.nbe.Store) : Prop where
  uLevelsWF : LevelArenaWF s.u.levels
  srcZeroLevel : W.srcLevels 0 = some .Zero
  valsNonEmpty : ∃ h : 0 < s.vals.val.length, (s.vals.val[0]'h).val = .Unused
  envsNonEmpty : ∃ h : 0 < s.envs.val.length,
    let r := s.envs.val[0]'h
    r.parent = ROOT_ENV ∧ r.value = UNUSED_V ∧ r.len = 0#u32 ∧
    r.subst = NONE_U32 ∧ r.frame_start = NONE_U32 ∧ r.base = ROOT_ENV ∧ r.presence = 0#u64
  listsNonEmpty : ∃ h : 0 < s.lists.val.length, (s.lists.val[0]'h).val = []
  spinesNonEmpty : ∃ h : 0 < s.spines.val.length,
    (s.spines.val[0]'h).start = 0#u32 ∧ (s.spines.val[0]'h).len = 0#u32
  acyclic : StoreAcyclicWF s
  envIndexInv : EnvIndexInv s.extended s
  instsWF : LossyWF s.insts
  scopesInv : ScopesInv s
  sortsInv : TableInv s.sorts fun l _ v =>
    slotVal s v = some (.«Sort» l) ∧ l.val < arenaLen s.u.levels
  varsInv : TableInv s.vars fun lvl ty v =>
    slotVal s v = some (.Neutral (.Var lvl ty) 0#u32) ∧ ty.val < v.val
  importedInv : TableInv s.imported fun srcL _ dstL =>
    ∀ (ps' : List U32) (hnd' : ps'.Nodup) (r : RawLevel ps'.length),
      RawUnivDenotes W.srcLevels ps' hnd' srcL r ↔
      RawUnivDenotes (arenaCell s.u.levels) ps' hnd' dstL r
  propValInv : s.prop_val ≠ UNUSED_V → slotVal s s.prop_val = some (.«Sort» 0#u32)
  substIdsInv : TableInv s.subst_ids fun _ lsIdx subIdx =>
    subIdx.val < s.substs.val.length ∧
    ∃ (h : subIdx.val < s.substs.val.length),
      let sub := s.substs.val[subIdx.val]'h
      sub.levels = lsIdx ∧ sub.root.val < s.envs.val.length

/-! ### 7. Authoritative Operation Postconditions (Shared by Contracts & Caches) -/

/-- Lemma 1 (`StrongConvPost`): separately typed readings of two live values in ANY compatible
future world/store (`WorldCompat`, `StoreExtends`, `StoreCore`) and ANY context `(Γ, ρ)` are
definitionally equal at the left type, with NO eligibility premise and NO `A ≃ B` premise. -/
def StrongConvPost (W : EvalWorld) (s : Kernel.nbe.Store) (x y : U32) : Prop :=
  ∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
    WorldCompat W W' → StoreExtends s s' → StoreCore W' s' →
    ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
      (e₁ e₂ T₁ T₂ : Expr W'.ζ W'.ps.length n),
      CtxWFR W'.E W'.K Γ →
      RepR W' s' Γ ρ x e₁ → RepR W' s' Γ ρ y e₂ →
      (W'.E[Γ] ⊢[W'.K] e₁ : T₁) → (W'.E[Γ] ⊢[W'.K] e₂ : T₂) →
      (W'.E[Γ] ⊢[W'.K] e₁ ≡ e₂ : T₁)

/-- `EvalPost`: conditional typed equality of evaluated value `v` for `(env, e)` at every
compatible future `(W', s')` and every context `(Γ, ρ)` and supported completion, plus rigid
reachability preservation (`EnvRigidsBelow → ValRigidsBelow`). -/
def EvalPost (W : EvalWorld) (s : Kernel.nbe.Store) (env e v : U32) : Prop :=
  v.val < s.vals.val.length ∧
  (∀ d, EnvRigidsBelow s d env → ValRigidsBelow s d v) ∧
  ∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
    WorldCompat W W' → StoreExtends s s' → StoreCore W' s' →
    ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
      (ps₀ : List U32) (hnd₀ : ps₀.Nodup) (k : Nat)
      (ls : Param ps₀.length → Level W'.ps.length) (σ : Subst W'.ζ W'.ps.length k n)
      (e' : Expr W'.ζ ps₀.length k),
      CtxWFR W'.E W'.K Γ →
      ExprDenotes W'.E W'.K W'.B W'.nodes W'.srcLevels ps₀ hnd₀ (varTele k) (fun _ => none) e e' →
      EnvRepOn W' s' Γ ρ env ps₀ hnd₀ k ls σ (LooseIn W'.nodes e) →
      ∃ r : Expr W'.ζ W'.ps.length n,
        RepR W' s' Γ ρ v r ∧
        ∀ T, (W'.E[Γ] ⊢[W'.K] (e'{ls}).subst σ : T) →
          (W'.E[Γ] ⊢[W'.K] (e'{ls}).subst σ ≡ r : T)

/-- `WhnfPost`: conditional typed equality of weak-head-reduced value `w` for `v` at every
supplied typing, plus rigid reachability preservation. -/
def WhnfPost (W : EvalWorld) (s : Kernel.nbe.Store) (v w : U32) : Prop :=
  w.val < s.vals.val.length ∧
  (∀ d, ValRigidsBelow s d v → ValRigidsBelow s d w) ∧
  ∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
    WorldCompat W W' → StoreExtends s s' → StoreCore W' s' →
    ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
      (e : Expr W'.ζ W'.ps.length n),
      CtxWFR W'.E W'.K Γ →
      RepR W' s' Γ ρ v e →
      (∃ T, W'.E[Γ] ⊢[W'.K] e : T) →
      ∃ r : Expr W'.ζ W'.ps.length n,
        RepR W' s' Γ ρ w r ∧
        ∀ T, (W'.E[Γ] ⊢[W'.K] e : T) → (W'.E[Γ] ⊢[W'.K] e ≡ r : T)

/-- `DomainPost`: for a binder value `v` (`Lam`, `Pi`, `LamType`), `dv` represents a domain
typed-equal to the domain of any reading of `v`. -/
def DomainPost (W : EvalWorld) (s : Kernel.nbe.Store) (v dv : U32) : Prop :=
  dv.val < s.vals.val.length ∧
  (∀ d, ValRigidsBelow s d v → ValRigidsBelow s d dv) ∧
  ∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
    WorldCompat W W' → StoreExtends s s' → StoreCore W' s' →
    ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
      (D : Expr W'.ζ W'.ps.length n) (B : Expr W'.ζ W'.ps.length (n + 1)),
      CtxWFR W'.E W'.K Γ →
      (RepR W' s' Γ ρ v (.forallE D B) ∨ RepR W' s' Γ ρ v (.lam D B)) →
      ∃ D' : Expr W'.ζ W'.ps.length n,
        RepR W' s' Γ ρ dv D' ∧
        ∀ u, (W'.E[Γ] ⊢[W'.K] D : .sort u) → (W'.E[Γ] ⊢[W'.K] D ≡ D' : .sort u)

/-- `InstPost`: instantiating a Π/LamType value `p` with argument `a` yields `res` typed-equal to
the substituted codomain `B.subst (Subst.id.extend a')` (allowing `a = UNUSED_V` when the body
does not mention bound variable 0). -/
def InstPost (W : EvalWorld) (s : Kernel.nbe.Store) (p a res : U32) : Prop :=
  res.val < s.vals.val.length ∧
  (∀ d, ValRigidsBelow s d p → ValRigidsBelow s d a → ValRigidsBelow s d res) ∧
  ∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
    WorldCompat W W' → StoreExtends s s' → StoreCore W' s' →
    ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
      (D a' : Expr W'.ζ W'.ps.length n) (B : Expr W'.ζ W'.ps.length (n + 1))
      (u : Level W'.ps.length),
      CtxWFR W'.E W'.K Γ →
      RepR W' s' Γ ρ p (.forallE D B) →
      (W'.E[Γ] ⊢[W'.K] .forallE D B : .sort u) →
      (W'.E[Γ] ⊢[W'.K] a' : D) →
      (RepR W' s' Γ ρ a a' ∨ (a = UNUSED_V ∧ ∀ b₁ b₂ : Expr W'.ζ W'.ps.length n,
        B.subst (Subst.id.extend b₁) = B.subst (Subst.id.extend b₂))) →
      ∃ R : Expr W'.ζ W'.ps.length n,
        RepR W' s' Γ ρ res R ∧
        ∀ u', (W'.E[Γ] ⊢[W'.K] B.subst (Subst.id.extend a') : .sort u') →
          (W'.E[Γ] ⊢[W'.K] B.subst (Subst.id.extend a') ≡ R : .sort u')

/-- `InferValPost` (`value_type` / `head_type`): conditional value type inference. -/
def InferValPost (W : EvalWorld) (s : Kernel.nbe.Store) (v vt : U32) : Prop :=
  vt.val < s.vals.val.length ∧
  (∀ d, ValRigidsBelow s d v → ValRigidsBelow s d vt) ∧
  ∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
    WorldCompat W W' → StoreExtends s s' → StoreCore W' s' →
    ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
      (e T : Expr W'.ζ W'.ps.length n),
      CtxWFR W'.E W'.K Γ →
      RepR W' s' Γ ρ v e →
      (W'.E[Γ] ⊢[W'.K] e : T) →
      ∃ T' : Expr W'.ζ W'.ps.length n,
        RepR W' s' Γ ρ vt T' ∧ (W'.E[Γ] ⊢[W'.K] e : T')

/-- `InferOnlyPost`: conditional source inference (`check = false`, or stamp `0` in `s.infer`). -/
def InferOnlyPost (W : EvalWorld) (s : Kernel.nbe.Store) (env e vt : U32) : Prop :=
  vt.val < s.vals.val.length ∧
  (∀ d, EnvRigidsBelow s d env → ValRigidsBelow s d vt) ∧
  ∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
    WorldCompat W W' → StoreExtends s s' → StoreCore W' s' →
    ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
      (ps₀ : List U32) (hnd₀ : ps₀.Nodup) (k : Nat)
      (ls : Param ps₀.length → Level W'.ps.length) (σ : Subst W'.ζ W'.ps.length k n)
      (e' : Expr W'.ζ ps₀.length k) (T : Expr W'.ζ W'.ps.length n),
      CtxWFR W'.E W'.K Γ →
      ExprDenotes W'.E W'.K W'.B W'.nodes W'.srcLevels ps₀ hnd₀ (varTele k) (fun _ => none) e e' →
      EnvRepOn W' s' Γ ρ env ps₀ hnd₀ k ls σ (LooseIn W'.nodes e) →
      (W'.E[Γ] ⊢[W'.K] (e'{ls}).subst σ : T) →
      ∃ T' : Expr W'.ζ W'.ps.length n,
        RepR W' s' Γ ρ vt T' ∧ (W'.E[Γ] ⊢[W'.K] (e'{ls}).subst σ : T')

/-- `InferFullPost`: full source inference (`check = true`, or matching scope stamp / `ANY_SCOPE`
in `s.infer`). **Constructs** `e'` with `ExprDenotes`, a typing `e'.subst σ : T'`, representation
`RepR ... vt T'`, and alternate-reading agreement (feeding `TypedRead` directly at root!),
without assuming any reading or typing of `e`. -/
def InferFullPost (W : EvalWorld) (s : Kernel.nbe.Store) (env e vt : U32) : Prop :=
  vt.val < s.vals.val.length ∧
  (∀ d, EnvRigidsBelow s d env → ValRigidsBelow s d vt) ∧
  ∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
    WorldCompat W W' → StoreExtends s s' → StoreCore W' s' →
    ∀ {n k : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
      (σ : Subst W'.ζ W'.ps.length k n),
      CtxWFR W'.E W'.K Γ →
      EnvRepOn W' s' Γ ρ env W'.ps W'.hnodup k Level.param σ (LooseIn W'.nodes e) →
      EnvTypedOn W' Γ σ (LooseIn W'.nodes e) →
      ∃ (e' : Expr W'.ζ W'.ps.length k) (T' : Expr W'.ζ W'.ps.length n),
        ExprDenotes W'.E W'.K W'.B W'.nodes W'.srcLevels W'.ps W'.hnodup
          (varTele k) (fun _ => none) e e' ∧
        RepR W' s' Γ ρ vt T' ∧
        (W'.E[Γ] ⊢[W'.K] e'.subst σ : T') ∧
        (∀ e₂ : Expr W'.ζ W'.ps.length k,
          ExprDenotes W'.E W'.K W'.B W'.nodes W'.srcLevels W'.ps W'.hnodup
            (varTele k) (fun _ => none) e e₂ →
          (W'.E[Γ] ⊢[W'.K] e'.subst σ ≡ e₂.subst σ : T'))

/-- `ConstCheckPost` (`check_constant`): constant `cname` at store level list `lsIdx` is
authorized in `W`, has matching universe arity, and every level in `lsIdx` denotes under `W.ps`. -/
def ConstCheckPost (W : EvalWorld) (s : Kernel.nbe.Store) (cname : U32)
    (lsIdx : Kernel.nbe.List) : Prop :=
  ∃ (occ : Occurrence) (rc : RoleCoord (ζ := W.ζ)) (ls : List (Level W.ps.length))
    (t : Expr W.ζ W.ps.length 0),
    W.B.resolve cname = some occ ∧
    W.B.coord occ = some rc ∧
    ListDenotes W s lsIdx ls ∧
    denoteCoord W.E W.B rc ls = some t

/-- `ConstTypePost` (`const_type` / `s.const_types`): `vt` represents a type of `denoteCoord`
at `(cname, lsIdx)` in every compatible future world/store and context `(Γ, ρ)`, with no rigids. -/
def ConstTypePost (W : EvalWorld) (s : Kernel.nbe.Store) (cname : U32)
    (lsIdx : Kernel.nbe.List) (vt : U32) : Prop :=
  vt.val < s.vals.val.length ∧
  ValRigidsBelow s 0 vt ∧
  ∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
    WorldCompat W W' → StoreExtends s s' → StoreCore W' s' →
    ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
      (occ : Occurrence) (rc : RoleCoord (ζ := W'.ζ))
      (ls : List (Level W'.ps.length)) (t : Expr W'.ζ W'.ps.length 0),
      CtxWFR W'.E W'.K Γ →
      W'.B.resolve cname = some occ →
      W'.B.coord occ = some rc →
      ListDenotes W' s' lsIdx ls →
      denoteCoord W'.E W'.B rc ls = some t →
      ∃ T' : Expr W'.ζ W'.ps.length n,
        RepR W' s' Γ ρ vt T' ∧ (W'.E[Γ] ⊢[W'.K] t.wkClosed : T')

/-- `SortLevelPost` (`sort_level` / `source_sort_level`): `l` is a store level whose denotation `u`
is typed-equal as `.sort u` to any typed reading of `v`. -/
def SortLevelPost (W : EvalWorld) (s : Kernel.nbe.Store) (v l : U32) : Prop :=
  l.val < arenaLen s.u.levels ∧
  ∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
    WorldCompat W W' → StoreExtends s s' → StoreCore W' s' →
    ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
      (T S : Expr W'.ζ W'.ps.length n),
      CtxWFR W'.E W'.K Γ →
      RepR W' s' Γ ρ v T →
      (W'.E[Γ] ⊢[W'.K] T : S) →
      ∃ u : Level W'.ps.length,
        UnivDenotes (arenaCell s'.u.levels) W'.ps W'.hnodup l u ∧
        (W'.E[Γ] ⊢[W'.K] T ≡ .sort u : S)

end Probe
