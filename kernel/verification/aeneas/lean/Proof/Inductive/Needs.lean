import Proof.Nbe.Contracts
import Proof.Nbe.FullCheckTemplate
import Proof.Nbe.Phases
import Proof.Inductive.AmbientLocals
import Proof.Inductive.Syntax
import Proof.Terms.StoreInvariant
import Proof.Levels.EngineCache
import Proof.Nbe.QuoteSpec

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive.Needs

open Nbe

/-- The shared evaluator contract assumed by installer clients, for the actual generated fixed point. Each environment phase supplies its own world and invariant. -/
def EvaluatorCore (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  Nbe.CoreSpec W names Proof.Core.functions

/-- A checker input already belongs to its world and mentions only the frame's term-level locals. Presence prevents later allocation from changing a vacuous scope certificate for an absent handle. -/
structure TermScoping (W : World) (Δ : Ctx) (e : U32) : Prop where
  present : (W.node e).isSome
  bound : TermScoped W Δ.termLocals.length e

/-- Actual evaluator entry-point calls made by the term-level checker. -/
inductive EvaluatorCall : {α : Type} → nbe.Engine → (core.result.Result α error_ast.Error × nbe.Engine) → Prop
  | evalTerm {before term out} : nbe.Engine.eval_term before term = ok out → EvaluatorCall before out
  | inferTerm {before check term out} : nbe.Engine.infer_term before check term = ok out →
      EvaluatorCall before out
  | levelOfSort {before value out} : nbe.Engine.level_of_sort before value = ok out → EvaluatorCall before out
  | isSortZero {before value out} : nbe.Engine.is_sort_zero before value = ok out → EvaluatorCall before out
  | weakHead {before value out} : nbe.Engine.weak_head before value = ok out → EvaluatorCall before out
  | typesAgree {before left right out} : nbe.Engine.types_agree before left right = ok out →
      EvaluatorCall before out
  | readBack {before value out} : nbe.Engine.read_back before value = ok out → EvaluatorCall before out
  | exportLevel {before level result after} : nbe.Engine.export_level before level = ok (result, after) →
      EvaluatorCall before (.Ok result, after)

/-- Preservation of the complete term-store invariant for every assignment covering the engine's local telescope. -/
def StoreInvariantPreserved (before after : nbe.Engine) : Prop :=
  ∀ locals, CoversLocals before locals → Terms.StoreInvariant before.t before.env locals →
    Terms.StoreInvariant after.t after.env locals

/-- An engine retaining its terms and declaration environment retains every term-store invariant. -/
theorem StoreInvariantPreserved.of_storage {before after : nbe.Engine}
    (terms : after.t = before.t) (environment : after.env = before.env) :
    StoreInvariantPreserved before after := by
  intro locals _ invariant
  simpa only [terms, environment] using invariant

/-- Preservation composes across calls retaining the same term-level local telescope. -/
theorem StoreInvariantPreserved.trans {before middle after : nbe.Engine}
    (first : StoreInvariantPreserved before middle) (second : StoreInvariantPreserved middle after)
    (locals : middle.locals = before.locals) : StoreInvariantPreserved before after := by
  intro assignment covers invariant
  exact second assignment (by simpa only [CoversLocals, locals] using covers)
    (first assignment covers invariant)

/-- What a successful evaluator entry-point call establishes: a world extending `W` by appended term nodes and term-universe levels with the declaration environment fixed, the engine's term-level locals unchanged, its term arenas appended to, its term-store well-formedness kept, and the evaluator postcondition in that world. An entry point that fails renders its error, which ends the check, and establishes nothing. -/
def TermsEnginePost {α : Type} (W : World) (names : verified_arena.Arena env.NameKey)
    (G : Ghost) (Δ : Ctx) (before : nbe.Engine)
    (out : core.result.Result α error_ast.Error × nbe.Engine)
    (locals : U32 → Option ConLeche.Expr)
    (Q : Ctx → Ghost → Rd → α → Prop) : Prop :=
  ∀ v, out.1 = .Ok v → ∃ W', TermsWorldExtends W W' before.t out.2.t before.env ∧
    out.2.env = before.env ∧
    out.2.locals = before.locals ∧
    arenaData before.t.scope.nodes <+: arenaData out.2.t.scope.nodes ∧
    arenaData before.t.u.levels <+: arenaData out.2.t.u.levels ∧
    StoreInvariantPreserved before out.2 ∧
    Terms.TermsWF out.2.t out.2.env locals ∧
    ∃ G' Δ', GhostExtends G G' (Rd.ofEngine names before) ∧ FrameGrows Δ Δ' ∧
      Inv W' G' Δ' names out.2 ∧ StoreExtends (Rd.ofEngine names before) (Rd.ofEngine names out.2) ∧
      Q Δ' G' (Rd.ofEngine names out.2) v

/-- The evaluator's inference contract applies to the generated method called by `Checker.infer` and `Checker.infer_sort`. -/
theorem infer {W names} (h : EvaluatorCore W names) :
    InferContract W names nbe.Engine.infer := by
  simpa only [Nbe.Contract.infer, Proof.Core.infer.eq_functions] using Nbe.CoreSpec.infer h

/-- The evaluator's evaluation contract applies to the generated method called by `Checker.whnf`, `Checker.sort` and `Checker.defeq`. -/
theorem eval {W names} (h : EvaluatorCore W names) :
    EvalContract W names nbe.Engine.eval := by
  simpa only [Nbe.Contract.eval, Proof.Core.eval.eq_functions] using Nbe.CoreSpec.eval_contract h

/-- Weak-head normalization has the evaluator's code-level derivation contract. -/
theorem whnf {W names} (h : EvaluatorCore W names) :
    ValContract W names (fun Δ a b => WhnfD W Δ a b) nbe.Engine.whnf := by
  simpa only [Nbe.Contract.whnf, Proof.Core.whnf.eq_functions] using Nbe.CoreSpec.whnf h

/-- A positive conversion verdict has the evaluator's conversion derivation contract. -/
theorem conv_types {W names} (h : EvaluatorCore W names) :
    ConvContract W names nbe.Engine.conv_types := by
  simpa only [Nbe.Contract.conv_types, Proof.Core.conv_types.eq_functions] using Nbe.CoreSpec.conv_types h

/-- The evaluator supplies the reduced sort's universe to `Checker.infer_sort` and `Checker.sort`. -/
theorem sort_level {W names} (h : EvaluatorCore W names) :
    LevelContract W names (fun Δ a u => WhnfD W Δ a (.sort u)) nbe.Engine.sort_level := by
  simpa only [Nbe.Contract.sort_level_semantics, Proof.Core.sort_level.eq_functions] using Nbe.CoreSpec.sort_level h

/-- Proposition testing for large elimination has derivation evidence for either Boolean result. -/
theorem is_prop_type {W names} (h : EvaluatorCore W names) :
    PropContract W names nbe.Engine.is_prop_type := by
  simpa only [Nbe.Contract.is_prop_type, Proof.Core.is_prop_type.eq_functions] using Nbe.CoreSpec.is_prop_type h

/-- Comparing an evaluator-store level with canonical zero returns `true` exactly when that level is zero at every universe valuation. Both cached and computed answers satisfy the equivalence; a false answer certifies that some valuation is nonzero. -/
def ExactZeroTest (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ before level answer after G Δ u,
    Inv W G Δ names before →
    (Rd.ofEngine names before).LvlReads level u →
    nbe.Engine.level_eq before level 0#u32 = ok (answer, after) →
    (answer = true ↔ ∀ valuation, u valuation = 0)

/-- The level package's complete zero test and its cache invariant decide universal zero. -/
theorem exactZeroTest (W : World) (names : verified_arena.Arena env.NameKey) : ExactZeroTest W names := by
  intro before level answer after G Δ u inv read call
  obtain ⟨cu, hcu, rfl⟩ := read
  exact (Levels.engine_level_eq_zero_spec inv.store.universes inv.cache.levelEqs hcu call).2.2

/-- Read-back for installer clients: a successful `read_back` extends the world by appended terms only, keeps the environment, re-establishes the evaluator invariant and store extension, and returns a term reading as the constructor-directed read-back of the input code in that extended world. -/
def Readback (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ W G Δ before handle code out context (ambient : AmbientLocals context),
    Inv W G Δ names before → ReadsVal (Rd.ofEngine names before) handle code →
    code.Below Δ.depth → G.UsableVal Δ handle →
    LocalContextReads before.t before.env before.locals.val context →
    Terms.TermsWF before.t before.env ambient.assignment →
    nbe.Engine.read_back before handle = ok out → ∀ result, out.1 = .Ok result →
    ∃ W' G' Δ', TermsWorldExtends W W' before.t out.2.t before.env ∧ ReadbackStorage before out.2 ∧
      GhostExtends G G' (Rd.ofEngine names before) ∧ FrameGrows Δ Δ' ∧
      Inv W' G' Δ' names out.2 ∧ StoreExtends (Rd.ofEngine names before) (Rd.ofEngine names out.2) ∧
      Terms.TermsWF out.2.t out.2.env ambient.assignment ∧
      StoreInvariantPreserved before out.2 ∧ ∃ expr,
        ExprReads out.2.t out.2.env (localTypes context) result expr ∧
        CodeReadback W' out.2.t out.2.env (localTypes context) Δ' code expr

/-- A successful entry point returns its evaluation's value and engine. -/
theorem verdict_ok {T : Type} {self : nbe.Engine} {r : core.result.Result T nbe.Failure} {out}
    (h : nbe.Engine.verdict self r = ok out) {v} (success : out.1 = .Ok v) :
    r = .Ok v ∧ out.2 = self := by
  unfold nbe.Engine.verdict at h
  cases r with
  | Ok x =>
    cases Result.ok_injective h
    cases success
    exact ⟨rfl, rfl⟩
  | Err f =>
    obtain ⟨⟨e, en⟩, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    cases success

/-- The read-back contracts make every successful `read_back` an exact read-back. -/
theorem readback {names} (quote : ∀ W, QuoteCore W names) : Readback names := by
  intro W G Δ before handle code out context ambient inv read below usable localsRead hw call result
    success
  unfold nbe.Engine.read_back at call
  obtain ⟨⟨r, en⟩, hq, call⟩ := bind_eq_ok call
  obtain ⟨rfl, hout⟩ := verdict_ok call success
  obtain ⟨W', wx, storage, wf, preserved, G', Δ', hg, hf, hi, hs, hres⟩ :=
    (quote W).quote before handle _ hq G Δ code context inv read below usable localsRead
  obtain ⟨expr, hexpr, hcode⟩ := hres result rfl
  rw [hout]
  exact ⟨W', G', Δ', wx, storage, hg, hf, hi, hs, wf ambient.assignment (fun _ _ => rfl) hw, preserved, expr,
    hexpr, hcode⟩

/-- The native gate's declarations already read from the source term store, as `StructuralWorldMatches.installer` ensures. Appending expression nodes and term-universe levels therefore preserves authorization. The unrestricted statement would forbid all authorization (`Native.nativeTermsFrame_iff_no_authorization`). -/
def NativeTermsFrame : Prop :=
  ∀ (t t' : term.Terms) (e : env.Environment) n,
    (∃ image, EnvironmentReads t e image) →
    arenaData t.scope.nodes <+: arenaData t'.scope.nodes → arenaData t.u.levels <+: arenaData t'.u.levels →
    native.authorized t' e n = ok true → native.authorized t e n = ok true

/-- Exporting a store level preserves its natural valuation in the term universe arena and existing readings. This is the level-copy obligation of `Checker.infer_sort` and `Checker.sort`. -/
def ExportLevel (Ready : nbe.Engine → Prop) : Prop :=
  ∀ before level result after u,
    Ready before →
    LevelReads before.env.name_keys before.s.u.levels level u →
    nbe.Engine.export_level before level = ok (result, after) →
    ReadingExtends before.t after.t before.env after.env ∧
      ∃ v, LevelReads after.env.name_keys after.t.u.levels result v ∧
        Inductive.LevelEq u v

/-- Provisional generated-rule obligation: the typed recursor builder and nested restoration establish full RHS checking templates at their declared universe parameters, before any later computation-rule or restored-type checks. Such rules are already installed and may fire iota during those checks, so their semantic justification cannot come from the check that is currently using them. The certificate is indexed by the actual generated declaration data and its structural parameter reading. -/
def GeneratedRuleTemplates (W : World) (declarations : List env.Decl) : Prop :=
  ∀ declaration ∈ declarations, ∀ parameters,
    List.Forall₂ (CNameReads W.environment) declaration.params.val parameters →
    ∀ np ni nm minors rules k parent,
      declaration.kind = .Recursor np ni nm minors rules k parent →
      ∀ rule ∈ rules.val, FullCheckTemplate W parameters rule.rhs

/-- A checker creation/reset obligation is separate from evaluator execution: clients must establish the phase's invariant after `Checker.new` and after a saved local telescope is restored. -/
def CheckerInitialization
    (Ready : term.Terms → env.Environment → nbe.Store → alloc.vec.Vec U32 → Prop)
    (State : nbe.Engine → Prop) : Prop :=
  ∀ terms environment store params checker,
    Ready terms environment store params →
    check.Checker.new terms environment store params = ok checker → State checker.en

/-- Every installed constructor signature has a full root check in the current declaration world, at its own universe parameters. -/
def ConstructorTypesChecked (W : World) : Prop :=
  ∀ n d parent params fields,
    W.decl n = some d → d.kind = .Constructor parent params fields →
      FullCheckTemplate W d.params d.ty

end Kernel.Proof.Inductive.Needs
