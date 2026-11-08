import Proof.Nbe.Contracts
import Proof.Nbe.Phases
import Proof.Inductive.AmbientLocals
import Proof.Inductive.Syntax
import Proof.Inductive.CodeReadback
import Proof.Terms.StoreInvariant
import Proof.Levels.EngineCache

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive.Needs

open Nbe

/-- The shared evaluator contract assumed by installer clients, for the actual generated fixed point. Each environment phase supplies its own world and invariant. -/
def EvaluatorCore (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  Nbe.CoreSpec W names Proof.Core.functions

/-- A checker input already belongs to its world and mentions only the frame's term-level locals. Presence prevents later allocation from changing a vacuous scope certificate for an absent handle. -/
structure TermScoping (W : World) (Δ : Ctx) (e : U32) : Prop where
  present : (W.node e).isSome
  bound : TermScoped W Δ.termLocals.length e

/-- Actual evaluator entry-point calls made by the term-level checker. The term-store supplement applies to executions of these generated methods. -/
inductive EvaluatorCall : {α : Type} → nbe.Engine → (core.result.Result α error_ast.Error × nbe.Engine) → Prop
  | eval {before env term out} : nbe.Engine.eval before env term = ok out → EvaluatorCall before out
  | infer {before check env term out} : nbe.Engine.infer before check env term = ok out → EvaluatorCall before out
  | whnf {before value out} : nbe.Engine.whnf before value = ok out → EvaluatorCall before out
  | convTypes {before left right out} : nbe.Engine.conv_types before left right = ok out → EvaluatorCall before out
  | sortLevel {before value out} : nbe.Engine.sort_level before value = ok out → EvaluatorCall before out
  | isPropType {before value out} : nbe.Engine.is_prop_type before value = ok out → EvaluatorCall before out
  | quote {before value out} : nbe.Engine.quote before value = ok out → EvaluatorCall before out
  | exportLevel {before level result after} : nbe.Engine.export_level before level = ok (result, after) →
      EvaluatorCall before (.Ok result, after)
  | isSortZero {before value out} : nbe.Engine.is_sort_zero before value = ok out → EvaluatorCall before out

/-- An evaluator call may append term nodes and term-universe levels while leaving its declaration environment fixed. Its term-level locals are unchanged, its final world extends only those term arenas, and its term-store and evaluator invariants hold in that world. The evaluator postcondition retains its code-level evidence. -/
def TermsEnginePost {α : Type} (W : World) (names : verified_arena.Arena env.NameKey)
    (G : Ghost) (Δ : Ctx) (before : nbe.Engine)
    (out : core.result.Result α error_ast.Error × nbe.Engine)
    (locals : U32 → Option ConLeche.Expr)
    (Q : Ctx → Ghost → Rd → α → Prop) : Prop :=
  ∃ W', TermsWorldExtends W W' before.t out.2.t before.env ∧
    out.2.env = before.env ∧
    out.2.locals = before.locals ∧
    arenaData before.t.scope.nodes <+: arenaData out.2.t.scope.nodes ∧
    arenaData before.t.u.levels <+: arenaData out.2.t.u.levels ∧
    Terms.TermsWF out.2.t out.2.env locals ∧
    EnginePost W' names G Δ before out Q

/-- The term-store extension supplement for every evaluator entry-point call used by checker clients, on both Rust success and error. It preserves the full evaluator postcondition, including `StoreInv`, in a terms-only extended world, appends the engine's term arenas, preserves its term-level locals exactly, and preserves the full `Terms.StoreInvariant`, including scope caches, instance caches and canonical free names. -/
structure EnginePostTermsExtend (names : verified_arena.Arena env.NameKey) : Prop where
  frame : ∀ {α : Type} W G Δ before (out : core.result.Result α error_ast.Error × nbe.Engine) locals,
    Inv W G Δ names before → Terms.TermsWF before.t before.env locals →
    EvaluatorCall before out → TermsEnginePost W names G Δ before out locals (fun _ _ _ _ => True)
  strengthen : ∀ {α : Type} W G Δ before (out : core.result.Result α error_ast.Error × nbe.Engine) locals Q,
    Inv W G Δ names before → Terms.TermsWF before.t before.env locals →
    EvaluatorCall before out → EnginePost W names G Δ before out Q →
    TermsEnginePost W names G Δ before out locals Q
  storeInvariant : ∀ {α : Type} W G Δ before (out : core.result.Result α error_ast.Error × nbe.Engine) locals,
    Inv W G Δ names before → Terms.StoreInvariant before.t before.env locals →
    EvaluatorCall before out → Terms.StoreInvariant out.2.t out.2.env locals

/-- Rebinding a total ambient assignment outside the active telescope preserves the full term-store invariant: its structural fields are independent of the local types, and all retained free nodes have readings under either total assignment. Scope-cache, instance-cache and canonical-free-name invariants are included. -/
def StoreInvariantRebind : Prop :=
  ∀ context terms environment (before after : AmbientLocals context),
    Terms.StoreInvariant terms environment before.assignment →
    Terms.StoreInvariant terms environment after.assignment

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
  simpa only [Nbe.Contract.sort_level, Proof.Core.sort_level.eq_functions] using Nbe.CoreSpec.sort_level h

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

/-- The exact read-back obligation for installer clients. On either Rust verdict the world gains only appended terms, the environment is unchanged, and the evaluator invariant and store extension are retained. On success the returned term reads as the constructor-directed read-back of the input code in that extended world. -/
def Readback (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ W G Δ before handle code out context (ambient : AmbientLocals context),
    Inv W G Δ names before → ReadsVal (Rd.ofEngine names before) handle code →
    code.Below Δ.depth → G.UsableVal Δ handle →
    LocalContextReads before.t before.env before.locals.val context →
    Terms.TermsWF before.t before.env ambient.assignment →
    nbe.Engine.quote before handle = ok out →
    ∃ W' G' Δ', TermsWorldExtends W W' before.t out.2.t before.env ∧ ReadbackStorage before out.2 ∧
      GhostExtends G G' (Rd.ofEngine names before) ∧ FrameGrows Δ Δ' ∧
      Inv W' G' Δ' names out.2 ∧ StoreExtends (Rd.ofEngine names before) (Rd.ofEngine names out.2) ∧
      Terms.TermsWF out.2.t out.2.env ambient.assignment ∧
      ∀ result, out.1 = .Ok result → ∃ expr,
        ExprReads out.2.t out.2.env (localTypes context) result expr ∧
        CodeReadback W' out.2.t out.2.env (localTypes context) Δ' code expr

/-- Exporting a store level preserves its natural valuation in the term universe arena and existing readings. This is the level-copy obligation of `Checker.infer_sort` and `Checker.sort`. -/
def ExportLevel (Ready : nbe.Engine → Prop) : Prop :=
  ∀ before level result after u,
    Ready before →
    LevelReads before.env.name_keys before.s.u.levels level u →
    nbe.Engine.export_level before level = ok (result, after) →
    ReadingExtends before.t after.t before.env after.env ∧
      ∃ v, LevelReads after.env.name_keys after.t.u.levels result v ∧
        Inductive.LevelEq u v

/-- A checker creation/reset obligation is separate from evaluator execution: clients must establish the phase's invariant after `Checker.new` and after a saved local telescope is restored. -/
def CheckerInitialization
    (Ready : term.Terms → env.Environment → nbe.Store → alloc.vec.Vec U32 → Prop)
    (State : nbe.Engine → Prop) : Prop :=
  ∀ terms environment store params checker,
    Ready terms environment store params →
    check.Checker.new terms environment store params = ok checker → State checker.en

/-- The contract selected by `CoreSpec` for read-back contains no expression-reading or code-reification conclusion. -/
theorem core_quote_contract (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Nbe.Contract.quote W names fs := True.intro

end Kernel.Proof.Inductive.Needs
