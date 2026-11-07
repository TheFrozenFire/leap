import Proof.Nbe.Contracts
import Proof.Nbe.Phases
import Proof.Inductive.Syntax

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive.Needs

open Nbe

/-- The shared evaluator contract assumed by installer clients, for the actual generated fixed point. Each environment phase supplies its own world and invariant. -/
def EvaluatorCore (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  Nbe.CoreSpec W names Proof.Core.functions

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

/-- Read-back must give an expression reading related to the input code, preserve existing syntax, and maintain the caller's invariant. `Represents` fixes the mathematical code-to-expression relation; `State` fixes the phase invariant, including its explicit local assignment. This is an explicit obligation beyond `CoreSpec`, whose `quote` component promises `True`. -/
def Readback (State : nbe.Engine → Prop) (locals : U32 → Option ConLeche.Expr)
    (Represents : Nbe.CVal → ConLeche.Expr → Prop) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ before handle result after code,
    State before → Nbe.ReadsVal (Nbe.Rd.ofEngine names before) handle code →
    nbe.Engine.quote before handle = ok (.Ok result, after) →
    State after ∧ ReadingExtends before.t after.t before.env after.env ∧
      ∃ expr, ExprReads after.t after.env locals result expr ∧ Represents code expr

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
