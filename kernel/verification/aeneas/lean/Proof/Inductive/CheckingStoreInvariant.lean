import Proof.Inductive.EvaluatorSequences
import Proof.Inductive.CheckSequence
import Proof.Inductive.SuppliedChecking

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

open Nbe

/-- Every full term or sort check consists entirely of evaluator calls, including any inferred-type read-back. -/
theorem CheckCall.steps {kind before input after} (check : CheckCall kind before input after) :
    EvaluatorSteps before.en after.en := by
  cases check with
  | term call => exact checker_infer_steps call
  | sort call => exact checker_infer_sort_steps call

/-- Ordered full checking retains the exact evaluator sequence across all requested inputs. -/
theorem CheckSequence.steps {before entries after} (checks : CheckSequence before entries after) :
    EvaluatorSteps before.en after.en := by
  induction checks with
  | nil => exact .nil
  | cons call tail ih => exact call.steps.append ih

/-- Full checking preserves all syntax and cache invariants needed for subsequent binder abstraction, substitution and universe instantiation. -/
theorem CheckSequence.storeInvariant {names}
    (extension : Needs.EnginePostTermsExtend names)
    {before entries after} (checks : CheckSequence before entries after) {W G Δ locals}
    (inv : Inv W G Δ names before.en)
    (store : Terms.StoreInvariant before.en.t before.en.env locals) :
    Terms.StoreInvariant after.en.t after.en.env locals :=
  checks.steps.storeInvariant extension inv store

/-- Supplied-rule checks retain every inference, read-back and conversion call in execution order; positive structural flags contribute no engine mutation. -/
theorem SuppliedRuleChecks.steps {before entries after} (checks : SuppliedRuleChecks before entries after) :
    EvaluatorSteps before.en after.en := by
  induction checks with
  | nil => exact .nil
  | same tail ih => exact ih
  | checked inference comparison tail ih =>
    exact ((checker_infer_steps inference).append (checker_defeq_steps comparison)).append ih

/-- The complete supplied-recursors comparison consists entirely of evaluator calls and structural fast paths. -/
theorem SuppliedRecursorChecks.steps {same actual expected entries before after}
    (checks : SuppliedRecursorChecks same actual expected entries before after) :
    EvaluatorSteps before.en after.en := by
  cases checks with
  | same positive rules => exact rules.steps
  | checked negative inference comparison rules =>
    exact ((checker_infer_sort_steps inference).append (checker_defeq_steps comparison)).append rules.steps

/-- Supplied signature and rule checking preserves the full term-store invariant through inference, read-back, universe export and conversion. -/
theorem SuppliedRecursorChecks.storeInvariant {names}
    (extension : Needs.EnginePostTermsExtend names)
    {same actual expected entries before after}
    (checks : SuppliedRecursorChecks same actual expected entries before after) {W G Δ locals}
    (inv : Inv W G Δ names before.en)
    (store : Terms.StoreInvariant before.en.t before.en.env locals) :
    Terms.StoreInvariant after.en.t after.en.env locals :=
  checks.steps.storeInvariant extension inv store

end Kernel.Proof.Inductive
