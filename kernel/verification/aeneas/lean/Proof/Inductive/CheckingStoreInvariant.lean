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

end Kernel.Proof.Inductive
