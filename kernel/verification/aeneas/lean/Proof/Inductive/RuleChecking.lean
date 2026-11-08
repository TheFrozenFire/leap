import Proof.Inductive.CheckerCreation

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- An accepted computation-rule check fully infers the original RHS applied to the recursor prefix and constructor fields, and compares its inferred type positively with the left side's. Both application calls and the full inference are retained as installer ghost evidence. -/
theorem check_rule_rhs_checked {app before after rule}
    (accepted : inductive.RecursorApp.check_rule app before rule = ok (.Ok (), after)) :
    ∃ (start : check.Checker) (fields : alloc.vec.Vec U32), ∃ prefixTerm prefixTerms appliedTerm appliedTerms inferred actual expected,
      term.Terms.apps start.en.t rule.rhs app.prefix = ok (prefixTerm, prefixTerms) ∧
      term.Terms.apps prefixTerms prefixTerm (alloc.vec.Vec.deref fields) = ok (appliedTerm, appliedTerms) ∧
      check.Checker.infer {en := {start.en with t := appliedTerms}} appliedTerm true =
        ok (.Ok actual, inferred) ∧
      check.Checker.defeq inferred actual expected = ok (.Ok true, after) := by
  unfold inductive.RecursorApp.check_rule at accepted
  obtain ⟨declarationResult, _, accepted⟩ := bind_eq_ok accepted
  cases declarationResult with
  | Err error => simp at accepted
  | Ok declaration =>
    dsimp! only at accepted
    cases kind : declaration.kind <;> simp only [kind] at accepted
    all_goals try { obtain ⟨_, _, accepted⟩ := bind_eq_ok accepted; simp at accepted }
    case Constructor parent params count =>
      split at accepted
      · obtain ⟨_, _, accepted⟩ := bind_eq_ok accepted; simp at accepted
      · split at accepted
        · obtain ⟨_, _, accepted⟩ := bind_eq_ok accepted; simp at accepted
        · obtain ⟨_, _, accepted⟩ := bind_eq_ok accepted
          obtain ⟨⟨parameterResult, parameterChecker⟩, _, accepted⟩ := bind_eq_ok accepted
          cases parameterResult with
          | Err error => simp at accepted
          | Ok parameterPair =>
            rcases parameterPair with ⟨parameters, tail⟩
            dsimp! only at accepted
            split at accepted
            · obtain ⟨_, _, accepted⟩ := bind_eq_ok accepted; simp at accepted
            · obtain ⟨⟨fieldResult, fieldChecker⟩, _, accepted⟩ := bind_eq_ok accepted
              cases fieldResult with
              | Err error => simp at accepted
              | Ok fieldPair =>
                rcases fieldPair with ⟨fields, result⟩
                dsimp! only at accepted
                obtain ⟨_, _, accepted⟩ := bind_eq_ok accepted
                obtain ⟨_, _, accepted⟩ := bind_eq_ok accepted
                split at accepted
                · obtain ⟨_, _, accepted⟩ := bind_eq_ok accepted; simp at accepted
                · iterate 9
                    obtain ⟨_, _, accepted⟩ := bind_eq_ok accepted
                  obtain ⟨⟨expectedResult, expectedChecker⟩, _, accepted⟩ := bind_eq_ok accepted
                  cases expectedResult with
                  | Err error => simp at accepted
                  | Ok expected =>
                    obtain ⟨⟨prefixTerm, prefixTerms⟩, prefixCall, accepted⟩ := bind_eq_ok accepted
                    obtain ⟨⟨appliedTerm, appliedTerms⟩, appliedCall, accepted⟩ := bind_eq_ok accepted
                    obtain ⟨⟨actualResult, inferred⟩, inference, accepted⟩ := bind_eq_ok accepted
                    cases actualResult with
                    | Err error => simp at accepted
                    | Ok actual =>
                      obtain ⟨⟨comparisonResult, compared⟩, comparison, accepted⟩ := bind_eq_ok accepted
                      cases comparisonResult with
                      | Err error => simp at accepted
                      | Ok equal =>
                        cases equal with
                        | false => obtain ⟨_, _, accepted⟩ := bind_eq_ok accepted; simp at accepted
                        | true =>
                          cases Result.ok_injective accepted
                          exact ⟨expectedChecker, fields, prefixTerm, prefixTerms, appliedTerm, appliedTerms,
                            inferred, actual, expected, prefixCall, appliedCall, inference, comparison⟩

end Kernel.Proof.Inductive
