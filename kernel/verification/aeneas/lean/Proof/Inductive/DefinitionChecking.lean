import Proof.Inductive.CheckerCreation

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Accepted definition checking retains the actual full inference of its value, evaluation of its declared type and positive comparison of the two types. These are checking calls, independent of the declaration's later installation. -/
theorem check_typed_value_checked {before after declaration value}
    (accepted : check.check_typed before declaration (some value) false = ok (.Ok (), after)) :
    ∃ start inferred evaluated valueType declaredType,
      nbe.Engine.infer_term start true value = ok (.Ok valueType, inferred) ∧
      nbe.Engine.eval_term inferred declaration.ty = ok (.Ok declaredType, evaluated) ∧
      nbe.Engine.types_agree evaluated valueType declaredType = ok (.Ok true, after) ∧
      ∃ type typed level, nbe.Engine.infer_term before true declaration.ty = ok (.Ok type, typed) ∧
        nbe.Engine.level_of_sort typed type = ok (.Ok level, start) := by
  unfold check.check_typed at accepted
  obtain ⟨⟨typeResult, typed⟩, typeInference, accepted⟩ := bind_eq_ok accepted
  cases typeResult with
  | Err error => simp at accepted
  | Ok type =>
    obtain ⟨⟨sortResult, sorted⟩, sortInference, accepted⟩ := bind_eq_ok accepted
    cases sortResult with
    | Err error => simp at accepted
    | Ok level =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at accepted
      obtain ⟨⟨valueResult, inferred⟩, inference, accepted⟩ := bind_eq_ok accepted
      cases valueResult with
      | Err error => simp at accepted
      | Ok valueType =>
        obtain ⟨⟨declaredResult, evaluated⟩, evaluation, accepted⟩ := bind_eq_ok accepted
        cases declaredResult with
        | Err error => simp at accepted
        | Ok declaredType =>
          obtain ⟨⟨comparisonResult, compared⟩, comparison, accepted⟩ := bind_eq_ok accepted
          cases comparisonResult with
          | Err error => simp at accepted
          | Ok equal =>
            cases equal with
            | false => obtain ⟨_, _, accepted⟩ := bind_eq_ok accepted; simp at accepted
            | true =>
              cases Result.ok_injective accepted
              exact ⟨sorted, inferred, evaluated, valueType, declaredType, inference, evaluation, comparison,
                type, typed, level, typeInference, sortInference⟩

/-- Every accepted declaration check starts by fully checking its declared type, including axioms, opaque declarations and definitions at every safety setting. -/
theorem check_typed_type_checked {before after declaration value theorem_}
    (accepted : check.check_typed before declaration value theorem_ = ok (.Ok (), after)) :
    ∃ type inferred,
      nbe.Engine.infer_term before true declaration.ty = ok (.Ok type, inferred) := by
  unfold check.check_typed at accepted
  obtain ⟨⟨verdict, inferred⟩, inference, accepted⟩ := bind_eq_ok accepted
  cases verdict with
  | Err error => simp at accepted
  | Ok type => exact ⟨type, inferred, inference⟩

end Kernel.Proof.Inductive
