import Proof.Inductive.CheckedConstructorFields
import Proof.Reader.DeclarationCapture

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- Every successful constructor callback supplies a parameter or a newly allocated field; it never stops on a Π. -/
theorem constructor_callback_supplies {next before position domain value after closure back backFlag}
    (call : inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut9CheckerUsizeU32ResultOptionU32Error.call_mut
      next (before, position, domain) = ok (.Ok value, after, closure, back, backFlag)) : value.isSome = true := by
  unfold inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut9CheckerUsizeU32ResultOptionU32Error.call_mut at call
  rcases next with ⟨np, params, result, inds, levels, recursiveFields, names, flag⟩
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
  repeat' dependency_step call
  all_goals first | (cases Result.ok_injective call; rfl) | cases Result.ok_injective call

/-- Accepted constructor callbacks retain either the parameter's inference and positive comparison, or the field's sort check, accepted universe guard, positivity check and actual local allocation. Structural guards retain each intervening checker state. -/
theorem constructor_callback_raw_calls {np params result inds levels recursiveFields names flag before count domain handle after closure back backFlag}
    (call : inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut9CheckerUsizeU32ResultOptionU32Error.call_mut
      (np, params, result, inds, levels, recursiveFields, names, flag) (before, count, domain) =
        ok (.Ok (some handle), after, closure, back, backFlag)) :
    (∃ parameter type inferred compared,
      Slice.index_usize params count = ok parameter ∧
      check.Checker.infer before parameter false = ok inferred ∧ inferred.1 = .Ok type ∧
      check.Checker.defeq inferred.2 domain type = ok compared ∧ compared.1 = .Ok true ∧
      after = compared.2 ∧ handle = parameter ∧ count.val < np.val) ∨
    (∃ level sorted positive success,
      check.Checker.infer_sort before domain false = ok sorted ∧ sorted.1 = .Ok level ∧
      (universe.Terms.level_eq sorted.2.en.t result 0#u32 = ok true ∨
        universe.Terms.level_le sorted.2.en.t level result = ok true) ∧
      inductive.positive sorted.2 domain inds params levels recursiveFields.deref = ok positive ∧ positive.1 = .Ok success ∧
      check.Checker.local positive.2 domain none = ok (handle, after)) := by
  unfold inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut9CheckerUsizeU32ResultOptionU32Error.call_mut at call
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
  repeat' dependency_step call
  all_goals cases Result.ok_injective call
  all_goals simp_all only
  all_goals first
    | exact .inl ⟨_, _, _, _, by first | assumption | rfl, by first | assumption | rfl, by first | assumption | rfl, by first | assumption | rfl, by first | assumption | rfl, rfl, rfl, by scalar_tac⟩
    | exact .inr ⟨_, _, _, _, by first | assumption | rfl, by first | assumption | rfl,
        by first | exact .inl (by assumption) | exact .inr (by assumption),
        by first | assumption | rfl, by first | assumption | rfl, by first | assumption | rfl⟩

/-- An accepted constructor callback exposes the exact successful checking and allocation calls used by its two branches. -/
theorem constructor_callback_calls {np params result inds levels recursiveFields names flag before count domain handle after closure back backFlag}
    (call : inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut9CheckerUsizeU32ResultOptionU32Error.call_mut
      (np, params, result, inds, levels, recursiveFields, names, flag) (before, count, domain) =
        ok (.Ok (some handle), after, closure, back, backFlag)) :
    (∃ parameter type inferred,
      Slice.index_usize params count = ok parameter ∧
      check.Checker.infer before parameter false = ok (.Ok type, inferred) ∧
      check.Checker.defeq inferred domain type = ok (.Ok true, after) ∧ handle = parameter) ∨
    (∃ level sorted positive recursive,
      check.Checker.infer_sort before domain false = ok (.Ok level, sorted) ∧
      (universe.Terms.level_eq sorted.en.t result 0#u32 = ok true ∨
        universe.Terms.level_le sorted.en.t level result = ok true) ∧
      inductive.positive sorted domain inds params levels recursiveFields.deref = ok (.Ok recursive, positive) ∧
      check.Checker.local positive domain none = ok (handle, after)) := by
  rcases constructor_callback_raw_calls call with
    ⟨parameter, type, inferred, compared, parameterCall, inference, inferredOk, comparison, comparedOk, rfl, equal, _⟩ |
    ⟨level, sorted, positive, success, inference, sortedOk, universeGuard, positivity, positiveOk, allocation⟩
  · exact .inl ⟨parameter, type, inferred.2, parameterCall,
      inference.trans (congrArg ok (Prod.ext inferredOk rfl)),
      comparison.trans (congrArg ok (Prod.ext comparedOk rfl)), equal⟩
  · exact .inr ⟨level, sorted.2, positive.2, success,
      inference.trans (congrArg ok (Prod.ext sortedOk rfl)), universeGuard,
      positivity.trans (congrArg ok (Prod.ext positiveOk rfl)), allocation⟩

/-- A callback beyond the shared parameter prefix has an actual field sort
check and an accepted universe guard before positivity and local allocation. -/
theorem constructor_callback_field_calls {np params result inds levels recursiveFields names flag before count domain handle after closure back backFlag}
    (field : np.val ≤ count.val)
    (call : inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut9CheckerUsizeU32ResultOptionU32Error.call_mut
      (np, params, result, inds, levels, recursiveFields, names, flag) (before, count, domain) =
        ok (.Ok (some handle), after, closure, back, backFlag)) :
    ∃ level sorted positive recursive,
      check.Checker.infer_sort before domain false = ok (.Ok level, sorted) ∧
      (universe.Terms.level_eq sorted.en.t result 0#u32 = ok true ∨
        universe.Terms.level_le sorted.en.t level result = ok true) ∧
      inductive.positive sorted domain inds params levels recursiveFields.deref = ok (.Ok recursive, positive) ∧
      check.Checker.local positive domain none = ok (handle, after) := by
  rcases constructor_callback_raw_calls call with
    ⟨parameter, type, inferred, compared, parameterCall, inference, inferredOk, comparison, comparedOk, equal, handleEq, bound⟩ |
    ⟨level, sorted, positive, success, inference, sortedOk, universeGuard, positivity, positiveOk, allocation⟩
  · omega
  · exact ⟨level, sorted.2, positive.2, success,
      inference.trans (congrArg ok (Prod.ext sortedOk rfl)), universeGuard,
      positivity.trans (congrArg ok (Prod.ext positiveOk rfl)), allocation⟩

/-- The recursive-field accumulator records exactly the newly allocated local
when positivity classifies the current field as recursive. -/
theorem constructor_callback_recursive_fields
    {np params result inds levels recursiveFields names flag before count domain handle after closure back backFlag}
    (field : np.val ≤ count.val)
    (call : inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut9CheckerUsizeU32ResultOptionU32Error.call_mut
      (np, params, result, inds, levels, recursiveFields, names, flag) (before, count, domain) =
        ok (.Ok (some handle), after, closure, back, backFlag)) :
    ∃ level sorted positive recursive,
      check.Checker.infer_sort before domain false = ok (.Ok level, sorted) ∧
      inductive.positive sorted domain inds params levels recursiveFields.deref = ok (.Ok recursive, positive) ∧
      check.Checker.local positive domain none = ok (handle, after) ∧
      closure.2.2.2.2.2.1.val = if recursive then recursiveFields.val ++ [handle] else recursiveFields.val := by
  obtain ⟨level, sorted, positive, recursive, sorting, _, positivity, allocation⟩ :=
    constructor_callback_field_calls field call
  refine ⟨level, sorted, positive, recursive, sorting, positivity, allocation, ?_⟩
  have hn : ¬ count < np := by scalar_tac
  unfold inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut9CheckerUsizeU32ResultOptionU32Error.call_mut at call
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
  rw [ite_eq_right hn] at call
  repeat' first
    | simp only [sorting, positivity, allocation, bind_ok] at call
    | dependency_step call
  all_goals cases Result.ok_injective call
  all_goals simp_all only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  all_goals exact Levels.vec_push_val (by assumption)

end Kernel.Proof.Inductive
