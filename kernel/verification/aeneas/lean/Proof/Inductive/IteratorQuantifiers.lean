import Proof.Inductive.IteratorFind

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Universal slice testing with a pure predicate is exactly list universal testing on the remaining elements. -/
theorem slice_all_spec {T P : Type} (predicate : core.ops.function.FnMut P T Bool)
    (state : P) (test : T → Bool)
    (pure : ∀ x, predicate.call_mut state x = ok (test x, state)) :
    ∀ iter result rest,
      StdModel.all (core.iter.traits.iterator.IteratorSliceIter T) predicate iter state = ok (result, rest) →
      result = (iter.slice.val.drop iter.i).all test := by
  partial_induct StdModel.all
  intro rec ih iter result rest h
  dsimp only at h
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · next bound =>
    simp only [bind_ok] at h
    dsimp! only at h
    rw [pure] at h
    simp only [bind_ok] at h
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    rw [List.drop_eq_getElem_cons bound, List.all_cons]
    change (if test iter.slice.val[iter.i] then _ else _) = ok (result, rest) at h
    cases flag : test iter.slice.val[iter.i] <;>
      simp only [flag, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and] at h ⊢
    · cases Result.ok_injective h; rfl
    · exact ih _ _ _ h
  · simp only [bind_ok] at h
    dsimp! only at h
    cases Result.ok_injective h
    have bound : iter.slice.val.length ≤ iter.i := by scalar_tac
    simp only [List.drop_eq_nil_of_le bound, List.all_nil]

/-- Existential slice testing with a pure predicate is exactly list existential testing on the remaining elements. -/
theorem slice_any_spec {T P : Type} (predicate : core.ops.function.FnMut P T Bool)
    (state : P) (test : T → Bool)
    (pure : ∀ x, predicate.call_mut state x = ok (test x, state)) :
    ∀ iter result rest,
      StdModel.any (core.iter.traits.iterator.IteratorSliceIter T) predicate iter state = ok (result, rest) →
      result = (iter.slice.val.drop iter.i).any test := by
  partial_induct StdModel.any
  intro rec ih iter result rest h
  dsimp only at h
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · next bound =>
    simp only [bind_ok] at h
    dsimp! only at h
    rw [pure] at h
    simp only [bind_ok] at h
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    rw [List.drop_eq_getElem_cons bound, List.any_cons]
    change (if test iter.slice.val[iter.i] then _ else _) = ok (result, rest) at h
    cases flag : test iter.slice.val[iter.i] <;>
      simp only [flag, Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.true_or] at h ⊢
    · exact ih _ _ _ h
    · cases Result.ok_injective h; rfl
  · simp only [bind_ok] at h
    dsimp! only at h
    cases Result.ok_injective h
    have bound : iter.slice.val.length ≤ iter.i := by scalar_tac
    simp only [List.drop_eq_nil_of_le bound, List.any_nil]

/-- A false existential slice test executes the predicate on every remaining element. The predicate may fail, but every successful call retains its captured state. -/
theorem slice_any_false_calls {T P : Type} (predicate : core.ops.function.FnMut P T Bool)
    (stable : ∀ state item verdict after, predicate.call_mut state item = ok (verdict, after) → after = state) :
    ∀ iter state after,
      StdModel.any (core.iter.traits.iterator.IteratorSliceIter T) predicate iter state = ok (false, after) →
      ∀ item ∈ iter.slice.val.drop iter.i,
        predicate.call_mut state item = ok (false, state) := by
  partial_induct StdModel.any
  intro rec ih iter state after run
  dsimp only at run
  unfold core.slice.iter.IteratorSliceIter.next at run
  split at run
  · next bound =>
    simp only [bind_ok] at run
    dsimp! only at run
    obtain ⟨⟨verdict, middle⟩, call, run⟩ := bind_eq_ok run
    have same := stable _ _ _ _ call
    subst middle
    dsimp! only at run
    cases verdict with
    | true => simp at run
    | false =>
      have rest := ih _ _ _ run
      rw [List.drop_eq_getElem_cons bound]
      intro item member
      rcases List.mem_cons.mp member with rfl | member
      · exact call
      · exact rest item member
  · simp only [bind_ok] at run
    dsimp! only at run
    cases Result.ok_injective run
    have bound : iter.slice.val.length ≤ iter.i := by scalar_tac
    simp only [List.drop_eq_nil_of_le bound, List.not_mem_nil, IsEmpty.forall_iff, implies_true]

end Kernel.Proof.Inductive
