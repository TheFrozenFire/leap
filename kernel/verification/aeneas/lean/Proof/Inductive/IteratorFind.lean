import Kernel.Funs
import Proof.Fixpoint

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Slice search with a pure predicate returns the first matching element of the remaining slice. -/
theorem slice_find_spec {T P : Type} (predicate : core.ops.function.FnMut P T Bool)
    (state : P) (test : T → Bool)
    (pure : ∀ x, predicate.call_mut state x = ok (test x, state)) :
    ∀ iter result rest,
      StdModel.find (core.iter.traits.iterator.IteratorSliceIter T) predicate iter state = ok (result, rest) →
      result = (iter.slice.val.drop iter.i).find? test := by
  partial_induct StdModel.find
  intro rec ih iter result rest h
  dsimp only at h
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · next hbound =>
    change iter.i < iter.slice.val.length at hbound
    simp only [bind_ok] at h
    dsimp! only at h
    rw [pure] at h
    simp only [bind_ok] at h
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    rw [List.drop_eq_getElem_cons hbound, List.find?_cons]
    change (if test iter.slice.val[iter.i] then _ else _) = ok (result, rest) at h
    cases ht : test iter.slice.val[iter.i] <;> simp only [ht, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · exact ih _ _ _ h
    · cases Result.ok_injective h; rfl
  · simp only [bind_ok] at h
    dsimp! only at h
    cases Result.ok_injective h
    have hi : iter.slice.val.length ≤ iter.i := by scalar_tac
    simp only [List.drop_eq_nil_iff.mpr hi, List.find?_nil]

end Kernel.Proof.Inductive
