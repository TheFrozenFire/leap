import Proof.Inductive.IteratorRemaining

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Reverse slice iteration consumes the remaining suffix from right to left. -/
theorem reverse_slice_next_remaining (T : Type) :
    ∀ (iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter T)) item after,
      core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
        (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT T)
        iter = ok (item, after) →
      match item with
      | none => (iter.iter.slice.val.drop iter.iter.i).reverse = []
      | some value => (iter.iter.slice.val.drop iter.iter.i).reverse =
          value :: (after.iter.slice.val.drop after.iter.i).reverse := by
  intro iter item after h
  change core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next _ iter = ok (item, after) at h
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next at h
  change (do
    let (item, next) ← core.slice.iter.IteratorSliceIter.next_back iter.iter
    ok (item, {iter := next})) = ok (item, after) at h
  unfold core.slice.iter.IteratorSliceIter.next_back at h
  split at h
  · next hi =>
    simp only [bind_ok] at h
    cases Result.ok_injective h
    apply List.reverse_eq_cons_iff.mpr
    simp only [List.reverse_reverse]
    have ht := List.take_append_getElem (l := iter.iter.slice.val)
      (i := iter.iter.slice.val.length - 1) (by omega)
    have he : iter.iter.slice.val.length - 1 + 1 = iter.iter.slice.val.length := by omega
    rw [he, List.take_length] at ht
    have hd := congrArg (List.drop iter.iter.i) ht
    rw [List.drop_append_of_le_length (by simp; omega)] at hd
    simp only [Slice.from_val]
    exact hd.symm
  · simp only [bind_ok] at h
    cases Result.ok_injective h
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl

end Kernel.Proof.Inductive
