import Proof.Inductive.ReverseRemaining

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Reverse interval iteration returns the predecessor of its exclusive upper endpoint and leaves the lower endpoint fixed. -/
theorem reverse_range_next {iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32)}
    {item after}
    (h : core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepU32) iter = ok (item, after)) :
    match item with
    | none => iter.iter.«end».val ≤ iter.iter.start.val ∧ after = iter
    | some value => iter.iter.start.val ≤ value.val ∧ value.val + 1 = iter.iter.«end».val ∧
        after.iter.start = iter.iter.start ∧ after.iter.«end» = value := by
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next at h
  obtain ⟨⟨item, range⟩, hn, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  change core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back core.iter.range.StepU32 iter.iter = ok (item, range) at hn
  unfold core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back at hn
  simp only [core.iter.range.StepU32, core.iter.range.UScalarStep, core.cmp.PartialOrdU32,
    core.cmp.impls.PartialOrdU32.lt, liftFun2, bind_ok] at hn
  split at hn
  · next hi =>
    simp only [core.iter.range.UScalarStep.backward_checked] at hn
    split at hn
    · simp only [bind_ok] at hn
      cases Result.ok_injective hn
      refine ⟨?_, ?_, rfl, rfl⟩ <;> scalar_tac
    · next hbad => scalar_tac
  · next hi =>
    cases Result.ok_injective hn
    exact ⟨by scalar_tac, rfl⟩

end Kernel.Proof.Inductive
