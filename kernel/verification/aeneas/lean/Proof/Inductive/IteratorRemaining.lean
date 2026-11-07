import Kernel.Funs
import Proof.Fixpoint

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- A successful iterator step removes exactly the returned head, or certifies that the remaining list is empty. -/
def NextRemaining {I T : Type} (iterator : core.iter.traits.iterator.Iterator I T)
    (remaining : I → List T) : Prop :=
  ∀ before item after, iterator.next before = ok (item, after) →
    match item with
    | none => remaining before = []
    | some value => remaining before = value :: remaining after

/-- Slice iteration consumes its remaining elements in their original order. -/
theorem slice_next_remaining (T : Type) :
    NextRemaining (core.iter.traits.iterator.IteratorSliceIter T)
      (fun iter => iter.slice.val.drop iter.i) := by
  intro iter item after h
  change core.slice.iter.IteratorSliceIter.next iter = ok (item, after) at h
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · next hi =>
    cases Result.ok_injective h
    change iter.i < iter.slice.val.length at hi
    exact List.drop_eq_getElem_cons hi
  · cases Result.ok_injective h
    exact List.drop_eq_nil_of_le (by scalar_tac)

/-- Zipping two list-refining iterators refines list zip, including early exhaustion of either input. -/
theorem zip_next_remaining {A B T U : Type}
    (left : core.iter.traits.iterator.Iterator A T)
    (right : core.iter.traits.iterator.Iterator B U)
    (xs : A → List T) (ys : B → List U)
    (hx : NextRemaining left xs) (hy : NextRemaining right ys) :
    NextRemaining (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair left right)
      (fun iter => (xs iter.fst).zip (ys iter.snd)) := by
  intro before item after h
  change core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next left right before = ok (item, after) at h
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at h
  obtain ⟨⟨a, first⟩, ha, h⟩ := bind_eq_ok h
  have hxs := hx _ _ _ ha
  cases a with
  | none =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    cases Result.ok_injective h
    simp [hxs]
  | some a =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    obtain ⟨⟨b, second⟩, hb, h⟩ := bind_eq_ok h
    have hys := hy _ _ _ hb
    cases b with
    | none =>
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      cases Result.ok_injective h
      simp [hys]
    | some b =>
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      cases Result.ok_injective h
      simp [hxs, hys]

end Kernel.Proof.Inductive
