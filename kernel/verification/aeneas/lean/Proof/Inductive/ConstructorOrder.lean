import Proof.Fixpoint
import Kernel.Funs

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- The generated constructor filter retains parent membership and original constructor order. -/
theorem ctors_of_loop_spec (parent : U32) :
    ∀ iter names out, inductive.ctors_of_loop iter parent names = ok out →
      out.val = names.val ++
        ((iter.slice.val.drop iter.i).filter (fun c => c.induct == parent)).map (·.d.name) := by
  partial_induct inductive.ctors_of_loop
  intro rec ih iter names out h
  dsimp only at h
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · next hbound =>
    simp only [bind_ok] at h
    change (if iter.slice.val[iter.i].induct = parent then do
      let next ← alloc.vec.Vec.push names iter.slice.val[iter.i].d.name
      rec { iter with i := iter.i + 1 } next
      else rec { iter with i := iter.i + 1 } names) = ok out at h
    rw [List.drop_eq_getElem_cons hbound]
    split at h
    · next hparent =>
      obtain ⟨next, hp, h⟩ := bind_eq_ok h
      have hi := ih _ next out h
      have hv : next.val = names.val ++ [iter.slice.val[iter.i].d.name] := by
        unfold alloc.vec.Vec.push at hp
        dsimp only at hp
        split at hp
        · cases Result.ok_injective hp; simp
        · simp at hp
      simpa [hparent, hv, List.append_assoc] using hi
    · next hparent =>
      simpa [hparent] using ih _ names out h
  · simp only [bind_ok] at h
    cases Result.ok_injective h
    have hi : iter.slice.val.length ≤ iter.i := by scalar_tac
    simp [List.drop_eq_nil_iff.mpr hi]

/-- The generated constructor-list helper returns exactly the constructors of its parent in block order. -/
theorem ctors_of_spec {ctors parent out} (h : inductive.ctors_of ctors parent = ok out) :
    out.val = (ctors.val.filter (fun c => c.induct == parent)).map (·.d.name) := by
  unfold inductive.ctors_of at h
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at h
  simpa [alloc.vec.Vec.new] using ctors_of_loop_spec parent _ _ _ h

end Kernel.Proof.Inductive
