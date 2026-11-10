import Proof.Inductive.DeclareInductives

open Aeneas Aeneas.Std Result WP Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

private theorem names_eq_of_ne_false {left right : alloc.vec.Vec U32}
    (h : alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU32 left right = ok false) :
    left.val = right.val := by
  have hs := core.slice.cmp.PartialEqSlice.ne_homo_spec core.cmp.PartialEqU32 left.slice right.slice
    (by intro x y; simp [core.cmp.impls.PartialEqU32.ne, spec_ok])
  have h' : core.slice.cmp.PartialEqSlice.ne core.cmp.PartialEqU32 left.slice right.slice = ok false := by
    simpa [core.slice.cmp.PartialEqSlice.ne, alloc.vec.partial_eq.PartialEqVec.ne,
      alloc.vec.Vec.length, Slice.length, alloc.vec.Vec.val] using h
  rw [h'] at hs
  have equal : left.slice = right.slice := by simpa only [spec_ok, Bool.false_eq_true,
    false_iff, not_not] using hs
  exact congrArg Slice.val equal

/-- Accepted checked installation certifies each remaining type former's exact constructor list, including order and multiplicity. -/
theorem checked_constructor_lists_loop (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (names : Slice U32) (recursive : Bool) :
    ∀ iter before after,
      inductive.declare_checked_inductives_loop inds ctors names iter before recursive = ok (.Ok (), after) →
      ∀ i ∈ iter.slice.val.drop iter.i,
        i.ctors.val = (ctors.val.filter (fun c => c.induct == i.d.name)).map (·.d.name) := by
  partial_induct inductive.declare_checked_inductives_loop
  intro rec ih iter before after h
  dsimp only at h
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · next bound =>
    simp only [bind_ok] at h
    obtain ⟨found, collection, h⟩ := bind_eq_ok h
    obtain ⟨different, comparison, h⟩ := bind_eq_ok h
    cases different with
    | true => obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h
    | false =>
      have equal := (names_eq_of_ne_false comparison).symm.trans (ctors_of_spec collection)
      simp only [lift, alloc.sync.Arc.new, bind_ok] at h
      iterate 5
        obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨result, environment⟩, _, h⟩ := bind_eq_ok h
      cases result with
      | Err error => simp at h
      | Ok unit =>
        have tail := ih _ _ _ h
        rw [List.drop_eq_getElem_cons bound]
        intro i member
        rcases List.mem_cons.mp member with rfl | member
        · exact equal
        · exact tail i member
  · simp only [bind_ok] at h
    have exhausted : iter.slice.val.length ≤ iter.i := by scalar_tac
    simp [List.drop_eq_nil_of_le exhausted]

/-- The actual checked type-former installer establishes the source constructor lists used by reciprocal metadata certification. -/
theorem checked_constructor_lists {before after inds ctors names recursive}
    (h : inductive.declare_checked_inductives before inds ctors names recursive = ok (.Ok (), after)) :
    ∀ i ∈ inds.val, i.ctors.val =
      (ctors.val.filter (fun c => c.induct == i.d.name)).map (·.d.name) := by
  unfold inductive.declare_checked_inductives at h
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at h
  simpa using checked_constructor_lists_loop inds ctors names recursive _ _ _ h

end Kernel.Proof.Inductive
