import Proof.Inductive.IteratorRemaining
import Proof.Inductive.MetadataComparison
import Proof.Levels.Polynomial

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

private theorem indexed_member {T : Type} {slice : Slice T} {idx : Usize} {value : T}
    (h : Slice.index_usize slice idx = ok value) : value ∈ slice.val := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · next found entry =>
    have equal : found = value := by simpa using h
    subst value
    exact List.mem_of_getElem? (by simpa [Slice.getElem?_Usize_eq] using entry)

/-- An accepted constructor check identifies a source type former with the constructor's declared parent. This fact is independent of evaluator correctness. -/
theorem check_ctor_parent {before after ctor inds params levels result names reflexive}
    (h : inductive.check_ctor before ctor inds params levels result names = ok (.Ok reflexive, after)) :
    ∃ i ∈ inds.val, i.d.name = ctor.induct := by
  unfold inductive.check_ctor at h
  obtain ⟨first, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨checked, checker⟩, _, h⟩ := bind_eq_ok h
  cases checked with
  | Err error => simp at h
  | Ok sort =>
    obtain ⟨⟨checked, checker, _, _, closure, shapes⟩, _, h⟩ := bind_eq_ok h
    cases checked with
    | Err error => simp at h
    | Ok pair =>
      rcases pair with ⟨values, ty⟩
      obtain ⟨⟨found, checker⟩, _, h⟩ := bind_eq_ok h
      cases found with
      | none => obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h
      | some pair =>
        rcases pair with ⟨idx, indices⟩
        obtain ⟨parent, lookup, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h
        · next same =>
          exact ⟨parent, indexed_member lookup, by scalar_tac⟩

/-- Ordered constructor checking certifies parent membership for every remaining source constructor. -/
theorem check_ctors_loop_parents (inds : Slice inductive.Ind) (params levels names : Slice U32) (result : U32) :
    ∀ iter before seen shapes reflexive after,
      inductive.check_ctors_loop inds params levels names iter before result seen shapes = ok (.Ok reflexive, after) →
      ∀ ctor ∈ iter.slice.val.drop iter.i, ∃ i ∈ inds.val, i.d.name = ctor.induct := by
  partial_induct inductive.check_ctors_loop
  intro rec ih iter before seen shapes reflexive after h
  dsimp only at h
  obtain ⟨⟨item, next⟩, step, h⟩ := bind_eq_ok h
  have remaining := slice_next_remaining inductive.Ctor _ _ _ step
  cases item with
  | none => simp [remaining]
  | some ctor =>
    obtain ⟨⟨checked, checker⟩, call, h⟩ := bind_eq_ok h
    cases checked with
    | Err error => simp at h
    | Ok flag =>
      have head := check_ctor_parent call
      rcases flag with ⟨flag, fieldShapes⟩
      cases flag <;> dsimp! only at h
      all_goals
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        have tail := ih _ _ _ _ _ _ h
        dsimp only at remaining
        rw [remaining]
        intro c member
        rcases List.mem_cons.mp member with rfl | member
        · exact head
        · exact tail c member

/-- Successful constructor checking supplies every parent witness needed by the installer metadata certificate. -/
theorem check_ctors_parents {before after ctors inds params levels result names reflexive}
    (h : inductive.check_ctors before ctors inds params levels result names = ok (.Ok reflexive, after)) :
    ∀ ctor ∈ ctors.val, ∃ i ∈ inds.val, i.d.name = ctor.induct := by
  unfold inductive.check_ctors at h
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at h
  simpa using check_ctors_loop_parents inds params levels names result _ _ _ _ _ _ h

/-- Constructor checking records one field-shape list per remaining constructor. -/
theorem check_ctors_loop_shapes_length (inds : Slice inductive.Ind) (params levels names : Slice U32) (result : U32) :
    ∀ iter before seen shapes outcome after,
      inductive.check_ctors_loop inds params levels names iter before result seen shapes = ok (.Ok outcome, after) →
      outcome.2.val.length = shapes.val.length + (iter.slice.val.drop iter.i).length := by
  partial_induct inductive.check_ctors_loop
  intro rec ih iter before seen shapes outcome after h
  dsimp only at h
  obtain ⟨⟨item, next⟩, step, h⟩ := bind_eq_ok h
  have remaining := slice_next_remaining inductive.Ctor _ _ _ step
  cases item with
  | none =>
    cases Result.ok_injective h
    simp [remaining]
  | some ctor =>
    obtain ⟨⟨checked, checker⟩, call, h⟩ := bind_eq_ok h
    cases checked with
    | Err error => simp at h
    | Ok flag =>
      rcases flag with ⟨flag, fieldShapes⟩
      cases flag <;> dsimp! only at h
      all_goals
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨pushed, push, h⟩ := bind_eq_ok h
        have tail := ih _ _ _ _ _ _ h
        dsimp only at remaining
        have pushedVal := Levels.vec_push_val push
        rw [remaining, tail]
        simp only [pushedVal, List.length_append, List.length_cons, List.length_nil]
        omega

/-- Public constructor checking records one field-shape list per constructor. -/
theorem check_ctors_shapes_length {before after ctors inds params levels result names outcome}
    (h : inductive.check_ctors before ctors inds params levels result names = ok (.Ok outcome, after)) :
    outcome.2.val.length = ctors.val.length := by
  unfold inductive.check_ctors at h
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at h
  simpa [alloc.vec.Vec.new] using check_ctors_loop_shapes_length inds params levels names result _ _ _ _ _ _ h

end Kernel.Proof.Inductive
