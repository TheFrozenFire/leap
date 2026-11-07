import Proof.Native.FixedMapSnapshots
import Proof.Reader.DeclarationCapture

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Native

noncomputable section

/-- The exact finite contents update for a loader package. Every member maps
to the same complete package vector, in the generated iterator's order. -/
def groupUpdates (before : Model.FiniteMap U32 (alloc.vec.Vec U32))
    (keys : List U32) (members : alloc.vec.Vec U32) : Model.FiniteMap U32 (alloc.vec.Vec U32) :=
  keys.foldl (fun group key => group.put key members) before

private theorem group_iterator_remaining {iter next : core.slice.iter.Iter U32} {item}
    (h : core.slice.iter.IteratorSliceIter.next iter = ok (item, next)) :
    match item with
    | none => iter.slice.val.drop iter.i = []
    | some key => iter.slice.val.drop iter.i = key :: next.slice.val.drop next.i := by
  by_cases hi : iter.i < iter.slice.len
  · simp only [core.slice.iter.IteratorSliceIter.next, hi, ↓reduceDIte] at h
    cases Result.ok_injective h
    exact List.drop_eq_getElem_cons hi
  · simp only [core.slice.iter.IteratorSliceIter.next, hi, ↓reduceDIte] at h
    cases Result.ok_injective h
    exact List.drop_eq_nil_iff.mpr (by simpa using hi)

/-- A successful generated group loop implements the complete finite update,
independently of capacity and hash allocation choices. No private binding is
omitted from the statement. -/
theorem reference_group_loop_contents (members : alloc.vec.Vec U32) :
    ∀ iter before after, native.Reference.record_loop3 iter before members = ok after →
      after.contents = groupUpdates before.contents (iter.slice.val.drop iter.i) members := by
  partial_induct native.Reference.record_loop3
  intro loop ih iter before after h
  dsimp only at h
  obtain ⟨⟨item, next⟩, hn, h⟩ := bind_eq_ok h
  have hr := group_iterator_remaining hn
  cases item with
  | none =>
    cases Result.ok_injective h
    rw [hr]
    rfl
  | some key =>
    obtain ⟨copy, hc, h⟩ := bind_eq_ok h
    have he := Reader.vec_clone_result (clone := core.clone.CloneU32) (fun _ => rfl) hc
    subst copy
    obtain ⟨⟨old, updated⟩, hu, h⟩ := bind_eq_ok h
    rw [ih next updated after h, Terms.map_insert_contents Terms.u32_eq_spec hu, hr]
    rfl

/-- The complete update changes precisely the package members. Overwriting a
member retains the current package vector; every other group is unchanged. -/
theorem groupUpdates_lookup (before : Model.FiniteMap U32 (alloc.vec.Vec U32))
    (keys : List U32) (members : alloc.vec.Vec U32) (key : U32) :
    (groupUpdates before keys members).lookup key =
      if key ∈ keys then some members else before.lookup key := by
  classical
  induction keys generalizing before with
  | nil => simp [groupUpdates]
  | cons head tail ih =>
    change (groupUpdates (before.put head members) tail members).lookup key = _
    rw [ih]
    by_cases ht : key ∈ tail
    · simp [ht]
    · by_cases he : key = head
      · subst key; simp [ht]
      · simp [ht, he, Model.FiniteMap.lookup_put_other before head key members he]

/-- All iterated members have the entire package in the returned private map. -/
theorem reference_group_loop_member {members : alloc.vec.Vec U32} {iter before after key}
    (h : native.Reference.record_loop3 iter before members = ok after)
    (hk : key ∈ iter.slice.val.drop iter.i) : after.contents.lookup key = some members := by
  rw [reference_group_loop_contents members _ _ _ h, groupUpdates_lookup, ite_eq_left hk]

/-- Group entries outside this package survive its successful generated loop. -/
theorem reference_group_loop_other {members : alloc.vec.Vec U32} {iter before after key}
    (h : native.Reference.record_loop3 iter before members = ok after)
    (hk : key ∉ iter.slice.val.drop iter.i) : after.contents.lookup key = before.contents.lookup key := by
  rw [reference_group_loop_contents members _ _ _ h, groupUpdates_lookup, ite_eq_right hk]

end
end Kernel.Proof.Native
