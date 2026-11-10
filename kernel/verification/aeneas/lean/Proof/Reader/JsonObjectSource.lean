import Proof.Reader.JsonSoundness
import Proof.Reader.JsonMembers

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- A lookup in a nonobject has no member. -/
theorem get_nonobject_none {value source key child}
    (reading : JsonValueReads value source)
    (nonobject : ∀ fields, source ≠ .object fields)
    (called : json.Value.get value key = ok child) : child = none := by
  have notObject : ∀ first len, json.Value.item value ≠ ok (.Object first len) := by
    intro first len objectAt
    cases reading with
    | object item count children => exact (nonobject _ rfl).elim
    | null item | number item _ _ | array item _ _ => rw [item] at objectAt; cases Result.ok_injective objectAt
    | bool item => rw [as_bool_item item] at objectAt; cases Result.ok_injective objectAt
    | string item _ =>
      obtain ⟨_, _, _, stored⟩ := as_str_item item
      rw [stored] at objectAt
      cases Result.ok_injective objectAt
  unfold json.Value.get json.Value.members at called
  simp only [Aeneas.Std.bind_assoc] at called
  obtain ⟨item, itemCall, called⟩ := bind_eq_ok called
  cases item <;> try exact (notObject _ _ itemCall).elim
  all_goals
    simp only [Aeneas.Std.bind_assoc] at called
    obtain ⟨width, multiplied, called⟩ := bind_eq_ok called
    change UScalar.mul 2#usize 0#usize = ok width at multiplied
    have widthFacts := UScalar.mul_equiv 2#usize 0#usize
    rw [multiplied] at widthFacts
    simp only [Result.match.ok] at widthFacts
    have widthZero : width = 0#usize := UScalar.eq_of_val_eq (by simpa using widthFacts.2.1)
    subst width
    obtain ⟨stop, added, called⟩ := bind_eq_ok called
    have stopFacts := UScalar.add_equiv 0#usize 0#usize
    rw [added] at stopFacts
    simp only [Result.match.ok] at stopFacts
    have stopZero : stop = 0#usize := UScalar.eq_of_val_eq (by simpa using stopFacts.2.1)
    subst stop
    obtain ⟨slice, sliced, called⟩ := bind_eq_ok called
    have empty : slice.val = [] := by
      simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at sliced
      split at sliced
      · cases Result.ok_injective sliced
        simp [Slice.from_val]
      · simp at sliced
    obtain ⟨chunks, chunked, called⟩ := bind_eq_ok called
    have chunksEmpty : chunks.chunks = [] := by
      unfold core.slice.Slice.chunks_exact at chunked
      split at chunked
      · cases Result.ok_injective chunked
        simp [empty, List.toChunksExact]
      · simp at chunked
    simp only [core.iter.traits.iterator.Iterator.map.default, bind_ok,
      core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.find] at called
    rw [StdModel.find] at called
    simp only [StdModel.mapIterator, StdModel.mapNext,
      core.iter.traits.iterator.IteratorChunksExact,
      core.slice.iter.IteratorChunksExact.next, chunksEmpty,
      bind_ok, core.option.Option.map] at called
    repeat' first
      | dsimp! (config := {zeta := true, iota := true, proj := true}) only at called
      | simp only [bind_ok, bind_tc_ok, core.option.Option.map] at called
    change ok none = ok child at called
    exact (Result.ok_injective called).symm

/-- A present member identifies the complete mathematical object. -/
theorem get_some_object {value source key child}
    (reading : JsonValueReads value source)
    (called : json.Value.get value key = ok (some child)) : ∃ fields, source = .object fields := by
  cases source with
  | object fields => exact ⟨fields, rfl⟩
  | _ => have impossible := get_nonobject_none reading (by intros; simp) called; cases impossible

end
end Kernel.Proof.Reader
