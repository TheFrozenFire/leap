import Proof.Terms.Spine

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- An immutable argument view exposes the full logical spine, including a full inline buffer. -/
theorem arguments_slice {args slice}
    (wf : Terms.ArgsWF args)
    (h : small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref args = ok slice) :
    slice.val = Terms.argsData args := by
  unfold small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref small_args.Arguments.as_slice at h
  cases args with
  | mk representation =>
    cases representation with
    | Heap values =>
      cases Result.ok_injective h
      rfl
    | Inline data length =>
      dsimp only at h wf ⊢
      split at h
      · rw [Array.index_SliceIndexRangeToUsizeSlice] at h
        unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at h
        split at h
        · cases Result.ok_injective h
          simp [Terms.argsData, List.slice]
        · simp at h
      · rename_i full
        have lengthEq : length.val = 8 := by
          change length.val ≤ 8 at wf
          simp only [small_args.INLINE] at full
          scalar_tac
        rw [Array.index_SliceIndexRangeToUsizeSlice] at h
        unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at h
        split at h
        · cases Result.ok_injective h
          simp [Terms.argsData, List.slice, small_args.INLINE, lengthEq]
        · simp at h

/-- Slicing a successful argument view at a parameter boundary exposes exactly its remaining suffix. -/
theorem argument_suffix {args slice suffix count}
    (wf : Terms.ArgsWF args)
    (view : small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref args = ok slice)
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U32)
      slice {start := count} = ok suffix) :
    suffix.val = (Terms.argsData args).drop count.val := by
  change core.slice.index.SliceIndexRangeFromUsizeSlice.index _ _ = ok suffix at h
  unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index at h
  split at h
  · cases Result.ok_injective h
    simp only [Slice.drop, arguments_slice wf view, Slice.from_val]
  · simp at h

/-- Slicing the parameter prefix of an argument view keeps precisely the corresponding initial arguments. -/
theorem argument_prefix {args slice initial count}
    (wf : Terms.ArgsWF args)
    (view : small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref args = ok slice)
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U32)
      slice {«end» := count} = ok initial) :
    initial.val = (Terms.argsData args).take count.val := by
  change core.slice.index.SliceIndexRangeToUsizeSlice.index _ _ = ok initial at h
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at h
  split at h
  · cases Result.ok_injective h
    simp only [Slice.from_val, List.slice, List.drop_zero, Nat.sub_zero, arguments_slice wf view]
  · simp at h

end Kernel.Proof.Inductive
