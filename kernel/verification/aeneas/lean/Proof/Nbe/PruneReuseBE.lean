import Proof.Nbe.PrunedFrameBE
import Proof.Nbe.LevelPrimitives

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint
namespace Kernel.Proof.Nbe
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- Equality of concrete captured slices is equality of their value handles. -/
theorem valueSlice_eq {a b : Slice nbe.V}
    (call : core.slice.cmp.PartialEqSlice.eq nbe.V.Insts.CoreCmpPartialEqV a b = ok true) : a = b := by
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec nbe.V.Insts.CoreCmpPartialEqV a b
    (by intro x y; simp [nbe.V.Insts.CoreCmpPartialEqV, nbe.V.Insts.CoreCmpPartialEqV.eq,
      core.cmp.PartialEq.ne.default, WP.spec_ok])
  rw [call, WP.spec_ok] at hs
  exact hs.mp rfl

/-- Reusing a pruning frame checks its substitution, mask and complete packed capture slice. -/
theorem prune_reuse_matches {envs : alloc.vec.Vec nbe.EnvNode} {frames : alloc.vec.Vec nbe.Frame}
    {values : alloc.vec.Vec nbe.V} {subst : U32} {mask : U64} {count start : Usize} {candidate : nbe.EnvId}
    (call : nbe.Engine.prune.closure.Insts.CoreOpsFunctionFnOnceTupleShared8EnvIdBool.call_once
      (envs, frames, values, subst, mask, count, start) candidate = ok true) :
    ∃ node fr, envs.val[candidate.val]? = some node ∧ frames.val[node.frame.val]? = some fr ∧
      node.subst = subst ∧ fr.mask = mask ∧
      values.val.slice fr.start.val (fr.start.val + count.val) = values.val.drop start.val := by
  unfold nbe.Engine.prune.closure.Insts.CoreOpsFunctionFnOnceTupleShared8EnvIdBool.call_once at call
  obtain ⟨idx, hidx, call⟩ := bind_eq_ok call
  simp only [lift] at hidx
  cases Result.ok_injective hidx
  obtain ⟨node, hnode, call⟩ := bind_eq_ok call
  have hn := vec_index hnode
  rw [U32.cast_Usize_val_eq] at hn
  obtain ⟨idx, hidx, call⟩ := bind_eq_ok call
  simp only [lift] at hidx
  cases Result.ok_injective hidx
  obtain ⟨fr, hframe, call⟩ := bind_eq_ok call
  have hf := vec_index hframe
  rw [U32.cast_Usize_val_eq] at hf
  obtain ⟨old, hold, call⟩ := bind_eq_ok call
  simp only [lift] at hold
  cases Result.ok_injective hold
  split at call
  · rename_i hsubst
    split at call
    · rename_i hmask
      obtain ⟨endPos, hend, call⟩ := bind_eq_ok call
      have he : endPos.val = fr.start.val + count.val := by
        have hs := UScalar.add_equiv (UScalar.cast .Usize fr.start) count
        rw [hend] at hs
        simpa only [U32.cast_Usize_val_eq] using hs.2.1
      obtain ⟨oldSlice, hslice, call⟩ := bind_eq_ok call
      have oldValues : oldSlice.val = values.val.slice fr.start.val (fr.start.val + count.val) := by
        simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at hslice
        split at hslice
        · cases Result.ok_injective hslice
          simp [alloc.vec.Vec.val, U32.cast_Usize_val_eq, he]
        · simp at hslice
      obtain ⟨newSlice, hslice, call⟩ := bind_eq_ok call
      have newValues : newSlice.val = values.val.drop start.val := by
        simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index] at hslice
        split at hslice
        · cases Result.ok_injective hslice
          simp [alloc.vec.Vec.val, Slice.drop]
        · simp at hslice
      have same := congrArg Slice.val (valueSlice_eq call)
      exact ⟨node, fr, hn, hf, hsubst, hmask, oldValues.symm.trans (same.trans newValues)⟩
    · simp at call
  · simp at call

end Kernel.Proof.Nbe
