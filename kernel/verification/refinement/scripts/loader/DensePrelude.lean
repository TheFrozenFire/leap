local macro "dense_range" : tactic => `(tactic|
  (simp only [Kernel.storage.packed.DenseIndex.as_slice, Kernel.flat.Data.bytes, flat.mapped_bytes,
     *, bind_ok, core.ops.range.Range.Insts.CoreCloneClone.clone, lift]
   simp [core.slice.index.SliceIndexRangeUsizeSlice.index, Slice.subslice, bytemuck.cast_slice, bytesToU32,
     decode, bounded, show 4 ≤ Usize.max by scalar_tac, show 2 ≤ Usize.max by scalar_tac,
     List.range_succ, List.mapM, List.mapM.loop]
   all_goals first | rfl | scalar_tac))
