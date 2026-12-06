private def wordsData : Kernel.flat.Data :=
  .U32 (alloc.sync.Arc.new (alloc.vec.Vec.from [0#u32, 1#u32, 2#u32] (by scalar_tac)))

private def raggedData : Kernel.flat.Data :=
  .Bytes (alloc.sync.Arc.new (alloc.vec.Vec.from [1#u8, 0#u8, 0#u8] (by scalar_tac)))

private def oneSection (d : Kernel.flat.Data) : Kernel.flat.Image :=
  ⟨0#usize, alloc.vec.Vec.from [d] (by scalar_tac)⟩

private theorem wordsSection : Kernel.flat.Image.section (oneSection wordsData) 1#usize = ok wordsData := by
  have hs : 1 ≤ Usize.size := by scalar_tac
  have hz : 1 + (Usize.size - 1) = Usize.size := by omega
  simp [hz, Slice.index_usize, alloc.vec.Vec.from, alloc.sync.Arc.clone, Kernel.flat.Image.section,
    oneSection, lift, alloc.vec.Vec.index, flat.Data.Insts.CoreCloneClone.clone, wordsData]

private theorem raggedSection : Kernel.flat.Image.section (oneSection raggedData) 1#usize = ok raggedData := by
  have hs : 1 ≤ Usize.size := by scalar_tac
  have hz : 1 + (Usize.size - 1) = Usize.size := by omega
  simp [hz, Slice.index_usize, alloc.vec.Vec.from, alloc.sync.Arc.clone, Kernel.flat.Image.section,
    oneSection, lift, alloc.vec.Vec.index, flat.Data.Insts.CoreCloneClone.clone, raggedData]

private def plainWords := Slice.from [0#u32, 1#u32, 2#u32] (by scalar_tac)

private theorem readRagged : Kernel.storage.packed.DenseIndex.as_slice raggedData = fail Error.panic := by
  simp [Kernel.storage.packed.DenseIndex.as_slice, raggedData, Kernel.flat.Data.bytes,
    lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, alloc.vec.Vec.deref,
    bytemuck.cast_slice, bytesToU32, decode]

private theorem readWords : Kernel.storage.packed.DenseIndex.as_slice wordsData = ok plainWords := by
  simp [Kernel.storage.packed.DenseIndex.as_slice, wordsData, Kernel.flat.Data.bytes,
    lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, alloc.vec.Vec.as_slice, bytemuck.cast_slice,
    u32ToBytes, bytesToU32, alloc.vec.Vec.from, show 12 ≤ Usize.max by scalar_tac,
    show 3 ≤ Usize.max by scalar_tac, encode, decode, bounded, List.range_succ, List.mapM,
    List.mapM.loop, core.num.U32.to_le_bytes, BitVec.toLEBytes, plainWords]
  all_goals rfl

private def ownerRange := Slice.from [53#u8, 0#u8, 0#u8, 0#u8, 19#u8, 0#u8, 0#u8, 0#u8] (by scalar_tac)

private noncomputable def ownerBase (data : Kernel.flat.Data) (stop : Usize) :
    Result _root_.storage.packed.MappedOwnerBase := do
  let idx ← Kernel.storage.packed.DenseIndex.new (oneSection data) 1#usize
  _root_.storage.packed.MappedOwnerBase.ofByteRange idx ownerRange 0 0#usize stop 1#usize

private def seededOwners (base : _root_.storage.packed.MappedOwnerBase) : Kernel.storage.packed.OwnerMap :=
  ⟨some (alloc.sync.Arc.new base), ⟨⟨[(42#u32, (7#u32, 9#u32))], by decide⟩, by scalar_tac⟩, 1#usize, none⟩

local macro "owner_case" : tactic => `(tactic|
  (have hb : 8 ≤ Usize.max := by scalar_tac
   simp only [ownerBase, Kernel.storage.packed.DenseIndex.new, wordsSection, raggedSection, bind_ok]
   simp [storage.packed.MappedOwnerBase.ofByteRange, ownerRange, hb, storage.packed.MappedOwnerBase.get,
     Kernel.storage.packed.OwnerMap.lookup_entry, seededOwners, readWords, readRagged,
     std.collections.hash.map.HashMap.get, KernelModel.FiniteMap.search, alloc.sync.Arc.new,
     alloc.sync.Arc.deref, core.option.Option.as_ref, core.borrow.Borrow.Blanket.borrow, plainWords, lift]
   all_goals first | rfl | exact ⟨rfl, rfl⟩))

local macro "dense_range" : tactic => `(tactic|
  (simp only [Kernel.storage.packed.DenseIndex.as_slice, Kernel.flat.Data.bytes, flat.mapped_bytes,
     *, bind_ok, core.ops.range.Range.Insts.CoreCloneClone.clone, lift]
   simp [core.slice.index.SliceIndexRangeUsizeSlice.index, Slice.subslice, bytemuck.cast_slice, bytesToU32,
     decode, bounded, show 4 ≤ Usize.max by scalar_tac, show 2 ≤ Usize.max by scalar_tac,
     List.range_succ, List.mapM, List.mapM.loop]
   all_goals first | rfl | scalar_tac))
