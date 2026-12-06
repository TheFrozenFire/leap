module
public import Kernel.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

/-- Moving the Arc into the loader's backing wrapper preserves its identity without reading it. -/
axiom flat.packBacking (backing : alloc.sync.Arc (Dyn (fun t => core.convert.AsRef t (Slice U8)))) :
    flat.Mapped

noncomputable def flat.Image.load
    (backing : alloc.sync.Arc (Dyn (fun t => core.convert.AsRef t (Slice U8))))
    (source : U64 × U64) : Result (core.result.Result (alloc.sync.Arc Kernel.flat.Image) core.io.error.Error) :=
  Kernel.flat.Image.from_mapped (flat.packBacking backing) source

namespace storage.packed

/-- The selected owner range is validated by OwnerMap::from_mapped before its base is installed.
This checks the size multiplication, the slice bounds and the alignment checked by cast_slice. -/
noncomputable def MappedOwnerBase.ofByteRange (idx : Kernel.storage.packed.DenseIndex) (bytes : Slice U8) (addressModFour : Fin 4)
    (start stop count : Usize) : Result MappedOwnerBase :=
  if h : 8 * count.val ≤ Usize.max ∧ start.val ≤ stop.val ∧ stop.val ≤ bytes.val.length ∧
      stop.val - start.val = 8 * count.val ∧ (addressModFour.val + start.val) % 4 = 0 then
    let words := (List.range (2 * count.val)).map fun i =>
      readWord ((bytes.val.drop (start.val + 4 * i)).take 4)
    have hlen : words.length = 2 * count.val := by simp [words]
    let selected := Slice.from words (by rw [hlen]; omega)
    ok ⟨fun _ => Kernel.storage.packed.DenseIndex.as_slice idx, selected, count, by simpa [selected] using hlen⟩
  else fail .panic

/-- A base from the checked owner range reads exactly the index passed to its constructor. -/
theorem MappedOwnerBase.readDeclIndex_ofByteRange
    {idx : Kernel.storage.packed.DenseIndex} {bytes : Slice U8} {addressModFour : Fin 4}
    {start stop count : Usize} {base : MappedOwnerBase}
    (h : MappedOwnerBase.ofByteRange idx bytes addressModFour start stop count = ok base) :
    base.readDeclIndex () = Kernel.storage.packed.DenseIndex.as_slice idx := by
  unfold MappedOwnerBase.ofByteRange at h
  split at h
  · obtain rfl := Result.ok_injective h
    rfl
  · simp at h

end storage.packed
