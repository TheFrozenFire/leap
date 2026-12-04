module
public import Aeneas
@[expose] public section
open Aeneas.Std

/-- The native-endian u32 view of an image section. Misaligned or ragged
sections have no word view. The image format fixes the writer's byte order. -/
structure storage.packed.DenseIndex where
  words : Option (Slice U32)

/-- The owner table carries its validated word range. Dense slots are
one-based record offsets, independent of declaration and module identities. -/
structure storage.packed.MappedOwnerBase where
  declIndex : storage.packed.DenseIndex
  ownerWords : Slice U32
  count : Usize
  wordCount : ownerWords.val.length = 2 * count.val

/-- Byte ranges of the four physical tables, excluding their count prefixes. -/
structure storage.packed.MappedArtifactRows where
  bytes : List U8
  bytesLen : bytes.length ≤ Usize.max
  names : Nat × Nat
  levels : Nat × Nat
  terms : Nat × Nat
  declarations : Nat × Nat
  nameBound : Usize
  levelBound : Usize
  termBound : Usize
