module
public import Aeneas
@[expose] public section
open Aeneas.Std

/-- The owner table carries its validated word range. Dense slots are
one-based record offsets, independent of declaration and module identities. -/
structure storage.packed.MappedOwnerBase where
  readDeclIndex : Unit → Result (Slice U32)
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
