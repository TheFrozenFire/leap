module

public import LeapRefinement.Image.Directory
public import SessionTheory.Views

/-!
# Records of a flat image

The record layouts of a flat image's sections, and one decoder per record. Pool references are `(offset, length)`
word pairs into `WORDS`, or `(lo, hi, length)` triples into `BYTES` at byte offset `lo + hi * 2^32`.
- A node is three `u32` words: tag, then operands. With the escape bit `2^31` set in the tag word, its third word
  is zero and its operands are the three words of `NODES_ESC` record at the index in its second word. Tags 0–10
  are bound, free, sort, const (level list in `WORDS`), app, lam, pi, let, proj, a natural literal (little-endian
  bytes) and a string literal (UTF-8 bytes).
- A metadata entry is one `u32` word. Below the escape bit it holds a 30-bit dependency mask and the polymorphic bit
  at bit 30. With the escape bit, its low bits times three index three `u64` words of `META_ESC`: the loose-variable
  bound, the mask (all ones when the bound is at least `2^16 - 1`), and the free-variable field with the
  polymorphic bit at bit 32 and nothing above. The loose-variable bound of an unescaped entry is derived from its
  mask; the wire does not store it.
- A level is three words: tag (zero, param, succ, max, imax) and operands.
- A name is eight words: tag (root, string, number), parent, the component's byte reference and the display
  string's byte reference.
- A declaration is eight words: key, parameter list reference, type, kind tag, flags (unsafe bit 0, partial bit 1,
  nothing above), and its payload reference in `WORDS`: the kind's fields, then from `identityPrefix` on the
  identity suffix.

A decoder is partial: it fails on an index outside its section, an unknown tag, an invalid escape or flag word,
or bytes that are not UTF-8. The correspondence with the kernel's decoder is the agreement lemma's.

This file defines the format that the end statement's external-bytes premise reads (`decode` of
`ideas/kernel-end-statement.md` §4.1 for this format). It is statement text: a change to it is an interface
change and needs both reviewers' signatures.
-/

@[expose] public section

namespace Leap.Image

open Leap.SessionTheory

/-- The byte range of section `id` in a loaded directory. -/
abbrev Directory.lo (d : Directory) (id : Nat) : Nat := (d.rangeOf id).1
abbrev Directory.hi (d : Directory) (id : Nat) : Nat := (d.rangeOf id).2

/-- The `j`-th little-endian word of `width` bytes of section `id`, within the section. -/
def wordAt (b : ByteArray) (d : Directory) (id width j : Nat) : Option Nat :=
  if d.lo id + width * (j + 1) ≤ d.hi id then leNat b (d.lo id + width * j) width else none

def u32At (b : ByteArray) (d : Directory) (id j : Nat) : Option Nat := wordAt b d id 4 j
def u64At (b : ByteArray) (d : Directory) (id j : Nat) : Option Nat := wordAt b d id 8 j

/-- The `u32` words `[start, start + len)` of section `id` (`&image.u32s(id)[start..start + len]`):
`none` when the range leaves the section's words, including an empty range starting past them. -/
def u32Slice (b : ByteArray) (d : Directory) (id start len : Nat) : Option (List Nat) :=
  if start + len ≤ (d.hi id - d.lo id) / 4 then (List.range len).mapM fun k => u32At b d id (start + k)
  else none

/-- Record `i` of `width` words of section `id` (`snapshot.rs::record`). -/
def record (b : ByteArray) (d : Directory) (id width i : Nat) : Option (List Nat) :=
  u32Slice b d id (i * width) width

/-- `snapshot.rs::bytes`: `len` bytes of `BYTES` at the offset `lo | hi << 32`. -/
def poolBytes (b : ByteArray) (d : Directory) (lo hi len : Nat) : Option (List UInt8) :=
  let offset := lo + hi * 2 ^ 32
  if d.lo BYTES + offset + len ≤ d.hi BYTES then bytesAt b (d.lo BYTES + offset) len else none

/-- `snapshot.rs::words`: `len` words of `WORDS` at `offset`. -/
def poolWords (b : ByteArray) (d : Directory) (offset len : Nat) : Option (List Nat) :=
  u32Slice b d WORDS offset len

/-- The little-endian natural number of a byte string (`BigUint::from_bytes_le`). -/
def natOfBytesLE : List UInt8 → Nat
  | [] => 0
  | x :: xs => x.toNat + 256 * natOfBytesLE xs

def utf8 (bs : List UInt8) : Option String := String.fromUTF8? (ByteArray.mk bs.toArray)

/-- Index into a decoded list; out of range is a panic. -/
def idx (xs : List Nat) (i : Nat) : Option Nat := xs[i]?

def escBit : Nat := 2 ^ 31

/-- `decode_node`. -/
def decodeNode (b : ByteArray) (d : Directory) (i : Nat) : Option (NodeView Nat) := do
  let r ← record b d NODES 3 i
  let r0 ← idx r 0
  let r1 ← idx r 1
  let r2 ← idx r 2
  let (tag, a, b', c) ← if r0 / escBit % 2 = 0 then pure (r0, r1, r2, 0) else do
    if r2 ≠ 0 then none
    let e ← record b d NODES_ESC 3 r1
    pure (r0 % escBit, ← idx e 0, ← idx e 1, ← idx e 2)
  match tag with
  | 0 => pure (.bound a)
  | 1 => pure (.free a)
  | 2 => pure (.sort a)
  | 3 => do pure (.const a (← poolWords b d b' c))
  | 4 => pure (.app a b')
  | 5 => pure (.lam a b')
  | 6 => pure (.pi a b')
  | 7 => pure (.letE a b' c)
  | 8 => pure (.proj a b' c)
  | 9 => do pure (.natLit (natOfBytesLE (← poolBytes b d a b' c)))
  | 10 => pure (.strLit (← utf8 (← poolBytes b d a b' c)))
  | _ => none

/-- Term metadata on the wire: loose-variable bound, dependency mask, free-variable field and
polymorphic bit. -/
structure WireMeta where
  loose : Nat
  mask : Nat
  free : Nat
  poly : Bool
  deriving DecidableEq, Repr

/-- `decode_meta`. -/
def decodeMeta (b : ByteArray) (d : Directory) (i : Nat) : Option WireMeta := do
  let w ← u32At b d META i
  if w / escBit % 2 = 0 then
    let mask := w % 2 ^ 30
    pure ⟨Nat.log2 mask + (if mask = 0 then 0 else 1), mask, 0, w / 2 ^ 30 % 2 = 1⟩
  else
    let m ← u64Slice3 (w % escBit * 3)
    let m0 ← idx m 0
    let m1 ← idx m 1
    let m2 ← idx m 2
    if m2 / 2 ^ 33 ≠ 0 then none
    -- `Meta::new` requires the all-variables mask on a long bound.
    if m0 ≥ 2 ^ 16 - 1 ∧ m1 ≠ 2 ^ 64 - 1 then none
    pure ⟨m0, m1, m2 % 2 ^ 32, m2 / 2 ^ 32 ≠ 0⟩
where
  u64Slice3 (start : Nat) : Option (List Nat) :=
    (List.range 3).mapM fun k => u64At b d META_ESC (start + k)

/-- `decode_level`. -/
def decodeLevel (b : ByteArray) (d : Directory) (i : Nat) : Option (LevelView Nat) := do
  let r ← record b d LEVELS 3 i
  match ← idx r 0 with
  | 0 => pure .zero
  | 1 => do pure (.param (← idx r 1))
  | 2 => do pure (.succ (← idx r 1))
  | 3 => do pure (.max (← idx r 1) (← idx r 2))
  | 4 => do pure (.imax (← idx r 1) (← idx r 2))
  | _ => none

/-- `decode_name`. -/
def decodeName (b : ByteArray) (d : Directory) (i : Nat) : Option (KeyView Nat) := do
  let r ← record b d NAMES 8 i
  match ← idx r 0 with
  | 0 => pure .root
  | 1 => do pure (.str (← idx r 1) (← utf8 (← poolBytes b d (← idx r 2) (← idx r 3) (← idx r 4))))
  | 2 => do pure (.num (← idx r 1) (natOfBytesLE (← poolBytes b d (← idx r 2) (← idx r 3) (← idx r 4))))
  | _ => none

/-- `decode_display`. -/
def decodeDisplay (b : ByteArray) (d : Directory) (i : Nat) : Option String := do
  let r ← record b d NAMES 8 i
  utf8 (← poolBytes b d (← idx r 5) (← idx r 6) (← idx r 7))

/-- The kind payload of a declaration record. -/
def decodeKind (b : ByteArray) (d : Directory) (tag : Nat) (p : List Nat) :
    Option (KindView Nat) :=
  match tag with
  | 0 => pure .axiomRow
  | 1 => do
    let hints ← match ← idx p 1 with
      | 0 => pure Metalean.Export.Hints.opaque
      | 1 => pure .abbrev
      | 2 => do pure (.regular (← idx p 2))
      | _ => none
    pure (.definition (← idx p 0) hints)
  | 2 => pure .opaqueRow
  | 3 => do
    let np ← idx p 0
    let ni ← idx p 1
    let recursive ← idx p 2
    let reflexive ← idx p 7
    let nested ← idx p 8
    let ctors ← poolWords b d (← idx p 3) (← idx p 4)
    let all ← poolWords b d (← idx p 5) (← idx p 6)
    pure (.former np ni ctors (recursive ≠ 0) (reflexive ≠ 0) nested all (← idx p 9) (← idx p 10))
  | 4 => do pure (.ctor (← idx p 0) (← idx p 1) (← idx p 2))
  | 5 => do
    let n ← idx p 7
    let offset ← idx p 6
    -- `checked_mul` of the rule count by three.
    if n * 3 ≥ 2 ^ 32 then none
    let ws ← poolWords b d offset (n * 3)
    let rules ← (List.range n).mapM fun k => do
      pure (⟨← idx ws (3 * k), ← idx ws (3 * k + 1), ← idx ws (3 * k + 2)⟩ : RuleView Nat)
    pure (.recursor (← idx p 0) (← idx p 1) (← idx p 2) (← idx p 3) rules ((← idx p 4) ≠ 0)
      (← idx p 5))
  | 6 => do pure (.quotient (← utf8 (← poolBytes b d (← idx p 0) (← idx p 1) (← idx p 2))))
  | _ => none

/-- The identity suffix of a declaration record. -/
def decodeIdentity (b : ByteArray) (d : Directory) (q : List Nat) :
    Option (Option (IdentityView Nat)) := do
  match ← idx q 0 with
  | 0 => pure none
  | 1 => do pure (some (.body (← idx q 1) false))
  | 2 => do pure (some (.body (← idx q 1) true))
  | 5 => do
    let ws ← (List.range 4).mapM fun k => idx q (k + 1)
    -- The four words form a 128-bit value, the first word most significant.
    pure (some (.theoremHash (ws.foldl (fun f w => (f * 2 ^ 32 + w) % 2 ^ 128) 0)))
  | 3 => do
    let np ← idx q 1
    let ni ← idx q 2
    let nested ← idx q 3
    let recursive ← idx q 4
    let reflexive ← idx q 5
    let ctors ← poolWords b d (← idx q 6) (← idx q 7)
    let all ← poolWords b d (← idx q 8) (← idx q 9)
    pure (some (.former np ni ctors all nested (recursive ≠ 0) (reflexive ≠ 0) ((← idx q 10) ≠ 0)))
  | 4 => do pure (some (.ctor (← idx q 1) (← idx q 2) (← idx q 3) ((← idx q 4) ≠ 0)))
  | _ => none

/-- Where the identity suffix starts in the payload of each kind: after the eight recursor fields for tag 5. An
unknown kind tag has already failed in `decodeKind`. -/
def identityPrefix : Nat → Nat
  | 0 | 2 => 0
  | 1 | 4 | 6 => 3
  | 3 => 11
  | 5 => 8
  | _ => 8

/-- `decode_decl_entry`: the declaration's key and its row. -/
def decodeDecl (b : ByteArray) (d : Directory) (i : Nat) : Option (Nat × RowView Nat) := do
  let r ← record b d DECLS 8 i
  let p ← poolWords b d (← idx r 6) (← idx r 7)
  let tag ← idx r 4
  let kind ← decodeKind b d tag p
  let pre := identityPrefix tag
  if pre > p.length then none
  let identity ← decodeIdentity b d (p.drop pre)
  let flags ← idx r 5
  if flags / 4 ≠ 0 then none
  let name ← idx r 0
  let params ← poolWords b d (← idx r 1) (← idx r 2)
  let ty ← idx r 3
  let row : RowView Nat :=
    { name := name, params := params, ty := ty, kind := kind,
      unsafeFlag := decide (flags % 2 = 1), partialFlag := decide (flags / 2 % 2 = 1),
      identity := identity }
  pure (name, row)

end Leap.Image
