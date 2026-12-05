module

public import LeapRefinement.Image.Records

/-!
# Lookups on a flat image

The three-valued result of a lazy lookup, the page a record access forces, and the independent
declaration lookup through the dense declaration index (`storage.rs::Map::get_base`, the
`MappedDense` branch, over `Pages::get`).
-/

@[expose] public section

namespace Leap.Image

open Leap.SessionTheory

/-- The outcome of a lookup: a value, absence, or no return (a panic on malformed data). -/
inductive Readback (α : Type) where
  | present (value : α)
  | absent
  | nonreturn
  deriving DecidableEq, Repr

/-- Records per decoded page (`packed.rs::PAGE`). -/
def pageSize : Nat := 64

/-- `Pages::get i` over a sequence of `len` records: decoding the record's whole page, which fails
if any record of that page is malformed. Outside the sequence it is a panic. -/
def pageGet {α : Type} (decode : Nat → Option α) (len i : Nat) : Option α :=
  if i < len then
    let lo := i / pageSize * pageSize
    if (List.range (min len (lo + pageSize) - lo)).all fun k => (decode (lo + k)).isSome then
      decode i
    else none
  else none

/-- The declaration at numeric key `k` of the image's base: the dense index slot, then the
indicated one-based row, whose stored key must be `k`. -/
def baseDecl (b : ByteArray) (d : Directory) (k : Nat) : Readback (RowView Nat) :=
  if k < d.countOf DECL_INDEX then
    match u32At b d DECL_INDEX k with
    | none => .nonreturn
    | some 0 => .absent
    | some (id + 1) =>
      match pageGet (decodeDecl b d) (d.countOf DECLS) id with
      | none => .nonreturn
      | some (k', row) => if k' = k then .present row else .absent
  else .absent

end Leap.Image
