module
public import KernelModel.PackedTypes
@[expose] public section
open Aeneas Aeneas.Std Result

/-! Models of the validated owner range and packed artifact tables in `storage/packed.rs`. -/

namespace storage.packed

def wordBytes (n : Nat) : List U8 :=
  [0, 1, 2, 3].map fun i =>
    U8.ofNatCore ((n / 256 ^ i) % 256) (by apply Nat.mod_lt; decide)

def readWord (bytes : List U8) : U32 :=
  let n := (bytes.take 4).foldr (fun b acc => b.val + 256 * acc) 0
  U32.ofNatCore (n % 2 ^ 32) (by apply Nat.mod_lt; decide)

end storage.packed

def storage.packed.MappedOwnerBase.get (base : storage.packed.MappedOwnerBase) (key : U32) :
    Result (Option (U32 × U32)) := do
  let slots ← base.readDeclIndex ()
  let result : Option (U32 × U32) := do
    let slot ← slots.val[key.val]?
    guard (slot.val != 0 && slot.val - 1 < base.count.val)
    let off := (slot.val - 1) * 2
    let owner ← base.ownerWords.val[off]?
    let row ← base.ownerWords.val[off + 1]?
    pure (owner, row)
  ok result

namespace storage.packed.MappedArtifactRows

/-- Rust checks the row index against the range width before indexing the backing. -/
def row (rows : storage.packed.MappedArtifactRows) (range : Nat × Nat)
    (width : Nat) (i : Usize) : Result (Option (List U8)) := do
  if i.val ≥ (range.2 - range.1) / width then ok none
  else
    let start := range.1 + i.val * width
    if start + width > rows.bytes.length then fail .panic
    else ok (some ((rows.bytes.drop start).take width))

theorem row_length {rows : storage.packed.MappedArtifactRows} {range : Nat × Nat}
    {width : Nat} {i : Usize} {bs : List U8} (h : row rows range width i = ok (some bs)) :
    bs.length = width := by
  unfold row at h
  split at h
  · simp at h
  · dsimp only at h
    split at h
    · simp at h
    · have eq := Result.ok_injective h
      cases eq
      rw [List.length_take, List.length_drop]
      omega

def boundedId (id : U32) (bound : Usize) : Option U32 :=
  if id.val < bound.val then some id else none

end storage.packed.MappedArtifactRows

def storage.packed.MappedArtifactRows.name (rows : storage.packed.MappedArtifactRows) (i : Usize) : Result (Option U32) := do
  let bs ← row rows rows.names 4 i
  ok (bs.bind fun r => boundedId (readWord r) rows.nameBound)

namespace storage.packed.MappedArtifactRows

def level (rows : storage.packed.MappedArtifactRows) (i : Usize) : Result (Option (U32 × Bool)) := do
  let bs ← row rows rows.levels 5 i
  let result : Option (U32 × Bool) := do
    let r ← bs
    let id ← boundedId (readWord r) rows.levelBound
    let flag ← r[4]?
    guard (flag.val ≤ 1)
    pure (id, flag.val == 1)
  ok result

def term (rows : storage.packed.MappedArtifactRows) (i : Usize) : Result (Option U32) := do
  let bs ← row rows rows.terms 4 i
  ok (bs.bind fun r => boundedId (readWord r) rows.termBound)

def declaration (rows : storage.packed.MappedArtifactRows) (i : Usize) : Result (Option U32) := do
  let bs ← row rows rows.declarations 44 i
  ok (bs.map readWord)

def address (rows : storage.packed.MappedArtifactRows) (i : Usize) :
    Result (Option (Array U8 32#usize × U32)) := do
  let bs ← row rows rows.declarations 44 i
  match bs with
  | none => ok none
  | some r =>
    let digest := (r.drop 8).take 32
    if h : digest.length = (32#usize).val then
      ok (some (Array.from digest h, readWord (r.drop 40)))
    else fail .panic

/-- The serialized view includes all count words, display names and raw IDs. -/
def encoded_tables (rows : storage.packed.MappedArtifactRows) : Result (Slice U8) := do
  let start := rows.names.1 - 4
  let stop := rows.declarations.2
  if rows.names.1 < 4 || start > stop || stop > rows.bytes.length then fail .panic
  else
    let tableBytes := (rows.bytes.drop start).take (stop - start)
    ok (Slice.from tableBytes (by
      simp only [tableBytes, List.length_take, List.length_drop]
      have := rows.bytesLen
      omega))

theorem encodedRows_length {α : Type} (rows : List α) (encode : α → List U8)
    (width : Nat) (hw : ∀ x, (encode x).length = width) :
    (rows.flatMap encode).length = width * rows.length := by
  induction rows with
  | nil => simp
  | cons x xs ih => simp [hw, ih, Nat.mul_succ, Nat.add_comm]

def from_owned (names levels : Slice U32) (parameters : Slice Bool)
    (terms declarations displays : Slice U32) (addresses : Slice (Array U8 32#usize × U32))
    (nameBound levelBound termBound : Usize) : Result storage.packed.MappedArtifactRows :=
  let n := names.val.length
  let l := levels.val.length
  let t := terms.val.length
  let d := declarations.val.length
  let nameEnd := 4 + 4 * n
  let levelEnd := nameEnd + 4 + 5 * l
  let termEnd := levelEnd + 4 + 4 * t
  let declEnd := termEnd + 4 + 44 * d
  if l != parameters.val.length || d != displays.val.length || d != addresses.val.length ||
      max (max n l) (max t d) > U32.max then fail .panic
  else if capacity : declEnd ≤ Usize.max / 2 then
    let nameData := names.val.flatMap fun id => wordBytes id.val
    let levelData := (levels.val.zip parameters.val).flatMap fun (id, param) =>
      wordBytes id.val ++ [if param then 1#u8 else 0#u8]
    let termData := terms.val.flatMap fun id => wordBytes id.val
    let declData := ((declarations.val.zip displays.val).zip addresses.val).flatMap
      fun ((id, display), (digest, member)) =>
        wordBytes id.val ++ wordBytes display.val ++ digest.val ++ wordBytes member.val
    let bytes := wordBytes n ++ nameData ++ wordBytes l ++ levelData ++ wordBytes t ++ termData ++
      wordBytes d ++ declData
    have nameLen : nameData.length = 4 * n := encodedRows_length _ _ 4 (by intros; rfl)
    have termLen : termData.length = 4 * t := encodedRows_length _ _ 4 (by intros; rfl)
    have levelLen : levelData.length = 5 * (levels.val.zip parameters.val).length :=
      encodedRows_length _ _ 5 (by intros; rfl)
    have declLen : declData.length = 44 * ((declarations.val.zip displays.val).zip addresses.val).length :=
      encodedRows_length _ _ 44 (by
        rintro ⟨⟨id, display⟩, digest, member⟩
        simp [wordBytes, digest.property])
    ok {
      bytes
      bytesLen := by
        simp only [bytes, List.length_append, nameLen, termLen, levelLen, declLen, List.length_zip]
        simp only [wordBytes, List.length_map, List.length_cons, List.length_nil]
        dsimp only [declEnd, termEnd, levelEnd, nameEnd, n, l, t, d] at *
        omega
      names := (4, nameEnd), levels := (nameEnd + 4, levelEnd)
      terms := (levelEnd + 4, termEnd), declarations := (termEnd + 4, declEnd)
      nameBound, levelBound, termBound
    }
  else fail .panic

end storage.packed.MappedArtifactRows
