module

public import LeapRefinement.Image.Records

/-!
# The bootstrap registry of an image

The structural reading of the `BOOTSTRAP` section with its own cursor (`artifact/wire.rs`
`Reader`, the layout of `artifact/io/bootstrap.rs`): magic and toolchain, the section identities,
zero padding to a word, the name-ordered `(ordinal, row)` owner table, then per module its name,
direct imports, the byte ranges of its three packed tables and its 44-byte declaration rows, and
nothing after. The loader's checks against the expected sections, the declaration index and the
owner table are separate predicates on this projection.

This file defines the format that the end statement's external-bytes premise reads (`decode` of
`ideas/kernel-end-statement.md` §4.1 for this format). It is statement text: a change to it is an interface
change and needs both reviewers' signatures.
-/

@[expose] public section

namespace Leap.Image

/-- `b"leap-stock-bootstrp2"`. -/
def bootMagic : List UInt8 :=
  [0x6c, 0x65, 0x61, 0x70, 0x2d, 0x73, 0x74, 0x6f, 0x63, 0x6b, 0x2d, 0x62, 0x6f, 0x6f, 0x74, 0x73,
    0x74, 0x72, 0x70, 0x32]

/-- A cursor over the bootstrap bytes: the remaining suffix. -/
abbrev Cursor := StateT (List UInt8) Option

def take (n : Nat) : Cursor (List UInt8) := fun rest =>
  if n ≤ rest.length then some (rest.take n, rest.drop n) else none

def u32LE (bs : List UInt8) : Nat := natOfBytesLE bs

def readU32 : Cursor Nat := do pure (u32LE (← take 4))

def readByte : Cursor Nat := do
  let bs ← take 1
  match bs with
  | [b] => pure b.toNat
  | _ => failure

/-- `Reader::count`: a `u32` count bounded by the remaining bytes over a minimum width. -/
def readCount (minWidth : Nat) : Cursor Nat := do
  let n ← readU32
  let rest ← get
  if n > rest.length / minWidth then failure
  pure n

def readText : Cursor String := do
  let len ← readCount 1
  match utf8 (← take len) with
  | some s => pure s
  | none => failure

def remaining : Cursor Nat := do pure (← get).length

/-- One module's identity in the registry. -/
structure BootIdentity where
  module : Nat
  digest : List UInt8
  provenance : Nat
  deriving DecidableEq, Repr

/-- A declaration row of a module: its name and display handles and the packed remainder. -/
structure BootRow where
  name : Nat
  display : Nat
  rest : List UInt8
  deriving DecidableEq, Repr

/-- A module of the registry: its name, direct imports, the byte ranges of its name, level and
term tables within the section, and its declaration rows. -/
structure BootModule where
  name : String
  direct : List Nat
  names : Nat × Nat
  levels : Nat × Nat
  terms : Nat × Nat
  rows : List BootRow
  deriving DecidableEq, Repr

/-- The registry of a bootstrap image. -/
structure RegistryProjection where
  toolchain : List UInt8
  identities : List BootIdentity
  owners : List (Nat × Nat)
  modules : List BootModule
  deriving DecidableEq, Repr

def readIdentity : Cursor BootIdentity := do
  let module ← readU32
  let digest ← take 32
  let provenance ← readByte
  if provenance > 2 then failure
  pure ⟨module, digest, provenance⟩

/-- `table_range`: a counted table of `width`-byte records, as a byte range of the section. -/
def readTable (length width : Nat) : Cursor (Nat × Nat) := do
  let n ← readCount width
  let start := length - (← remaining)
  let bs ← take (n * width)
  pure (start, start + bs.length)

/-- `read_id`: a handle below `bound`. -/
def readId (bound : Nat) : Cursor Nat := do
  let id ← readU32
  if id ≥ bound then failure
  pure id

def readRow (nameBound : Nat) : Cursor BootRow := do
  let name ← readId nameBound
  let display ← readId nameBound
  let rest ← take 36
  pure ⟨name, display, rest⟩

def readModule (length nameBound : Nat) : Cursor BootModule := do
  let name ← readText
  let k ← readCount 4
  let direct ← (List.range k).mapM fun _ => readU32
  let names ← readTable length 4
  let levels ← readTable length 5
  let terms ← readTable length 4
  let n ← readCount 44
  let rows ← (List.range n).mapM fun _ => readRow nameBound
  pure ⟨name, direct, names, levels, terms, rows⟩

/-- The registry of a bootstrap section `bs` of an image with `declCount` declarations and
`nameBound` names. -/
def decodeRegistry (bs : List UInt8) (declCount nameBound : Nat) : Option RegistryProjection :=
  (go.run bs).bind fun (r, rest) => if rest = [] then some r else none
where
  go : Cursor RegistryProjection := do
    let mg ← take bootMagic.length
    if mg ≠ bootMagic then failure
    let toolchain ← take 32
    let count ← readCount 37
    let identities ← (List.range count).mapM fun _ => readIdentity
    let pad := (4 - (bs.length - (← remaining)) % 4) % 4
    let zeros ← take pad
    if zeros.any (· ≠ 0) then failure
    let n ← readCount 8
    if n ≠ declCount then failure
    let owners ← (List.range n).mapM fun _ => do
      let o ← readU32
      let r ← readU32
      pure (o, r)
    let modules ← identities.mapM fun _ => readModule bs.length nameBound
    pure ⟨toolchain, identities, owners, modules⟩

end Leap.Image
