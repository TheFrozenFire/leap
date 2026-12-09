import Layered.Check.WriterDecodes

/-!
# Bootstrap Registry Decomposition for Row 16 (`EncodeBootstrapRegistrySpec`)

Decomposes `EncodeBootstrapRegistrySpec` (`Layered.Check.WriterDecodes`) along the layout
`encode_bootstrap_registry` (`artifact/io/bootstrap.rs:13-71`) writes: the header (magic, toolchain,
the section identities, zero padding to a 4-byte boundary), the owner table of every declaration
in name order, and per section its module name, direct dependencies and encoded tables.

- `bootLayout` is that byte layout as a pure function;
- `EncodeBootstrapLayoutSpec`: a returning `encode_bootstrap_registry` writes `bootLayout` of the
  sections' identities, of an owner list that is a permutation of every `(name, ordinal, row)`
  declaration triple of the sections sorted by name (`SortUnstableByKeyLaw`), and of the sections'
  modules;
- `decodeRegistry_bootLayout`: `decodeRegistry` reads `bootLayout` back;
- `encode_bootstrap_registry_of_parts`: the two give `EncodeBootstrapRegistrySpec`.
-/

namespace Layered.Check

open Aeneas Aeneas.Std Result Kernel Leap.Image Leap.EndStatement Leap.SessionTheory
  Leap.Refinement.Terms Leap.Refinement.Fixpoint

/-! ### 1. The byte layout -/

/-- Little-endian bytes of a `u32` value. -/
def le32 (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n % 256), UInt8.ofNat (n / 256 % 256), UInt8.ofNat (n / 65536 % 256),
    UInt8.ofNat (n / 16777216 % 256)]

/-- `Writer::count` then the entries of a `u32` table. -/
def encU32Table (xs : List Nat) : List UInt8 := le32 xs.length ++ xs.flatMap le32

/-- `Writer::blob`: a counted byte string. -/
def encBlob (bs : List UInt8) : List UInt8 := le32 bs.length ++ bs

/-- One section identity: module id, digest, provenance byte. -/
def encIdentity (i : BootIdentity) : List UInt8 := le32 i.module ++ i.digest ++ [UInt8.ofNat i.provenance]

/-- Magic, toolchain, the counted identities, and zero padding to a 4-byte boundary. -/
def bootHeader (toolchain : List UInt8) (ids : List BootIdentity) : List UInt8 :=
  let h := bootMagic ++ toolchain ++ le32 ids.length ++ ids.flatMap encIdentity
  h ++ List.replicate ((4 - h.length % 4) % 4) 0

/-- The counted owner table: `(ordinal, row)` per declaration. -/
def encOwners (owners : List (Nat × Nat)) : List UInt8 :=
  le32 owners.length ++ owners.flatMap fun p => le32 p.1 ++ le32 p.2

/-- One section's module: its name, its direct dependencies, and its encoded tables. -/
def encModule (nm : List UInt8) (direct : List Nat) (tables : List UInt8) : List UInt8 :=
  encBlob nm ++ encU32Table direct ++ tables

/-- The registry layout `encode_bootstrap_registry` writes. -/
def bootLayout (toolchain : List UInt8) (ids : List BootIdentity) (owners : List (Nat × Nat))
    (modules : List (List UInt8)) : List UInt8 :=
  bootHeader toolchain ids ++ encOwners owners ++ modules.flatten

/-! ### 2. The encoder writes the layout -/

/-- Declaration `row` of section `ordinal` has name `name` in `input`'s installed artifacts. -/
def OwnerTriple (input : parse.Input) (sections : Slice (U32 × Array U8 32#usize))
    (t : Nat × Nat × Nat) : Prop :=
  ∃ (hord : t.2.1 < sections.val.length) (inst : parse.artifact.Installed) (c : Usize) (nm : U32),
    lookupArtifactInMap input.views.artifacts (sections.val[t.2.1]'hord).1 = Result.ok (some inst) ∧
    storage.packed.MappedArtifactRows.declaration_count inst.rows = Result.ok c ∧
    t.2.2 < c.val ∧
    (∀ ix : Usize, ix.val = t.2.2 →
      storage.packed.MappedArtifactRows.declaration inst.rows ix = Result.ok (some nm)) ∧
    nm.val = t.1

/-- A returning `encode_bootstrap_registry` writes `bootLayout`: the identities and modules of the
sections in order, and the owners of a permutation of every declaration triple sorted by name. -/
def EncodeBootstrapLayoutSpec : Prop :=
  ∀ (input : parse.Input) (sections : Slice (U32 × Array U8 32#usize))
    (toolchain : Array U8 32#usize) (reg : alloc.vec.Vec U8),
    SortUnstableByKeyLaw →
    BootstrapViewsOK input sections →
    parse.artifact.io.bootstrap.encode_bootstrap_registry input sections toolchain = Result.ok (.Ok reg) →
    ∃ (ids : List BootIdentity) (triples : List (Nat × Nat × Nat)) (modules : List (List UInt8)),
      u8ListToUInt8 reg.val = bootLayout (u8ListToUInt8 toolchain.val) ids
        (triples.map fun t => (t.2.1, t.2.2)) modules ∧
      ids.length = sections.val.length ∧ modules.length = sections.val.length ∧
      (∀ t, t ∈ triples ↔ OwnerTriple input sections t) ∧ triples.Nodup ∧
      triples.Pairwise (fun a b => a.1 ≤ b.1) ∧
      ids.length < 2 ^ 32 ∧ triples.length < 2 ^ 32 ∧
      (∀ t ∈ triples, t.2.1 < 2 ^ 32 ∧ t.2.2 < 2 ^ 32) ∧
      ∀ (ord : Nat) (hord : ord < sections.val.length),
        let p := sections.val[ord]'hord
        ∃ (inst : parse.artifact.Installed) (nmStr : String) (tblBytes : Slice U8),
          lookupArtifactInMap input.views.artifacts p.1 = Result.ok (some inst) ∧
          displayView inst.«name» = some nmStr ∧
          storage.packed.MappedArtifactRows.encoded_tables inst.rows = Result.ok tblBytes ∧
          ids[ord]? = some ⟨p.1.val, u8ListToUInt8 p.2.val, provenanceByte inst.provenance⟩ ∧
          modules[ord]? = some (encModule nmStr.toUTF8.toList (inst.direct.val.map (·.val))
            (u8ListToUInt8 tblBytes.val)) ∧
          nmStr.toUTF8.toList.length < 2 ^ 32 ∧ inst.direct.val.length < 2 ^ 32

/-! ### 3. The decoder reads the layout back -/

/-- `decodeRegistry` reads `bootLayout` back: a 32-byte toolchain, identities with 32-byte digests
and provenance at most 2, as many owners as declarations, and modules whose tables decode. -/
theorem decodeRegistry_bootLayout (toolchain : List UInt8) (ids : List BootIdentity)
    (owners : List (Nat × Nat)) (names : List (List UInt8)) (directs : List (List Nat))
    (tables : List (List UInt8)) (mods : List BootModule) (declCount nameBound : Nat)
    (htc : toolchain.length = 32)
    (hids : ∀ i ∈ ids, i.digest.length = 32 ∧ i.provenance ≤ 2 ∧ i.module < 2 ^ 32)
    (hown : owners.length = declCount ∧ ∀ p ∈ owners, p.1 < 2 ^ 32 ∧ p.2 < 2 ^ 32)
    (hlen : names.length = ids.length ∧ directs.length = ids.length ∧ tables.length = ids.length ∧
      mods.length = ids.length)
    (hmods : ∀ k (hk : k < mods.length),
      ∃ (hn : k < names.length) (hd : k < directs.length) (ht : k < tables.length),
        utf8 (names[k]'hn) = some (mods[k]'hk).name ∧ (directs[k]'hd) = (mods[k]'hk).direct ∧
        (∀ x ∈ directs[k]'hd, x < 2 ^ 32) ∧
        decodeArtifactTables nameBound (tables[k]'ht) =
          some ((mods[k]'hk).names, (mods[k]'hk).levels, (mods[k]'hk).terms, (mods[k]'hk).rows))
    (hsmall : ids.length < 2 ^ 32 ∧ declCount < 2 ^ 32 ∧ (∀ n ∈ names, n.length < 2 ^ 32) ∧
      (∀ d ∈ directs, d.length < 2 ^ 32)) :
    decodeRegistry
        (bootLayout toolchain ids owners
          ((List.range ids.length).filterMap fun k => do
            let n ← names[k]?; let d ← directs[k]?; let t ← tables[k]?
            pure (encBlob n ++ encU32Table d ++ t)))
        declCount nameBound =
      some ⟨toolchain, ids, owners, mods⟩ := by
  sorry

/-! ### 4. Assembly -/

/-- `EncodeBootstrapRegistrySpec` from the layout spec and the decoder round trip; the owner order
is the declaration order of `V` (`WriterRowsWith`, ascending `V.decls`), which gives
`RegistryOwnership`, and the levels of the decoded tables are `V`'s closed levels. -/
theorem encode_bootstrap_registry_of_parts (hlayout : EncodeBootstrapLayoutSpec) :
    EncodeBootstrapRegistrySpec := by
  sorry

end Layered.Check
