module

public import LeapRefinement.Image.WriterHost
public import LeapRefinement.Image.MappedLookup

/-!
# Statements of the encoder's selected-source theorems

The host readings of `WriterHost` say what each reading returns; these statements say when those
readings are the cached reads the rest of the proof uses, and what the encoder's fresh branch then
produces. They are definitions of propositions, to be proved.

- `UncachedAgrees`: an uncached read of an arena whose cache is in a family, at a record whose page
  decodes, is the arena's cell.
- `VisitAgrees`: under the family premises and the consistency of the flat declaration rows with
  their dense index, the visited entries have strictly ascending keys and are the map's lookups,
  and a key not visited is looked up as absent.
- `FreshWriter`: the fresh branch of `encode` over a writer input given by its fields writes a
  stream the loader accepts, whose declaration lookup is the input's at every key.
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result Leap.EndStatement

/-- Record `i` of a cache family is in range, its page decodes, and its page start plus 64 is
representable. -/
def PageOK {D T : Type} (dec : Kernel.storage.Decoder D T) (image : alloc.sync.Arc Kernel.flat.Image)
    (len : Usize) (i : Usize) : Prop :=
  i.val < len.val ∧ i.val / 64 * 64 + 64 ≤ Usize.max ∧ ∃ vs, pageValues dec image len.val i.val = Result.ok vs

/-- The layout an arena's reads agree on: materialized values within the base, the image prefix
within the sealed part, and the whole arena within `usize` (`Base::get_with_tail` reads the tail
at a wrapped index). -/
structure MappedBaseWF {T : Type} (a : Kernel.verified_arena.Arena T) : Prop where
  values : a.base.values.val.length ≤ a.base.len.val
  sealed : ∀ fl, a.base.flat = some fl → fl.prefix_len.val ≤ fl.sealed_len.val
  bounded : a.base.len.val + a.tail.val.length ≤ Usize.max

def UncachedAgrees : Prop :=
  ∀ {D T : Type} (dec : Kernel.storage.Decoder D T) (image : alloc.sync.Arc Kernel.flat.Image) (len : Usize)
    (a : Kernel.verified_arena.Arena T) (i : Usize) (v : T),
    MappedBaseWF a → ProvAt dec image len a.base → PagesFamilyReturn dec image len →
    PagesFamilyHostReads dec image len →
    (∀ fl, a.base.flat = some fl → i.val < fl.prefix_len.val → PageOK dec image len i) →
    UncachedEntry dec image a i v → arenaCell a i.val = some v

/-- The flat declaration rows of a map agree with its dense index: each row decodes, at most one row
has a key, the base lookup of a row's key is that row, and a key no row has is absent from the
base. -/
def DeclsConsistent {D : Type} (dec : Kernel.storage.Decoder D (U32 × alloc.sync.Arc Kernel.env.Decl))
    (image : alloc.sync.Arc Kernel.flat.Image) (len : Usize)
    (m : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)) : Prop :=
  ∀ fa, m.flat = some fa →
    (∀ i : Usize, i.val < fa.entries.len.val → PageOK dec image len i) ∧
    ∃ rows : List (U32 × Kernel.env.Decl),
      rows.length = fa.entries.len.val ∧
      (∀ (i : Usize) (h : i.val < rows.length), dec.decode image i = Result.ok rows[i.val]) ∧
      (rows.map Prod.fst).Nodup ∧
      ∀ k, (∀ d, (k, d) ∈ rows → ¬ Shadowed m k → lookupDeclInMap m k = Result.ok (some d)) ∧
        ((∀ d, (k, d) ∉ rows) → ¬ Shadowed m k → lookupDeclInMap m k = Result.ok none)

def VisitAgrees : Prop :=
  ∀ {D : Type} (dec : Kernel.storage.Decoder D (U32 × alloc.sync.Arc Kernel.env.Decl))
    (image : alloc.sync.Arc Kernel.flat.Image) (len : Usize)
    (m : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)) flat loc,
    MapProvAt dec image len m → PagesFamilyReturn dec image len → PagesFamilyHostReads dec image len →
    DeclsConsistent dec image len m → FlatVisited dec image m flat → LocalEntries m loc →
    let es := (flat ++ loc).mergeSort (fun a b => decide (a.1.val ≤ b.1.val))
    (es.map fun e => e.1.val).Pairwise (· < ·) ∧
      ∀ k, (∀ d, (k, d) ∈ es → lookupDeclInMap m k = Result.ok (some d)) ∧
        ((∀ d, (k, d) ∉ es) → lookupDeclInMap m k = Result.ok none)

/-- The writer input of the fresh branch, by its fields: `ensure_quiescent` accepts it; every declaration it looks up
sits at its own key and every lookup returns; and its declaration map's flat rows, if any, are
read through caches of one family whose pages decode and which agree with their dense index. -/
structure WriterInputOK (input : Kernel.parse.Input) : Prop where
  quiescent : _root_.parse.Input.ensure_quiescent input = Result.ok (.Ok ())
  keyName : ∀ k d, lookupDeclInMap input.env.decls k = Result.ok (some d) → d.«name» = k
  total : ∀ k, ∃ o, lookupDeclInMap input.env.decls k = Result.ok o
  flat : input.env.decls.flat = none ∨
    ∃ (D : Type) (dec : Kernel.storage.Decoder D (U32 × alloc.sync.Arc Kernel.env.Decl))
      (image : alloc.sync.Arc Kernel.flat.Image) (len : Usize),
      MapProvAt dec image len input.env.decls ∧ PagesFamilyReturn dec image len ∧
      PagesFamilyHostReads dec image len ∧ DeclsConsistent dec image len input.env.decls

def FreshWriter : Prop :=
  ∀ {W : Type} (wi : Kernel.core.io.write.Write W) (si : Kernel.core.io.seek.Seek W) (abs : W → FileSink)
    (input : Kernel.parse.Input) (source : U64 × U64) (w0 w : W) {fp : U64},
    SinkFollows wi si abs → UncachedReadLaw → DeclVisitLaw →
    _root_.flat.fingerprint = Result.ok fp → WriterInputOK input →
    Kernel.snapshot.encode.shared_base_image input = Result.ok none →
    Kernel.snapshot.encode.encode wi si input (Slice.from [] (by simp)) source w0 = Result.ok (.Ok w) →
    (abs w).bytes.length ≤ Isize.max.toNat →
    (∀ (c : U64) secs, (abs w).bytes = streamOf fp source c secs →
      DirChecks (streamDir c.val secs) (bytesOfL (abs w).bytes)) →
    ∃ d, loadDirectory (formatOf source fp) (bytesOfL (abs w).bytes) = .ok d ∧
      CatalogueEqAt input (.mapped (bytesOfL (abs w).bytes) d List.nil)

end Leap.Image
