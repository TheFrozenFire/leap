module

public import LeapRefinement.Image.WriterHost
public import LeapRefinement.Image.MappedLookup

/-!
# Statements of the encoder's selected-source theorems

The host readings of `WriterHost` say what each reading returns; these statements say when those
readings are the cached reads the rest of the proof uses, and what the encoder's fresh branch then
produces. `uncached_agrees`, `visit_agrees` and `fresh_writer` prove them.

- `UncachedAgrees`: under the arena's layout, an uncached read of an arena whose cache is in a
  family, at a record whose page decodes, is the arena's cell.
- `VisitAgrees`: when the flat declaration rows, as `with_uncached` reads them, have distinct keys
  and the map's lookups are those rows or absent (`DeclRowsLookup`), the visited entries have
  strictly ascending keys and are the map's lookups, and a key not visited is absent.
- `FreshWriter`: the fresh branch of `encode` with an empty bootstrap registry, the stream
  `snapshot::write` writes, over an input given by its invariants and the cache families of the
  tables it reads, writes a stream the loader accepts, whose declaration lookup is the input's at
  every key (`CatalogueEqAt`). It says nothing of nodes, levels or names.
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

/-- The flat declaration rows of a map as `with_uncached` reads them, with distinct keys, are its
lookups: an unshadowed key is looked up as its row if a row has it, and as absent otherwise. This
is a lookup-level invariant; producing it from the rows and the dense-index slots is the work of
the page premises. -/
def DeclRowsLookup {D : Type} (dec : Kernel.storage.Decoder D (U32 × alloc.sync.Arc Kernel.env.Decl))
    (image : alloc.sync.Arc Kernel.flat.Image)
    (m : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)) : Prop :=
  ∀ fa, m.flat = some fa →
    ∃ rows : List (U32 × Kernel.env.Decl),
      rows.length = fa.entries.len.val ∧
      (∀ (i : Usize) (h : i.val < rows.length), UncachedBase dec image fa.entries i rows[i.val]) ∧
      (rows.map Prod.fst).Nodup ∧
      ∀ k, (∀ d, (k, d) ∈ rows → ¬ Shadowed m k → lookupDeclInMap m k = Result.ok (some d)) ∧
        ((∀ d, (k, d) ∉ rows) → ¬ Shadowed m k → lookupDeclInMap m k = Result.ok none)

def VisitAgrees : Prop :=
  ∀ {D : Type} (dec : Kernel.storage.Decoder D (U32 × alloc.sync.Arc Kernel.env.Decl))
    (image : alloc.sync.Arc Kernel.flat.Image)
    (m : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)) flat loc,
    DeclRowsLookup dec image m → FlatVisited dec image m flat → LocalEntries m loc →
    let es := (flat ++ loc).mergeSort (fun a b => decide (a.1.val ≤ b.1.val))
    (es.map fun e => e.1.val).Pairwise (· < ·) ∧
      ∀ k, (∀ d, (k, d) ∈ es → lookupDeclInMap m k = Result.ok (some d)) ∧
        ((∀ d, (k, d) ∉ es) → lookupDeclInMap m k = Result.ok none)

/-- The writer input of the fresh branch, by its invariants: every declaration it looks up sits at
its own key, and its declaration map's flat rows, if any, read through a cache of a given family,
are its lookups. -/
structure WriterInputOK (input : Kernel.parse.Input) : Prop where
  keyName : ∀ k d, lookupDeclInMap input.env.decls k = Result.ok (some d) → d.«name» = k
  flat : input.env.decls.flat = none ∨
    ∃ (D : Type) (dec : Kernel.storage.Decoder D (U32 × alloc.sync.Arc Kernel.env.Decl))
      (image : alloc.sync.Arc Kernel.flat.Image) (len : Usize),
      MapProvAt dec image len input.env.decls ∧ DeclRowsLookup dec image input.env.decls

/-- The given cache families of the five arenas the fresh branch reads through `with_uncached`, each
over its own image: nodes, metadata and levels through the generic reading, name keys and names
through the specialisations whose closures extend the pool the declaration records point into. -/
structure ArenaFamilies (input : Kernel.parse.Input) where
  ND : Type
  nodeDec : Kernel.storage.Decoder ND Kernel.expr_ast.Node
  nodeImage : alloc.sync.Arc Kernel.flat.Image
  nodeLen : Usize
  nodes : ProvAt nodeDec nodeImage nodeLen input.t.scope.nodes.base
  MD : Type
  metaDec : Kernel.storage.Decoder MD Kernel.scope_backend.Meta
  metaImage : alloc.sync.Arc Kernel.flat.Image
  metaLen : Usize
  metas : ProvAt metaDec metaImage metaLen input.t.scope.«meta».base
  LD : Type
  levelDec : Kernel.storage.Decoder LD Kernel.level_ast.Univ
  levelImage : alloc.sync.Arc Kernel.flat.Image
  levelLen : Usize
  levels : ProvAt levelDec levelImage levelLen input.t.u.levels.base
  KD : Type
  keyDec : Kernel.storage.Decoder KD Kernel.env.NameKey
  keyImage : alloc.sync.Arc Kernel.flat.Image
  keyLen : Usize
  keys : ProvAt keyDec keyImage keyLen input.env.name_keys.base
  SD : Type
  nameDec : Kernel.storage.Decoder SD (alloc.sync.Arc Str)
  nameImage : alloc.sync.Arc Kernel.flat.Image
  nameLen : Usize
  names : ProvAt nameDec nameImage nameLen input.env.names.base

/-- The fresh branch of `encode` with an empty bootstrap registry, as `snapshot::write` calls it
(`snapshot.rs:104`): the catalogue of the stream it writes is the input's. Its scope is an input
whose declaration map has no flat part, or whose flat rows read through a cache of a given family
are its lookups, and whose other read tables have given cache families. -/
def FreshWriter : Prop :=
  ∀ {W : Type} (wi : Kernel.core.io.write.Write W) (si : Kernel.core.io.seek.Seek W) (abs : W → FileSink)
    (input : Kernel.parse.Input) (source : U64 × U64) (w0 w : W) {fp : U64},
    SinkFollows wi si abs → UncachedReadLaw → DeclVisitLaw →
    _root_.flat.fingerprint = Result.ok fp → WriterInputOK input → ArenaFamilies input →
    Kernel.snapshot.encode.shared_base_image input = Result.ok none →
    Kernel.snapshot.encode.encode wi si input (Slice.from [] (by simp)) source w0 = Result.ok (.Ok w) →
    (abs w).bytes.length ≤ Isize.max.toNat →
    (∀ (c : U64) secs, secs.length = 17 → (abs w).bytes = streamOf fp source c secs →
      DirChecks (streamDir c.val secs) (bytesOfL (abs w).bytes)) →
    ∃ d, loadDirectory (formatOf source fp) (bytesOfL (abs w).bytes) = .ok d ∧
      CatalogueEqAt input (.mapped (bytesOfL (abs w).bytes) d List.nil)

end Leap.Image
