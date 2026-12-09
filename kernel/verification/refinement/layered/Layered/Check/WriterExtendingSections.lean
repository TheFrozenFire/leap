import Layered.Check.WriterFreshSections

/-!
# Extending-Branch Section Decomposition for Row 16 (`WriterDecodes`)

Decomposes `ExtendingWriterDecodes` (`Layered.Check.WriterDecodes`) into per-section writer specs for
`encode` over an input that extends a loaded flat image `baseImg`. Every term, level and name
section is the base image's section bytes followed by records for the arena suffix past the base's
record count (`BaseSectionAppended`). `LEVEL_TABLE`, `NAME_TABLE` and `DISPLAY_TABLE` restart from the
base tables (`HashesFromBaseTableSpec`). `DECLS` merges the base records that the input neither
overrides nor removes with the input's local declarations, in ascending name order (`WriteDeclsExtendingSpec`,
over `IsOverriddenOrRemovedSpec` and `SortedLocalEntriesSpec`). `HINTS`/`HINT_TABLE` merge each key's base
bucket with the input's own hints (`WriteHintsExtendingSpec`). `WORDS` and `BYTES` are the base's
pools followed by the pools the suffix records extend (`BasePoolsPrefix`).

`base_image_reads` ties the base image's accessors to the backing `ExtendingBaseWitness` loaded
it from, so the base sections decode to the witness's `baseV`, which agrees with the input's
arena prefixes.
-/

namespace Layered.Check

open Aeneas Aeneas.Std Result Kernel Leap.Image Leap.EndStatement Leap.SessionTheory
  Leap.Refinement.Terms Leap.Refinement.Fixpoint

/-! ### 1. The base image and its backing -/

/-- The accessors of a loaded image return (`u32s` on word-aligned sections), and read the sections of
the backing it was loaded from. -/
theorem base_image_reads {all : Slice U8} {d : Directory} {img : alloc.sync.Arc flat.Image}
    (hl : Loaded all d img) {sec : Usize} (h1 : 1 ≤ sec.val) (h20 : sec.val ≤ 20) :
    (∃ sb, flat.Image.section_bytes (alloc.sync.Arc.deref img) sec = Result.ok sb ∧
      sectionBytes (bytesOf all) d sec.val = some (bytesN sb.val)) ∧
    (∃ n, flat.Image.records (alloc.sync.Arc.deref img) sec = Result.ok n ∧ n.val = d.countOf sec.val) ∧
    (widths.getD (sec.val - 1) 0 % 4 = 0 → ∃ ws, flat.Image.u32s (alloc.sync.Arc.deref img) sec = Result.ok ws) ∧
    (∀ ws, flat.Image.u32s (alloc.sync.Arc.deref img) sec = Result.ok ws →
      ∀ j (hj : j < ws.val.length), u32At (bytesOf all) d sec.val j = some (ws.val[j]'hj).val) ∧
    (∀ ws, flat.Image.u64s (alloc.sync.Arc.deref img) sec = Result.ok ws →
      ∀ j (hj : j < ws.val.length), u64At (bytesOf all) d sec.val j = some (ws.val[j]'hj).val) := by
  sorry

/-- Section `sec` of the writer moved from `(d0, c0)` to `(d1, c1)` by appending the base image's bytes
of `sec` and then `suffix`, leaving every other section alone; `n` is the base's record count. -/
def BaseSectionAppended (img : alloc.sync.Arc flat.Image) (sec : Usize) (n : Nat)
    (d0 : List (List U8)) (c0 : List U8) (d1 : List (List U8)) (c1 : List U8) (suffix : List U8) : Prop :=
  ∃ sb rn, flat.Image.section_bytes (alloc.sync.Arc.deref img) sec = Result.ok sb ∧
    flat.Image.records (alloc.sync.Arc.deref img) sec = Result.ok rn ∧ rn.val = n ∧
    d0.length ≤ d1.length ∧
    (∀ j, j ≠ sec.val - 1 → secView d1 c1 j = secView d0 c0 j) ∧
    secView d1 c1 (sec.val - 1) = secView d0 c0 (sec.val - 1) ++ sb.val ++ suffix

/-- An image's `WORDS` and `BYTES` pools start with the base image's. -/
def BasePoolsPrefix (img : alloc.sync.Arc flat.Image) (Wd : List Nat) (Bd : List UInt8) : Prop :=
  ∃ ws bs, flat.Image.u32s (alloc.sync.Arc.deref img) flat.WORDS = Result.ok ws ∧
    flat.Image.section_bytes (alloc.sync.Arc.deref img) flat.BYTES = Result.ok bs ∧
    wordsN ws.val <+: Wd ∧ bytesN bs.val <+: Bd

/-! ### 2. Extending-branch section writer specs (mechanical for the prover) -/

/-- Extending `write_packed_nodes`: copies the base's `PACKED_NODES`, appends 4 words per suffix node,
and returns the base's canonical `FREE_NAMES` pairs and all its `FREE_BOUNDS` pairs followed by the
suffix's, in increasing node-id order. -/
def WritePackedNodesExtendingSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) (x0 x1 : flat.writer.Writer W)
    (fnames fbounds : alloc.vec.Vec U32),
    SinkFollows wi si abs →
    WriterStoreOK input →
    ExtendingBaseOK input baseImg →
    snapshot.encode.write_packed_nodes wi si x0 input (some baseImg) = Result.ok (.Ok (fnames, fbounds), x1) →
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ (n : Nat) (packedWords : List U32),
        WriterAt abs x1 d1 c1 ∧
        BaseSectionAppended baseImg flat.PACKED_NODES n d0 c0 d1 c1 (leBytes32 packedWords) ∧
        n ≤ arenaLen input.t.scope.packed ∧
        packedWords.length = 4 * (arenaLen input.t.scope.packed - n) ∧
        (∀ i (p : scope_backend.PackedNode), n ≤ i → i < arenaLen input.t.scope.packed →
          arenaCell input.t.scope.packed i = some p →
          ∃ rw, scope_backend.PackedNode.to_raw_words p = Result.ok rw ∧
            (packedWords.drop (4 * (i - n))).take 4 = rw.val) ∧
        (∃ fnPairs : List (Nat × Nat),
          fnames.val.length = 2 * fnPairs.length ∧
          (∀ k (hk : k < fnPairs.length) (h0 : 2 * k < fnames.val.length) (h1 : 2 * k + 1 < fnames.val.length),
            (fnames.val[2 * k]'h0).val = fnPairs[k].1 ∧
            (fnames.val[2 * k + 1]'h1).val = fnPairs[k].2) ∧
          fnPairs.Perm
            ((List.range (arenaLen input.t.scope.packed)).filterMap fun i =>
              match termCell input.t.scope i with
              | some (.Free v) => some (v.val, i)
              | _ => none)) ∧
        (∃ fbPairs : List (Nat × Nat),
          fbounds.val.length = 2 * fbPairs.length ∧
          (∀ k (hk : k < fbPairs.length) (h0 : 2 * k < fbounds.val.length) (h1 : 2 * k + 1 < fbounds.val.length),
            (fbounds.val[2 * k]'h0).val = fbPairs[k].1 ∧
            (fbounds.val[2 * k + 1]'h1).val = fbPairs[k].2) ∧
          freeBoundsOK (arenaLen input.t.scope.packed) fbPairs = true ∧
          ∀ i (hi : i < arenaLen input.t.scope.packed) (p : scope_backend.PackedNode) (e f : U32),
            e.val = i →
            arenaCell input.t.scope.packed i = some p →
            ¬ Layered.Terms.inlineFree p < scope_backend.FREE_SAT →
            scope_backend.Storage.free_bound_lookup input.t.scope e = Result.ok (some f) →
            (i, f.val) ∈ fbPairs)

/-- Extending `write_extra`: copies the base's `EXTRA` and appends 2 words per suffix entry. -/
def WriteExtraExtendingSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) (x0 x1 : flat.writer.Writer W),
    SinkFollows wi si abs →
    WriterStoreOK input →
    ExtendingBaseOK input baseImg →
    snapshot.encode.write_extra wi si x0 input (some baseImg) = Result.ok (.Ok (), x1) →
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ (n : Nat) (ws : List U32),
        WriterAt abs x1 d1 c1 ∧
        BaseSectionAppended baseImg flat.EXTRA n d0 c0 d1 c1 (leBytes32 ws) ∧
        n ≤ arenaLen input.t.scope.extra ∧
        ws.length = 2 * (arenaLen input.t.scope.extra - n) ∧
        ∀ i (pair : Array U32 2#usize), n ≤ i → i < arenaLen input.t.scope.extra →
          arenaCell input.t.scope.extra i = some pair →
          (ws.drop (2 * (i - n))).take 2 = pair.val

/-- Extending `write_level_args`: copies the base's `LEVEL_ARGS` and appends 1 word per suffix entry. -/
def WriteLevelArgsExtendingSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) (x0 x1 : flat.writer.Writer W),
    SinkFollows wi si abs →
    WriterStoreOK input →
    ExtendingBaseOK input baseImg →
    snapshot.encode.write_level_args wi si x0 input (some baseImg) = Result.ok (.Ok (), x1) →
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ (n : Nat) (ws : List U32),
        WriterAt abs x1 d1 c1 ∧
        BaseSectionAppended baseImg flat.LEVEL_ARGS n d0 c0 d1 c1 (leBytes32 ws) ∧
        n ≤ arenaLen input.t.scope.level_args ∧
        ws.length = arenaLen input.t.scope.level_args - n ∧
        ∀ i (hi : i - n < ws.length) (w : U32), n ≤ i →
          arenaCell input.t.scope.level_args i = some w →
          ws[i - n]'hi = w

/-- Extending `write_wide_masks`: copies the base's `WIDE_MASKS` and appends 1 `u64` per suffix entry. -/
def WriteWideMasksExtendingSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) (x0 x1 : flat.writer.Writer W),
    SinkFollows wi si abs →
    WriterStoreOK input →
    ExtendingBaseOK input baseImg →
    snapshot.encode.write_wide_masks wi si x0 input (some baseImg) = Result.ok (.Ok (), x1) →
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ (n : Nat) (ws : List U64),
        WriterAt abs x1 d1 c1 ∧
        BaseSectionAppended baseImg flat.WIDE_MASKS n d0 c0 d1 c1 (leBytes64 ws) ∧
        n ≤ arenaLen input.t.scope.wide_masks ∧
        ws.length = arenaLen input.t.scope.wide_masks - n ∧
        ∀ i (hi : i - n < ws.length) (w : U64), n ≤ i →
          arenaCell input.t.scope.wide_masks i = some w →
          ws[i - n]'hi = w

/-- Extending `write_nats`: copies the base's `NATS` and appends 3 words per suffix entry, whose byte
ranges the extended `pool` (based past the base's `BYTES`) holds. -/
def WriteNatsExtendingSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) (x0 x1 : flat.writer.Writer W)
    (p0 p1 : snapshot.encode.Pools),
    SinkFollows wi si abs →
    WriterStoreOK input →
    ExtendingBaseOK input baseImg →
    snapshot.encode.write_nats wi si x0 input (some baseImg) p0 = Result.ok (.Ok (), x1, p1) →
    PoolExt p0 p1 ∧
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ (n : Nat) (ws : List U32),
        WriterAt abs x1 d1 c1 ∧
        BaseSectionAppended baseImg flat.NATS n d0 c0 d1 c1 (leBytes32 ws) ∧
        n ≤ arenaLen input.t.scope.nats ∧
        ws.length = 3 * (arenaLen input.t.scope.nats - n) ∧
        ∀ (b : ByteArray) (dir : Directory) (Wd : List Nat) (Bd : List UInt8),
          PoolReads b dir Wd Bd → PoolIn Wd Bd p1 →
          dir.countOf NATS = arenaLen input.t.scope.nats →
          (∀ i, n ≤ i → i < arenaLen input.t.scope.nats →
            record b dir NATS 3 i = some (wordsN ((ws.drop (3 * (i - n))).take 3))) →
          ∀ i (nv : alloc.sync.Arc _root_.num_bigint.biguint.BigUint), n ≤ i → i < arenaLen input.t.scope.nats →
            arenaCell input.t.scope.nats i = some nv →
            decodeNat b dir i = some nv.val

/-- Extending `write_strs`: as `WriteNatsExtendingSpec` for `STRS`. -/
def WriteStrsExtendingSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) (x0 x1 : flat.writer.Writer W)
    (p0 p1 : snapshot.encode.Pools),
    SinkFollows wi si abs →
    WriterStoreOK input →
    ExtendingBaseOK input baseImg →
    snapshot.encode.write_strs wi si x0 input (some baseImg) p0 = Result.ok (.Ok (), x1, p1) →
    PoolExt p0 p1 ∧
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ (n : Nat) (ws : List U32),
        WriterAt abs x1 d1 c1 ∧
        BaseSectionAppended baseImg flat.STRS n d0 c0 d1 c1 (leBytes32 ws) ∧
        n ≤ arenaLen input.t.scope.strs ∧
        ws.length = 3 * (arenaLen input.t.scope.strs - n) ∧
        ∀ (b : ByteArray) (dir : Directory) (Wd : List Nat) (Bd : List UInt8),
          PoolReads b dir Wd Bd → PoolIn Wd Bd p1 →
          dir.countOf STRS = arenaLen input.t.scope.strs →
          (∀ i, n ≤ i → i < arenaLen input.t.scope.strs →
            record b dir STRS 3 i = some (wordsN ((ws.drop (3 * (i - n))).take 3))) →
          ∀ i (s : alloc.sync.Arc String), n ≤ i → i < arenaLen input.t.scope.strs →
            arenaCell input.t.scope.strs i = some s →
            decodeStr b dir i = some s

/-- `hashes_from_base_table`: from a base table whose nonzero slots name ids of `H` under their
hashes (the slot clause of `BaseHashTableOK`), a returning call recovers `H` in its first `|H|` slots
of a vector of length `totalLen`; its own assertions give each id once and every id. -/
def HashesFromBaseTableSpec : Prop :=
  ∀ (old : Slice U64) (baseLen totalLen : Usize) (hs : alloc.vec.Vec U32) (H : List Nat),
    (∀ s (hsl : s < old.val.length), (old.val[s]'hsl).val ≠ 0 →
      0 < (old.val[s]'hsl).val % 2 ^ 32 ∧
      ∃ hlt : (old.val[s]'hsl).val % 2 ^ 32 - 1 < H.length,
        (old.val[s]'hsl).val / 2 ^ 32 = H[(old.val[s]'hsl).val % 2 ^ 32 - 1]'hlt) →
    H.length = baseLen.val →
    baseLen.val ≤ totalLen.val →
    snapshot.encode.hashes_from_base_table old baseLen totalLen = Result.ok hs →
    hs.val.length = totalLen.val ∧
    ∀ i (hH : i < H.length) (h : i < hs.val.length), (hs.val[i]'h).val = H[i]'hH

/-- Extending `write_levels`: copies the base's `LEVELS`, appends 3 words per suffix level, and returns
`level_hashes` matching `levelHash ∘ levelView` on every level. -/
def WriteLevelsExtendingSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) (x0 x1 : flat.writer.Writer W)
    (lh : alloc.vec.Vec U32),
    SinkFollows wi si abs →
    WriterStoreOK input →
    ExtendingBaseOK input baseImg →
    snapshot.encode.write_levels wi si x0 input (some baseImg) = Result.ok (.Ok lh, x1) →
    lh.val.length = arenaLen input.t.u.levels ∧
    (∀ i (hi : i < lh.val.length) (u : level_ast.Univ),
      arenaCell input.t.u.levels i = some u →
      (lh.val[i]'hi).val = levelHash (levelView u)) ∧
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ (n : Nat) (ws : List U32),
        WriterAt abs x1 d1 c1 ∧
        BaseSectionAppended baseImg flat.LEVELS n d0 c0 d1 c1 (leBytes32 ws) ∧
        n ≤ arenaLen input.t.u.levels ∧
        ws.length = 3 * (arenaLen input.t.u.levels - n) ∧
        ∀ (b : ByteArray) (dir : Directory),
          dir.countOf LEVELS = arenaLen input.t.u.levels →
          (∀ i, n ≤ i → i < arenaLen input.t.u.levels →
            record b dir LEVELS 3 i = some (wordsN ((ws.drop (3 * (i - n))).take 3))) →
          ∀ i (u : level_ast.Univ), n ≤ i → i < arenaLen input.t.u.levels →
            arenaCell input.t.u.levels i = some u →
            decodeLevel b dir i = some (levelView u)

/-- Extending `write_names`: copies the base's `NAMES`, appends 8 words per suffix name, and returns
`(name_hashes, display_hashes)` matching `keyHash`/`strHash` on every name. -/
def WriteNamesExtendingSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) (x0 x1 : flat.writer.Writer W)
    (p0 p1 : snapshot.encode.Pools) (tn : Usize) (nh dh : alloc.vec.Vec U32),
    SinkFollows wi si abs →
    WriterStoreOK input →
    ExtendingBaseOK input baseImg →
    tn.val = arenaLen input.env.names →
    snapshot.encode.write_names wi si x0 input (some baseImg) p0 tn = Result.ok (.Ok (nh, dh), x1, p1) →
    PoolExt p0 p1 ∧
    nh.val.length = tn.val ∧ dh.val.length = tn.val ∧
    (∀ i (hi : i < nh.val.length) (k : env.NameKey) (kv : KeyView Nat),
      arenaCell input.env.name_keys i = some k → keyView k = some kv →
      (nh.val[i]'hi).val = keyHash kv) ∧
    (∀ i (hi : i < dh.val.length) (s : alloc.sync.Arc Str) (ds : String),
      arenaCell input.env.names i = some s → displayView s = some ds →
      (dh.val[i]'hi).val = strHash ds) ∧
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ (n : Nat) (ws : List U32),
        WriterAt abs x1 d1 c1 ∧
        BaseSectionAppended baseImg flat.NAMES n d0 c0 d1 c1 (leBytes32 ws) ∧
        n ≤ tn.val ∧
        ws.length = 8 * (tn.val - n) ∧
        ∀ (b : ByteArray) (dir : Directory) (Wd : List Nat) (Bd : List UInt8),
          PoolReads b dir Wd Bd → PoolIn Wd Bd p1 →
          dir.countOf NAMES = tn.val →
          (∀ i, n ≤ i → i < tn.val →
            record b dir NAMES 8 i = some (wordsN ((ws.drop (8 * (i - n))).take 8))) →
          (∀ i (k : env.NameKey) (kv : KeyView Nat), n ≤ i → i < tn.val →
            arenaCell input.env.name_keys i = some k → keyView k = some kv →
            decodeName b dir i = some kv) ∧
          (∀ i (s : alloc.sync.Arc Str) (ds : String), n ≤ i → i < tn.val →
            arenaCell input.env.names i = some s → displayView s = some ds →
            decodeDisplay b dir i = some ds)

/-- `Map::is_overridden_or_removed` on the declaration map answers whether a key has a local entry or
is removed. -/
def IsOverriddenOrRemovedSpec : Prop :=
  ∀ (m : storage.Map U32 (alloc.sync.Arc env.Decl)) (k : U32) (b : Bool),
    storage.producer.Map.is_overridden_or_removed U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash m k = Result.ok b →
    (b = true ↔ ((∃ v, m.«local».contents.lookup k = some v) ∨ m.removed.map.contents.lookup k = some ()))

/-- `Map::sorted_local_entries` (over `SortUnstableByLaw`) lists the local entries of the map once
each, in strictly ascending key order. -/
def SortedLocalEntriesSpec : Prop :=
  ∀ (m : storage.Map U32 (alloc.sync.Arc env.Decl)) (es : alloc.vec.Vec (U32 × alloc.sync.Arc env.Decl)),
    SortUnstableByLaw →
    storage.producer.Map.sorted_local_entries U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.cmp.OrdU32 m = Result.ok es →
    es.val.Pairwise (fun a b => a.1.val < b.1.val) ∧
    ∀ k d, (k, d) ∈ es.val ↔ m.«local».contents.lookup k = some d

/-- Extending `write_decls`: writes `DECLS` as the declarations of the input in strictly ascending name
order: the base's records whose names the input neither overrides nor removes, copied word for word,
merged with the input's local declarations, encoded; `DECL_INDEX` maps each name to its one-based
record. Each record decodes to its declaration under an image whose pools start with the base's. -/
def WriteDeclsExtendingSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) (x0 x1 : flat.writer.Writer W)
    (p0 p1 : snapshot.encode.Pools) (tn : Usize) (idx : alloc.vec.Vec U32),
    SortUnstableByLaw →
    SinkFollows wi si abs →
    WriterStoreOK input →
    ExtendingBaseOK input baseImg →
    tn.val = arenaLen input.env.names →
    snapshot.encode.write_decls wi si x0 input (some baseImg) p0 tn = Result.ok (.Ok idx, x1, p1) →
    PoolExt p0 p1 ∧
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ (es : List (U32 × env.Decl)) (recs : List (List U32)),
        WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
        (∀ j, j ≠ DECLS - 1 → secView d1 c1 j = secView d0 c0 j) ∧
        secView d1 c1 (DECLS - 1) = secView d0 c0 (DECLS - 1) ++ leBytes32 recs.flatten ∧
        es.Pairwise (fun a b => a.1.val < b.1.val) ∧
        (∀ k d, (k, d) ∈ es ↔ lookupDeclInMap input.env.decls k = Result.ok (some d)) ∧
        (∀ k, (∀ d, (k, d) ∉ es) → lookupDeclInMap input.env.decls k = Result.ok none) ∧
        recs.length = es.length ∧ (∀ r ∈ recs, r.length = 8) ∧
        wordsN idx.val = idxAfter (List.replicate tn.val 0) 0 es ∧
        ∀ (b : ByteArray) (dir : Directory) (Wd : List Nat) (Bd : List UInt8),
          PoolReads b dir Wd Bd → PoolIn Wd Bd p1 → BasePoolsPrefix baseImg Wd Bd →
          dir.countOf DECLS = recs.length →
          (∀ i (hi : i < recs.length), record b dir DECLS 8 i = some (wordsN (recs[i]'hi))) →
          ∀ i (hi : i < es.length), ∃ row,
            decodeDecl b dir i = some ((es[i]'hi).1.val, row) ∧ declK row = some (es[i]'hi).2

/-- Extending `write_hints_extending`: writes `HINTS` and `HINT_TABLE` for every hinted node, the
base's and the input's own, under its key in the extended image, with the conclusions of
`WriteHintsFreshSpec`. -/
def WriteHintsExtendingSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) (x0 x1 : flat.writer.Writer W)
    (nodeCount nameCount totalKeys : U32),
    SortUnstableByKeyLaw →
    SinkFollows wi si abs →
    WriterStoreOK input →
    ExtendingBaseOK input baseImg →
    nodeCount.val = arenaLen input.t.scope.packed →
    nameCount.val = arenaLen input.env.names →
    totalKeys.val = hintKeys nodeCount.val nameCount.val →
    snapshot.encode.write_hints_extending wi si x0 input (alloc.sync.Arc.deref baseImg)
      nodeCount nameCount totalKeys = Result.ok (.Ok (), x1) →
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ hintWs tableWs : List U32,
        WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
        (∀ j, j ≠ HINTS - 1 → j ≠ HINT_TABLE - 1 → secView d1 c1 j = secView d0 c0 j) ∧
        secView d1 c1 (HINTS - 1) = secView d0 c0 (HINTS - 1) ++ leBytes32 hintWs ∧
        secView d1 c1 (HINT_TABLE - 1) = secView d0 c0 (HINT_TABLE - 1) ++ leBytes32 tableWs ∧
        hintWs.length % 2 = 0 ∧
        tableWs.length = totalKeys.val + 1 ∧
        ∀ (b : ByteArray) (dir : Directory) (V : ImageProjection),
          dir.countOf PACKED_NODES = nodeCount.val →
          dir.countOf NAMES = nameCount.val →
          dir.countOf HINTS = hintWs.length / 2 →
          dir.countOf HINT_TABLE = tableWs.length →
          (∀ j (hj : j < hintWs.length), u32At b dir HINTS j = some (hintWs[j]'hj).val) →
          (∀ j (hj : j < tableWs.length), u32At b dir HINT_TABLE j = some (tableWs[j]'hj).val) →
          (termList input.t.scope).map (·.bind nodeView) = V.nodes.toList.map some →
          V.keys.size = nameCount.val →
          BaseHintTableOK b dir V ∧
          ∃ ids, hintIds b dir = some ids ∧
            ∀ id ∈ ids, ∃ n, V.nodes[id]? = some n ∧ (hintKey V.nodes.size V.keys.size n).isSome

/-! ### 3. Assembly of `ExtendingWriterDecodes` from the section specs -/

/-- `ExtendingWriterDecodes` from the extending section specs, the shared `PackedDecodeRoundTripSpec`
and `StorageTableSpec`, and `base_image_reads`: each section's base bytes decode through the base
directory to the witness's `baseV`, which agrees with the input's arena prefixes
(`ExtendingBaseWitness.prefix*`), and the suffix records decode to the rest. -/
theorem extending_writer_decodes_of_sections
    (hPacked : WritePackedNodesExtendingSpec) (hExtra : WriteExtraExtendingSpec)
    (hLevelArgs : WriteLevelArgsExtendingSpec) (hWideMasks : WriteWideMasksExtendingSpec)
    (hNats : WriteNatsExtendingSpec) (hStrs : WriteStrsExtendingSpec)
    (hDecode : PackedDecodeRoundTripSpec)
    (hLevels : WriteLevelsExtendingSpec) (hNames : WriteNamesExtendingSpec)
    (hDecls : WriteDeclsExtendingSpec) (hTable : StorageTableSpec)
    (hHints : WriteHintsExtendingSpec) :
    ExtendingWriterDecodes := by
  sorry

end Layered.Check
