import Layered.Stateful.Inductive
import Layered.Stateful.Flush
import Model.Module.Dag

/-!
# Milestone 6 module-views, artifact, and freeze/thaw simulation outline (`Layered.Stateful.Module`)

Outlines `stateful-layer-m6.md` §5 against `theory/Model/Module/*` (`KM`, `KM.Step`, `KM.Inv`,
`ASection`, `Encodes`, `SectionOf`, `Realized`, `RefsInstalled`) and the extracted M6 entry points
in `Kernel.Funs`:
1. ABI decoding helpers for M6 module/artifact structures (`digestOfArray`, `provenanceOfRaw`,
   `DenotesModuleArg`).
2. Relation extensions (§5.1): `RepPacked` (generalizing `InputUnpacked` with `FlatBaseOK` /
   `FlatMapOK` / `OwnerMapOK` / `HintIndexOK`), `EqRouteImmutable`, `RepViews` (tying all 23 fields
   of `ModuleViews` + `OwnerMap` + `MappedArtifactRows` to `KM`), `MarkOKM` / `RepMarksM`, `RepM` /
   `RepMFailed`, structural `RepFrozen`, and `rep_to_repM`.
3. Named simulation lemmas (§5.2):
   - **V (Views & naming):** `new_root_sim`, `name_native_module_sim`, `add_module_sim`,
     `select_partial_axioms_sim`, `restore_partial_definitions_sim`, `select_all_sim`,
     `enter_module_view_sim`, `enter_root_view_sim`, `view_declaration_name_sim`,
     `replay_declaration_name_sim`, `check_quotient_member_sim`, `check_quotient_members_sim`,
     `register_installed_sim`, `register_artifact_declaration_sim`, and the six view/naming
     operations (`visible_constant`, `declaration_name`, `declared`, `display_name`, `repeated`,
     `view_generation`, valid on both `RepM` and `RepMFailed`).
   - **3b (Lifted session calls):** `declare_repM_body_sim` / `declare_repM_sim` (covering both
     normal `transaction_result` refusal and import-root early refusal), `flush_repM_sim`,
     `whnf_under_repM_sim`, `infer_under_repM_sim`, `is_def_eq_under_repM_sim`,
     `checkpoint_repM_sim` (draw-explicit), `commit_checkpoint_repM_sim`, `rollback_repM_sim`.
   - **A (Artifacts — W & R):** draw-explicit `openModuleArtifactDraw` / `beginModuleArtifactDraw`
     / `importHashedArtifactDraw` / `importModuleArtifactDraw`, `begin_module_artifact_sim`,
     `rollback_module_artifact_sim`, W1–W6 (`EncoderStateOK`, `encoder_declaration_exact`,
     `encoder_{name,level,term}_self_only`, `encoder_tables_self_only`, `encoder_terms_self_only`,
     `write_decl_encodes`, `manifest_write_encodes`, `write_block_encodes`, `artifact_encode_sim`,
     `commit_hashed_artifact_sim`) → `commit_encodes`, R1–R9 (`import_manifest_read_sim`,
     `import_manifest_references_sim`, `import_read_tables_sim`, `import_directory_read_block_sim`,
     `import_read_directory_sim`, `import_read_level_sim`, `import_read_child_sim`,
     `import_read_terms_sim`, `import_validate_inductive_links_sim`,
     `import_block_reader_declaration_sim`, `import_read_block_sim`, `import_read_blocks_sim`,
     `import_replay_sim`, `import_open_module_artifact_sim`, `import_hashed_artifact_sim`) →
     `import_realizes` → `import_module_artifact_sim`.
   - **F (`freeze`/`thaw`/`from_image`):** `freeze_within_sim`, `freeze_sim`, `thaw_sim`,
     structural `ImageEncodesInput`, `encode_bootstrap_registry_sim`, `snapshot_encode_sim`,
     `from_image_sim`, and `load_bootstrap_mapped_sim`.
-/

namespace Layered.Stateful

open Aeneas Aeneas.Std Kernel Leap.EndStatement Layered.Sim Layered.Check
  Layered.Session

/-! ### 1. M6 ABI decoding helpers -/

/-- Convert a 32-byte Aeneas array into `Model.Digest` (`Vector UInt8 32`). -/
def digestOfArray (a : Array Std.U8 32#usize) : Model.Digest :=
  ⟨(a.val.map fun b => UInt8.ofNat b.val).toArray, by simp [a.property]⟩

/-- Convert a `List Std.U8` into `List UInt8`. -/
def bytesOfU8List (bs : List Std.U8) : List UInt8 :=
  bs.map fun b => UInt8.ofNat b.val

/-- Convert a `UInt8` into an Aeneas `Std.U8`. -/
def u8OfUInt8 (b : UInt8) : Std.U8 :=
  UScalar.ofNatCore b.toNat b.toBitVec.isLt

/-- The extraction's BLAKE3 digest (`FunsExternal.lean:1046`), returning `Model.Digest` for every
slice representable in `Usize.max`. -/
noncomputable def blake3M6 (bytes : List UInt8) : Model.Digest :=
  if h : bytes.length ≤ Usize.max then
    let bs : Slice Std.U8 := Slice.from (bytes.map u8OfUInt8) (by simpa using h)
    digestOfArray (parse.artifact.io.blake3Digest bs)
  else
    Vector.replicate 32 0

/-- Seekable in-memory byte buffer modeling `BufWriter<File>` on a fresh `Staged` temp file
(`snapshot.rs:49-91`, `flat/writer.rs:20, 79-82`) when all write/seek/flush/rename calls succeed. -/
structure ByteBuf where
  bytes : List UInt8
  pos : Nat

def ByteBuf.empty : ByteBuf := ⟨[], 0⟩

/-- Write `src` at `buf.pos`, zero-extending if `buf.pos > buf.bytes.length`, overwriting any bytes
in `[buf.pos, buf.pos + src.length)`, and advancing `pos` by `src.length`. -/
def ByteBuf.writeBytes (buf : ByteBuf) (src : List UInt8) : ByteBuf :=
  let padded := buf.bytes ++ List.replicate (buf.pos - buf.bytes.length) 0
  let out := padded.take buf.pos ++ src ++ padded.drop (buf.pos + src.length)
  ⟨out, buf.pos + src.length⟩

/-- `core::io::Write` on `ByteBuf` (`Types.lean:85-90`), parameterized by an `IoError` for position
overflow (never hit on the `.Ok` path). -/
def ByteBuf.writeInst (ioErr : core.io.error.Error) : core.io.write.Write ByteBuf where
  write buf sl :=
    let src := bytesOfU8List sl.val
    if buf.pos + src.length ≤ U64.max ∧ src.length ≤ Usize.max then
      .ok (.Ok ⟨BitVec.ofNat System.Platform.numBits src.length⟩, buf.writeBytes src)
    else
      .ok (.Err ioErr, buf)
  flush buf := .ok (.Ok (), buf)
  write_all buf sl :=
    let src := bytesOfU8List sl.val
    if buf.pos + src.length ≤ U64.max then
      .ok (.Ok (), buf.writeBytes src)
    else
      .ok (.Err ioErr, buf)

/-- `core::io::Seek` on `ByteBuf` (`Types.lean:74-79`). -/
def ByteBuf.seekInst (ioErr : core.io.error.Error) : core.io.seek.Seek ByteBuf where
  seek buf fromPos :=
    let target : Int := match fromPos with
      | .Start n => (n.val : Int)
      | .Current d => (buf.pos : Int) + d.val
      | .End d => (buf.bytes.length : Int) + d.val
    if 0 ≤ target ∧ target ≤ (U64.max : Int) then
      let p := target.toNat
      .ok (.Ok ⟨BitVec.ofNat 64 p⟩, { buf with pos := p })
    else
      .ok (.Err ioErr, buf)
  stream_position buf :=
    if buf.pos ≤ U64.max then
      .ok (.Ok ⟨BitVec.ofNat 64 buf.pos⟩, buf)
    else
      .ok (.Err ioErr, buf)

/-- Immutable `Backing` trait object carrying a mapped flat-image byte slice. -/
abbrev Backing :=
  alloc.sync.Arc (Dyn (fun _dyn => core.convert.AsRef _dyn (Slice Std.U8)))

/-- `backing` exposes the byte slice `bytes` via its pure `AsRef<[u8]>` trait object. -/
def BackingBytes (backing : Backing) (bytes : List UInt8) : Prop :=
  ∃ d, alloc.sync.Arc.deref backing = .ok d ∧
    ∃ s : Slice Std.U8, d.inst.as_ref d.value = .ok s ∧ bytesOfU8List s.val = bytes

/-- Convert an Aeneas `parse.artifact.manifest.Provenance` into `Model.Provenance`. -/
def provenanceOfRaw : parse.artifact.manifest.Provenance → Model.Provenance
  | .Source => .source
  | .StandIn => .standIn
  | .StockBootstrap => .stockBootstrap

/-- Convert an Aeneas `parse.artifact.manifest.Provenance` into `ModuleWire.Provenance`. -/
def wireProvenanceOfRaw : parse.artifact.manifest.Provenance → ModuleWire.Provenance
  | .Source => .source
  | .StandIn => .standIn
  | .StockBootstrap => .stockBootstrap

/-- Lookup in `storage.Map U32 U32` (used for `views.modules`, `views.copy_of`, `views.local`,
`views.minted`). -/
noncomputable def lookupModU32 (m : storage.Map U32 U32) (key : U32) : Result (Option U32) :=
  storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash
    core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    (core.borrow.Borrow.Blanket U32)
    PairU32U32.Insts.Leap_kernelStoragePageRecord m key

/-- Lookup in `storage.Map (Arc Str) U32` (used for `views.ordinals_by_name`,
`views.native_indices`, `env.name_map`). -/
noncomputable def lookupStrU32 (m : storage.Map (alloc.sync.Arc Str) U32) (key : Str) :
    Result (Option U32) :=
  storage.Map.get
    (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
    (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
    alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
    Str.Insts.CoreHashHash Str.Insts.CoreCmpEq
    Str.Insts.Leap_kernelStorageStableHash (core.borrow.BorrowArc Str)
    PairArcStrU32.Insts.Leap_kernelStoragePageRecord m key

/-- Lookup in `storage.Map U32 (Arc Installed)` (`views.artifacts`). -/
noncomputable def lookupArtifactMap
    (m : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)) (key : U32) :
    Result (Option (alloc.sync.Arc parse.artifact.Installed)) :=
  storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash
    core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    (core.borrow.Borrow.Blanket U32)
    PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord m key

/-- Lookup in `storage.Map U32 (Vec U32)` (`views.copies`). -/
noncomputable def lookupCopiesMap (m : storage.Map U32 (alloc.vec.Vec U32)) (key : U32) :
    Result (Option (alloc.vec.Vec U32)) :=
  storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash
    core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    (core.borrow.Borrow.Blanket U32)
    PairU32VecU32.Insts.Leap_kernelStoragePageRecord m key

/-- Lookup in `storage.Map level_ast.Univ U32` (`u.map.base`, `fr.level_map`). -/
noncomputable def lookupLevelMap (m : storage.Map level_ast.Univ U32) (key : level_ast.Univ) :
    Result (Option U32) :=
  storage.Map.get
    level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
    level_ast.Univ.Insts.Leap_kernelStorageStableHash
    level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
    level_ast.Univ.Insts.Leap_kernelStorageStableHash
    (core.borrow.Borrow.Blanket level_ast.Univ)
    PairUnivU32.Insts.Leap_kernelStoragePageRecord m key

/-- Lookup in `storage.Map env.NameKey U32` (`env.name_intern`, `fr.name_intern`). -/
noncomputable def lookupNameKeyMap (m : storage.Map env.NameKey U32) (key : env.NameKey) :
    Result (Option U32) :=
  storage.Map.get
    env.NameKey.Insts.CoreHashHash env.NameKey.Insts.CoreCmpEq
    env.NameKey.Insts.Leap_kernelStorageStableHash
    env.NameKey.Insts.CoreHashHash env.NameKey.Insts.CoreCmpEq
    env.NameKey.Insts.Leap_kernelStorageStableHash
    (core.borrow.Borrow.Blanket env.NameKey)
    PairNameKeyU32.Insts.Leap_kernelStoragePageRecord m key

/-- A raw `parse.artifact.Module` denotes `M : Model.ModuleArg` in input `s`:
`partial_axioms` entries `(ownerMod, displayName)` resolve in `s`'s view to `(ownerMod, actualName)`. -/
structure DenotesModuleArg (s : parse.Input) (raw : parse.artifact.Module)
    (M : Model.ModuleArg) : Prop where
  indexEq : UInt32.ofNat raw.index.val = M.index
  nameEq : strToUTF8? raw.«name» = some M.name
  toolchainEq : digestOfArray raw.toolchain = M.toolchain
  importsEq : raw.imports.val.map (fun imp => (UInt32.ofNat imp.module.val, digestOfArray imp.hash)) =
    M.imports
  axiomsLen : raw.partial_axioms.val.length = M.partialAxioms.length
  axiomsDen : ∀ (i : Nat) (rawPair : U32 × U32) (mPair : Model.ModIdx × Model.Name),
    raw.partial_axioms.val[i]? = some rawPair →
    M.partialAxioms[i]? = some mPair →
    UInt32.ofNat rawPair.1.val = mPair.1 ∧ DenotesName s rawPair.2 mPair.2

/-! ### 2. Relation extensions (`RepPacked`, `RepViews`, `RepM`, `RepMFailed`, `RepFrozen`) -/

/-- Flat-backed `storage.Base T` well-formedness (`storage.rs`, `storage/page_cache.rs`):
materialized values fit within `b.len`, any flat prefix/sealed bounds are ordered, and every
paged prefix index decodes cleanly via `inst.decode` and agrees with `storage.Base.get`. -/
structure FlatBaseOK {T : Type} (inst : storage.PageRecord T) (b : storage.Base T) : Prop where
  valuesLe : b.values.val.length ≤ b.len.val
  flatOK : ∀ fl, b.flat = some fl →
    fl.prefix_len.val ≤ fl.sealed_len.val ∧
    fl.sealed_len.val ≤ b.len.val ∧
    ∀ pg, fl.pages = some pg →
      pg.cache.len.val = fl.prefix_len.val ∧
      ∀ i : Usize, i.val < fl.prefix_len.val →
        ∃ v, inst.decode pg.cache.image i = .ok v ∧
          storage.Base.get inst b i = .ok (some v)

/-- Flat-backed `storage.Map K V` well-formedness (`storage.rs`, `storage/producer.rs`):
when a flat backing `fa` is present, its entry base satisfies `FlatBaseOK`, its keys are distinct,
and unshadowed lookups agree with `fa.entries`. -/
structure FlatMapOK {K V : Type} (inst : storage.PageRecord (K × V))
    (lookup : storage.Map K V → K → Result (Option V)) (m : storage.Map K V) : Prop where
  flatOK : ∀ fa, m.flat = some fa →
    FlatBaseOK inst fa.entries ∧
    ∃ entries : List (K × V),
      entries.length = fa.entries.len.val ∧
      (∀ (i : Usize) (hi : i.val < entries.length),
        storage.Base.get inst fa.entries i = .ok (some (entries[i.val]'hi))) ∧
      (entries.map Prod.fst).Nodup ∧
      (∀ k v, (k, v) ∈ entries →
        KernelModel.FiniteMap.lookup m.«local».contents k = none →
        KernelModel.FiniteMap.lookup m.removed.contents k = none →
        lookup m k = .ok (some v))

/-- Mapped `OwnerMap` well-formedness (`storage/packed.rs`): lookups through any mapped base
succeed cleanly for every name handle. -/
def OwnerMapOK (om : storage.packed.OwnerMap) : Prop :=
  ∀ n : U32,
    (∃ o, storage.packed.OwnerMap.owner om n = .ok o) ∧
    (∃ d, storage.packed.OwnerMap.declaration_row om n = .ok d)

/-- Packed `TermHints` well-formedness (`hint_index.rs`): when `packed = some hi`, its node and
name bounds fit inside `sc` and `names`, and its backing image has all 20 format-v10 sections. -/
def HintIndexOK (h : scope_backend.TermHints) (sc : scope_backend.Storage)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  ∀ hi, h.packed = some hi →
    hi.nodes.val ≤ termLen sc ∧
    hi.names.val ≤ arenaLen names ∧
    hi.image.sections.val.length = 20

/-- Packed / flat-backed physical invariant generalizing `InputUnpacked` (`stateful-layer-m6.md`
§5.1): covers flat-backed `storage::Base` across all 10 storage arenas, flat-backed `storage::Map`
across `u.map`, `name_map`, `name_intern`, and `decls`, plus `OwnerMapOK` and `HintIndexOK`. -/
structure RepPacked (s : parse.Input) (rows : U32 → Option env.Decl) : Prop where
  envRows : EnvRows s.env rows
  keys : NameKeysOK s.env
  terms : TermsPhysOK s.t
  termNames : TermNamesIn s.t s.env.names
  envNames : EnvNamesIn rows (arenaLen s.env.names)
  envHandles : EnvHandlesIn s.t rows
  quotValid : QuotKindValid rows
  unleased : Unleased s
  packedNodesBase : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord
    s.t.scope.packed.base
  extraBase : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord s.t.scope.extra.base
  levelArgsBase : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord s.t.scope.level_args.base
  wideMasksBase : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord s.t.scope.wide_masks.base
  natsBase : FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord
    s.t.scope.nats.base
  strsBase : FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord
    s.t.scope.strs.base
  freeBoundsBase : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord
    s.t.scope.free_bounds.base
  levelsBase : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord s.t.u.levels.base
  namesBase : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names.base
  nameKeysBase : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord s.env.name_keys.base
  levelMapFlat : FlatMapOK PairUnivU32.Insts.Leap_kernelStoragePageRecord
    lookupLevelMap s.t.u.map.base
  nameMapFlat : FlatMapOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord
    (fun m k => lookupStrU32 m k) s.env.name_map
  nameInternFlat : FlatMapOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord
    lookupNameKeyMap s.env.name_intern
  declsFlat : FlatMapOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord
    lookupDeclInMap s.env.decls
  ownerMapOK : OwnerMapOK s.views.owners
  hintsOK : HintIndexOK s.t.scope.hints s.t.scope s.env.names

/-- `Eq`-route immutability invariant (`stateful-layer-m6.md` §5.1, `views.rs:451, 712, 717, 888`):
once `visible_constant` resolves `Eq` inside an open view `views.current` to an installed visible
declaration `eq₀`, the local routing of `Eq` does not change while that view remains open. -/
def EqRouteImmutable (s : parse.Input) (rows : U32 → Option env.Decl) : Prop :=
  ∀ eqDisp eqActual,
    DenotesName s eqDisp `Eq →
    parse.views.Input.visible_constant s eqDisp = .ok eqActual →
    (rows eqActual).isSome →
    lookupModU32 s.views.«local» eqDisp = .ok (some eqActual) ∨
      lookupModU32 s.views.«local» eqDisp = .ok none

/-- Full view-layer simulation invariant replacing `ViewsIdle` (`stateful-layer-m6.md` §5.1):
ties `s.root` and all 23 fields of `s.views` (`ModuleViews`, `OwnerMap`, `MappedArtifactRows`,
module registry, `native_modules`/`native_indices`, `artifacts`, `owners`, active view & closures,
`installed_blocks`, `partial_definitions`, display routing `copies`/`copy_of`/`repeated`/`local`/
`minted`, and `EqRouteImmutable`) to `k : Model.KM`.
Installed rows match `k.effectiveRows`, while safe rows match `Model.logical k.toK.entries`
(`effectiveRows_safe_eq`). -/
structure RepViews (s : parse.Input) (k : Model.KM) (rows : U32 → Option env.Decl) : Prop where
  rootEq : s.root = k.isRoot
  nativesByIdx : ∀ idx : U32,
    ∃ o, parse.views.Input.native_module_name s idx = .ok o ∧
      o.bind strToUTF8? = k.nativeNameOf (UInt32.ofNat idx.val)
  nativesByName : ∀ (raw : Str) (nm : String), strToUTF8? raw = some nm →
    ∃ o, parse.views.Input.native_module_index s raw = .ok o ∧
      o.map (fun i => UInt32.ofNat i.val) = k.nativeIdxOf nm
  artifactsMatch : ∀ idx : U32,
    ∃ o, lookupArtifactMap s.views.artifacts idx = .ok o ∧
      (o.isSome ↔ (k.artifactOf (UInt32.ofNat idx.val)).isSome) ∧
      ∀ (rawArt : parse.artifact.Installed) (art : Model.Installed),
        o = some rawArt → k.artifactOf (UInt32.ofNat idx.val) = some art →
          strToUTF8? rawArt.«name» = some art.name ∧
          digestOfArray rawArt.hash = art.hash ∧
          digestOfArray rawArt.toolchain = art.toolchain ∧
          provenanceOfRaw rawArt.provenance = art.provenance ∧
          rawArt.direct.val.map (fun x => UInt32.ofNat x.val) = art.direct ∧
          ∃ cnt, storage.packed.MappedArtifactRows.declaration_count rawArt.rows = .ok cnt ∧
            cnt.val = art.rows.length ∧
            ∀ (i : Usize) (nm : Model.Name), i.val < art.rows.length →
              art.rows[i.val]? = some nm →
              ∃ h, storage.packed.MappedArtifactRows.declaration rawArt.rows i = .ok (some h) ∧
                DenotesName s h nm
  registryMatch :
    s.views.names.len = s.views.closures.len ∧
    s.views.parents.len = s.views.closures.len ∧
    s.views.identities.len = s.views.closures.len ∧
    (∀ idx : U32,
      (∃ ord : U32, lookupModU32 s.views.modules idx = .ok (some ord) ∧
        ord.val < s.views.closures.len.val) ↔
      ((k.artifactOf (UInt32.ofNat idx.val)).isSome ∨
        ∃ v, k.view = some v ∧ v.module = UInt32.ofNat idx.val)) ∧
    (∀ idx₁ idx₂ ord₁ ord₂ : U32,
      lookupModU32 s.views.modules idx₁ = .ok (some ord₁) →
      lookupModU32 s.views.modules idx₂ = .ok (some ord₂) →
      (ord₁ = ord₂ ↔ idx₁ = idx₂) ∧
      (parse.views.ModuleViews.includes s.views ord₁ ord₂ = .ok true ↔
        UInt32.ofNat idx₂.val ∈ Model.closureOfAt k (UInt32.ofNat idx₁.val))) ∧
    (∀ (idx ord : U32) (art : Model.Installed),
      lookupModU32 s.views.modules idx = .ok (some ord) →
      k.artifactOf (UInt32.ofNat idx.val) = some art →
      ∃ rawNm,
        storage.Base.get alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
          s.views.names ⟨BitVec.ofNat System.Platform.numBits ord.val⟩ = .ok (some rawNm) ∧
        strToUTF8? rawNm = some art.name ∧
        lookupStrU32 s.views.ordinals_by_name rawNm = .ok (some ord))
  ownersMatch :
    (parse.views.Input.has_unowned_declarations s = .ok false ↔ Model.NoUnowned k) ∧
    ∀ h raw r, rows h = some raw → DenotesRow s raw r →
      ∃ o, storage.packed.OwnerMap.owner s.views.owners h = .ok o ∧
        (o = none ↔ k.ownerOf r.name = none) ∧
        (∀ ord, o = some ord →
          ∃ idx : U32, lookupModU32 s.views.modules idx = .ok (some ord) ∧
            k.ownerOf r.name = some (UInt32.ofNat idx.val))
  viewMatch :
    (s.views.current = none ↔ k.view = none) ∧
    (∀ v, k.view = some v →
      ∃ curOrd idx : U32,
        s.views.current = some curOrd ∧
        UInt32.ofNat idx.val = v.module ∧
        lookupModU32 s.views.modules idx = .ok (some curOrd) ∧
        (∀ ord : U32, parse.views.ModuleViews.includes s.views curOrd ord = .ok true ↔
          ∃ mIdx : U32, lookupModU32 s.views.modules mIdx = .ok (some ord) ∧
            UInt32.ofNat mIdx.val ∈ v.closure) ∧
        (∀ imp ∈ s.views.direct_imports.val, (k.artifactOf (UInt32.ofNat imp.val)).isSome) ∧
        (s.views.installed_blocks.val.map fun blk => blk.val.length) =
          (k.entries.filter (·.owner == some v.module)).map (·.rows.length) ∧
        List.Forall₂
          (fun blk e => List.Forall₂ (fun h r => DenotesName s h r.name) blk.val e.rows)
          s.views.installed_blocks.val
          (k.entries.filter (·.owner == some v.module))) ∧
    (∀ h nm, (rows h).isSome → DenotesName s h nm →
      (parse.views.ModuleViews.visible s.views h = .ok true ↔ Model.Visible k nm))
  displayRouting :
    (∀ c disp, lookupModU32 s.views.copy_of c = .ok (some disp) →
      c.val < arenaLen s.env.names ∧ disp.val < arenaLen s.env.names ∧
      ∃ cn dn, DenotesName s c cn ∧ DenotesName s disp dn ∧ (cn = dn ∨ Model.IsCopyOf dn cn)) ∧
    (∀ disp actual, lookupModU32 s.views.«local» disp = .ok (some actual) →
      actual.val < arenaLen s.env.names ∧
      (actual = disp ∨ lookupModU32 s.views.copy_of actual = .ok (some disp)) ∧
      ((rows actual).isSome → parse.views.ModuleViews.visible s.views actual = .ok true)) ∧
    (∀ c disp, lookupModU32 s.views.minted c = .ok (some disp) →
      c.val < arenaLen s.env.names ∧ disp.val < arenaLen s.env.names) ∧
    (∀ disp cs, lookupCopiesMap s.views.copies disp = .ok (some cs) →
      ∀ c ∈ cs.val, c.val < arenaLen s.env.names)
  eqRoute : EqRouteImmutable s rows
  effectiveForward : ∀ r ∈ k.effectiveRows, ∃ h raw, rows h = some raw ∧ DenotesRow s raw r
  effectiveBackward : ∀ h raw, rows h = some raw →
    ∃ r ∈ k.effectiveRows, DenotesRow s raw r
  maskedExact : List.Forall₂
    (fun (raw : env.Decl) (m : Model.MaskedDef) =>
      DenotesRow s raw m.original ∧
      ∃ d', rows raw.«name» = some d' ∧ DenotesName s raw.«name» m.actualName ∧
        d'.kind = .Axiom ∧ d'.unsafe_ = true)
    s.views.partial_definitions.val k.masked
  fixedUnrelocated : Model.FixedNamesUnrelocated k

/-- Checkpoint mark invariant for module-layer inputs (`RepM` / `RepMFailed`): identical to
`MarkOK` in `Rep.lean` except that it uses `RepPacked` (allowing flat-backed storage) and drops
`viewsMark : m.cp.views.current = none` (since module views may be active across checkpoints,
including `begin_module_artifact`'s paired `modOuter`/`modInner` checkpoints). -/
structure MarkOKM (depth : Nat) (m : SavedMark) : Prop where
  packed : RepPacked m.inpC m.rowsC
  idle : m.inpC.jobs.val = [] ∧ m.inpC.transaction_failed = false ∧
    m.inpC.env.checking_cache = none
  baseHolder : HolderOK m.inpC.t m.inpC.env m.inpC.base_verdicts.1 m.inpC.base_verdicts.2
  owner : m.inpC.transaction = some m.cp.owner
  terms : term.Terms.checkpoint m.inpC.t = .ok m.cp.terms
  names : m.cp.names.val = arenaLen m.inpC.env.names
  memoLen : m.cp.dependencies.val = m.inpC.dependencies.len.val
  count : m.cp.count = m.inpC.count
  stringFlag : m.cp.string_package = m.inpC.string_package
  agrees : EnvAgrees m.inpC.env m.e0

/-- Module-layer transaction and checkpoint-mark invariant replacing `RepMarks` inside `RepM` /
`RepMFailed`: omits `ViewsIdle` (replaced by `RepViews`) and uses `MarkOKM` so root inputs and
active module views are satisfiable. -/
structure RepMarksM (s : parse.Input) (k : Model.KM) (g : RepGhost) (ctr : Nat) : Prop where
  mark : ∀ i m, g.marks[i]? = some m → MarkOKM (g.marks.length - 1 - i) m
  readers : IndexIdle s.names ([0#u32]) g.marks.length ∧
    IndexIdle s.levels ([0#u32]) g.marks.length ∧
    IndexIdle s.exprs ([]) g.marks.length
  transaction : s.transaction = g.marks.head?.map (·.cp.owner)
  parents : ∀ i m, g.marks[i]? = some m → m.cp.parent = g.marks[i + 1]?.map (·.cp.owner)
  owners : (g.marks.map (·.cp.owner)).Nodup ∧ ∀ m ∈ g.marks, m.cp.owner.val ≤ ctr
  journaled : EnvJournaled s.env (g.marks.reverse.map (·.e0))
  chain : (g.marks.reverse.map (·.inpC.t) ++ [s.t]).Pairwise TermsPrefix
  nameChain : (g.marks.reverse.map (·.inpC.env) ++ [s.env]).Pairwise NamesPrefix
  depUndo : ∀ m ∈ g.marks, DepUndoAt s m
  outermost : g.marks = [] → s.dependency_undo.val = []
  constant : ∀ m ∈ g.marks, m.inpC.base_verdicts = s.base_verdicts ∧
    m.inpC.root = s.root ∧ m.inpC.threads = s.threads
  model : RepMarksModel k.toK g
  markViews : ∀ i m mk, g.marks[i]? = some m → k.marks[i]? = some mk →
    m.cp.views.current.isSome = mk.view.isSome ∧
    RepViews m.inpC
      { k with
        entries := k.entries.take mk.len
        artifacts := k.artifacts.filter (fun p => p.2.1 ≤ mk.len)
        view := mk.view
        masked := mk.masked }
      m.rowsC

/-- Module-layer simulation relation for an unpoisoned input (`KM`), lifting `Rep` from
`ViewsIdle`/`InputUnpacked` to `RepViews`/`RepPacked`/`RepMarksM` (`stateful-layer-m6.md` §5.1). -/
structure RepM (s : parse.Input) (k : Model.KM) (g : RepGhost) (ctr : Nat) : Prop where
  notFailed : s.transaction_failed = false ∧ k.failed = false
  packed : RepPacked s g.rows
  partialShape : PartialShape s.env
  live : EnvOK s.t s.env synthetic.Context.LIVE g.rows
  views : RepViews s k g.rows
  marks : RepMarksM s k g ctr
  caches : RepCaches s g
  jobs : RepJobs s k.toK g

/-- Module-layer simulation relation for a poisoned input (`KM`, Flag 2a-4 forward `effectiveRows`). -/
structure RepMFailed (s : parse.Input) (k : Model.KM) (g : RepGhost) (ctr : Nat) : Prop where
  failed : s.transaction_failed = true ∧ k.failed = true
  packed : RepPacked s g.rows
  effectiveForward : ∀ r ∈ k.effectiveRows, ∃ h raw, g.rows h = some raw ∧ DenotesRow s raw r
  marks : RepMarksM s k g ctr
  caches : RepCachesFailed s
  jobs : RepJobsFailed s

/-- `Eq`, or a copy of it (`parse/views.rs:28, 744-747`). -/
def IsEqName (n : Model.Name) : Prop :=
  n = `Eq ∨ ∃ k : Nat, n = .num (.str `Eq "_leap_copy") k

/-- Every quotient row in `es` resolves its equality to `Eq` or a copy of `Eq`
(`views.rs:745-748`, `stateful-layer-m6.md` §0.2 item 4). -/
def QuotEqName (es : List Model.Entry) : Prop :=
  ∀ e ∈ es, ∀ r ∈ e.rows, ∀ qk fam eqName, r.kind = .quotient qk fam eqName → IsEqName eqName

/-- Exact M6 quotient equality invariant (`quotient.rs:47-50, 59, 245-248`, `views.rs:745-748`):
every quotient row resolves its equality to `Eq` or a copy of `Eq` in a root input, and to
exact `` `Eq `` in a non-root input. Committing writers, `writeBootstrap`, and `freeze` all have
`isRoot = false`, so `` `Eq `` transports across `φ : Model.Renaming` via `φ.fixed `Eq`. -/
def QuotEqNameM6 (k : Model.KM) : Prop :=
  ∀ e ∈ k.entries, ∀ r ∈ e.rows, ∀ qk fam eqName,
    r.kind = .quotient qk fam eqName → if k.isRoot then IsEqName eqName else eqName = `Eq

theorem QuotEqNameM6.init (isRoot : Bool) : QuotEqNameM6 (Model.KM.init isRoot) := by
  intro e he
  cases he

theorem QuotEqNameM6.toQuotEqName {k : Model.KM} (h : QuotEqNameM6 k) :
    QuotEqName (Model.checkedPrefix k.toK.entries) := by
  intro e he r hr qk fam eqName hkind
  have he' : e ∈ k.toK.entries := (List.takeWhile_prefix _).sublist.subset he
  obtain ⟨em, hem, rfl⟩ := List.mem_map.mp he'
  have hq := h em hem r hr qk fam eqName hkind
  by_cases hroot : k.isRoot = true
  · simpa [hroot] using hq
  · simp [hroot] at hq
    exact Or.inl hq

theorem QuotEqNameM6.of_loadBootstrap {kW : Model.KM} (hq : kW.Quiescent)
    (h : QuotEqNameM6 kW) (isRoot : Bool) :
    QuotEqNameM6 (kW.loadBootstrap isRoot) := by
  intro e he r hr qk fam eqName hkind
  have hqW := h e he r hr qk fam eqName hkind
  simp only [hq.2.1, Bool.false_eq_true, ↓reduceIte] at hqW
  cases isRoot
  · simpa [Model.KM.loadBootstrap] using hqW
  · simp only [Model.KM.loadBootstrap, ↓reduceIte]; exact Or.inl hqW

theorem QuotEqNameM6.of_thaw {kF : Model.FrozenK} (hq : kF.Quiescent)
    (h : QuotEqNameM6 kF) :
    QuotEqNameM6 kF.thaw := by
  intro e he r hr qk fam eqName hkind
  have hqF := h e he r hr qk fam eqName hkind
  simp only [hq.2.1, Bool.false_eq_true, ↓reduceIte] at hqF
  simpa [Model.KM.thaw] using hqF

/-- Structural base-arena equality between a sealed `storage.Base T` and an active
`verified_arena.Arena T` (`snapshot/thaw.rs`). -/
def BaseMatchesArena {T : Type} [ArenaRecord T] (inst : storage.PageRecord T)
    (b : storage.Base T) (a : verified_arena.Arena T) : Prop :=
  FlatBaseOK inst b ∧
  b.len.val = arenaLen a ∧
  ∀ i : Usize, i.val < b.len.val →
    ∃ v, storage.Base.get inst b i = .ok (some v) ∧ arenaCell a i.val = some v

/-- Frozen snapshot invariant (`stateful-layer-m6.md` §5.1): structurally ties
`snapshot.thaw.Frozen`'s `FrozenStorage`, 7 sealed tables (`levels`, `level_map`, `names`,
`name_keys`, `name_map`, `name_intern`, `decls`), `FrozenViews`, `count`, and recorded verdicts
(`HolderOK`) to quiescent `k : Model.FrozenK` and its producer input `s₀`. -/
structure RepFrozen (fr : snapshot.thaw.Frozen) (k : Model.FrozenK) (s₀ : parse.Input) : Prop where
  quiescent : k.Quiescent
  inv : Model.KM.Inv k
  countEq : fr.count = s₀.count
  packedNodes : BaseMatchesArena scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord
    fr.storage.packed s₀.t.scope.packed
  extra : BaseMatchesArena ArrayU322.Insts.Leap_kernelStoragePageRecord
    fr.storage.extra s₀.t.scope.extra
  levelArgs : BaseMatchesArena U32.Insts.Leap_kernelStoragePageRecord
    fr.storage.level_args s₀.t.scope.level_args
  wideMasks : BaseMatchesArena U64.Insts.Leap_kernelStoragePageRecord
    fr.storage.wide_masks s₀.t.scope.wide_masks
  nats : BaseMatchesArena alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord
    fr.storage.nats s₀.t.scope.nats
  strs : BaseMatchesArena alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord
    fr.storage.strs s₀.t.scope.strs
  freeBounds : BaseMatchesArena ArrayU322.Insts.Leap_kernelStoragePageRecord
    fr.storage.free_bounds s₀.t.scope.free_bounds
  hintsMatch : fr.storage.hints = s₀.t.scope.hints.packed ∧
    HintIndexOK s₀.t.scope.hints s₀.t.scope s₀.env.names
  levels : BaseMatchesArena level_ast.Univ.Insts.Leap_kernelStoragePageRecord
    fr.levels s₀.t.u.levels
  names : BaseMatchesArena alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
    fr.names s₀.env.names
  nameKeys : BaseMatchesArena env.NameKey.Insts.Leap_kernelStoragePageRecord
    fr.name_keys s₀.env.name_keys
  levelMap : FlatMapOK PairUnivU32.Insts.Leap_kernelStoragePageRecord
    lookupLevelMap fr.level_map ∧
    ∀ u id, lookupLevelMap fr.level_map u = .ok (some id) →
      id.val < fr.levels.len.val ∧
      storage.Base.get level_ast.Univ.Insts.Leap_kernelStoragePageRecord fr.levels
        ⟨BitVec.ofNat System.Platform.numBits id.val⟩ = .ok (some u)
  nameMap : FlatMapOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord
    lookupStrU32 fr.name_map ∧
    ∀ nm, lookupStrU32 fr.name_map nm = lookupStrU32 s₀.env.name_map nm
  nameIntern : FlatMapOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord
    lookupNameKeyMap fr.name_intern ∧
    ∀ nk, lookupNameKeyMap fr.name_intern nk = lookupNameKeyMap s₀.env.name_intern nk
  declsMatch : ∃ rows : U32 → Option env.Decl,
    FlatMapOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord lookupDeclInMap fr.decls ∧
    (∀ n, lookupDeclInMap fr.decls n = .ok (rows n)) ∧
    QuotKindValid rows ∧
    (∀ r ∈ k.effectiveRows, ∃ h raw, rows h = some raw ∧ DenotesRow s₀ raw r) ∧
    (∀ h raw, rows h = some raw → ∃ r ∈ k.effectiveRows, DenotesRow s₀ raw r) ∧
    RepViews { s₀ with views := fr.views } k rows ∧
    OwnerMapOK fr.views.owners
  verdictsHolder : HolderOK s₀.t s₀.env fr.verdicts.1 fr.verdicts.2

/-- Every single-process `Rep` state embeds into `RepM` at a viewless, artifact-free `KM`. -/
theorem rep_to_repM {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k) :
    ∃ km : Model.KM, km.toK = k ∧ km.isRoot = false ∧ km.view = none ∧
      km.artifacts = [] ∧ km.masked = [] ∧ RepM s km g ctr := by
  sorry

/-! ### 3. Named simulation lemmas — V (Views & naming, `stateful-layer-m6.md` §5.2) -/

/-- `Input::new_root` establishes `RepM` at `KM.init true` with empty ghost marks. -/
theorem new_root_sim {threads : NonZeroUsize} {s : parse.Input}
    (hcall : parse.Input.new_root threads = .ok s) :
    RepM s (Model.KM.init true) ⟨fun _ => none, []⟩ 0 := by
  sorry

/-- `Input::name_native_module` simulates `KM.Step.nameNative` / `nameNativeRefused`. -/
theorem name_native_module_sim {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {modIdx : U32} {modName : Str} {modStr : String}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hstr : strToUTF8? modName = some modStr)
    (hcall : parse.views.Input.name_native_module s modIdx modName = .ok (r, s')) :
    ∃ k',
      ArenasExtend s s' ∧ ArenasExtend s' s ∧
      Model.KM.Step blake3 k (.nameNative (UInt32.ofNat modIdx.val) modStr)
        (match r with | .Ok () => .ok | .Err _ => .err) k' ∧
      RepM s' k' g ctr := by
  sorry

/-- View helper V1 (`ModuleViews.add_module`): validates module/name freshness and imported
ordinals, pushes the transitive bitset closure (`union_closure`) and parents without mutating
`s.t` or `s.env`. -/
theorem add_module_sim {mv mv' : parse.views.ModuleViews} {modIdx ord : U32}
    {modName : Str} {imports : Slice U32}
    (hcall : parse.views.ModuleViews.add_module mv modIdx modName imports = .ok (.Ok ord, mv')) :
    ord.val = mv.closures.len.val ∧
    mv'.closures.len.val = mv.closures.len.val + 1 ∧
    mv'.names.len.val = mv.names.len.val + 1 := by
  sorry

/-- View helper V2a (`ModuleViews.select_partial_axioms`): replaces each `(ownerMod, displayName)`
partial definition in `closure(M) \ {M}` with an unsafe axiom in `env.decls` and records the
original `Arc<Decl>` in `partial_definitions` (`k.masked`), preserving `env.names` and `env.name_keys`
and leaving all unmasked rows unchanged. -/
theorem select_partial_axioms_sim {mv mv' : parse.views.ModuleViews}
    {ev ev' : env.Environment} {rows : U32 → Option env.Decl}
    {axioms : Slice (U32 × U32)}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrows : EnvRows ev rows) (hkeys : NameKeysOK ev)
    (hnames : EnvNamesIn rows (arenaLen ev.names))
    (hcall : parse.views.ModuleViews.select_partial_axioms mv ev axioms = .ok (r, mv', ev')) :
    ev'.names = ev.names ∧ ev'.name_keys = ev.name_keys ∧ NameKeysOK ev' ∧
    ∃ rows', EnvRows ev' rows' ∧ EnvNamesIn rows' (arenaLen ev'.names) ∧
      (∀ h, (∀ d ∈ mv'.partial_definitions.val, d.«name» ≠ h) → rows' h = rows h) ∧
      (∀ d ∈ mv'.partial_definitions.val, rows d.«name» = some d ∧
        ∃ d', rows' d.«name» = some d' ∧ d'.kind = .Axiom ∧ d'.unsafe_ = true) := by
  sorry

/-- View helper V2b (`ModuleViews.restore_partial_definitions`): drains `partial_definitions` and
restores every masked declaration back to its original `env.Decl` row in `env.decls`, recovering
the pre-masking `EnvRows ev' rows₀`. -/
theorem restore_partial_definitions_sim {mv mv' : parse.views.ModuleViews}
    {ev ev' : env.Environment} {rows₀ rows : U32 → Option env.Decl}
    (hrows : EnvRows ev rows) (hkeys : NameKeysOK ev)
    (hmask : ∀ h, (∀ d ∈ mv.partial_definitions.val, d.«name» ≠ h) → rows h = rows₀ h)
    (horig : ∀ d ∈ mv.partial_definitions.val, rows₀ d.«name» = some d)
    (hcall : parse.views.ModuleViews.restore_partial_definitions mv ev = .ok (mv', ev')) :
    ev'.names = ev.names ∧ ev'.name_keys = ev.name_keys ∧ NameKeysOK ev' ∧
    EnvRows ev' rows₀ ∧ mv'.partial_definitions.val = [] := by
  sorry

/-- View helper V3a (`parse.views.subsumes`): read-only structural/safety subsumption test
between two installed copies `a`, `b` (`same_structure` + `prop_cheap`). -/
theorem subsumes_read_only {t : term.Terms} {ev : env.Environment} {a b : U32} {res : Bool}
    (hcall : parse.views.subsumes t ev a b = .ok res) :
    res = true → ∃ da db, env.Environment.get ev a = .ok (.Ok da) ∧
      env.Environment.get ev b = .ok (.Ok db) ∧ da.params = db.params := by
  sorry

/-- View helper V3b (`ModuleViews.canonical_ranks`): read-only Kahn topological sort over the
current closure returning a positive rank for every module in `closure(current)`. -/
theorem canonical_ranks_total {mv : parse.views.ModuleViews}
    {ranks : alloc.vec.Vec Usize} {cur : U32}
    (hcur : mv.current = some cur)
    (hcall : parse.views.ModuleViews.canonical_ranks mv = .ok ranks) :
    ranks.val.length = cur.val + 1 := by
  sorry

/-- View helper V3c (`ModuleViews.select`): read-only deterministic selection of the visible copy
for one repeated display name `display`, using `subsumes` and `canonical_ranks`. -/
theorem select_one_sim {mv : parse.views.ModuleViews} {t : term.Terms} {ev : env.Environment}
    {display : U32} {ranks ranks' : Option (alloc.vec.Vec Usize)}
    {r : core.result.Result (Option U32) (error_ast.Error error.Diagnostic)}
    (hcall : parse.views.ModuleViews.select mv t ev display ranks = .ok (r, ranks')) :
    ∀ chosen, r = .Ok (some chosen) → chosen.val < arenaLen ev.names := by
  sorry

/-- View helper V3 (`ModuleViews.select_all`): chains `select_one_sim` over `mv.repeated` without
mutating `t` or `env`, establishing deterministic `local` routing and `EqRouteImmutable`. -/
theorem select_all_sim {mv mv' : parse.views.ModuleViews} {t : term.Terms} {ev : env.Environment}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcall : parse.views.ModuleViews.select_all mv t ev = .ok (r, mv')) :
    mv'.current = mv.current ∧ mv'.partial_definitions = mv.partial_definitions := by
  sorry

/-- View helper V4 (`Input.enter_module_view`): chains V1 (`add_module`), V2 (`select_partial_axioms`),
and V3 (`select_all`), opening `views.current` and updating `RepM` on `.Ok ()`, and rolling back
`restore_partial_definitions` + `current := none` + `remove_last_module` cleanly on error without
poisoning `s` (`ArenasExtend s s' ∧ ArenasExtend s' s`). -/
theorem enter_module_view_sim {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {modIdx : U32} {modName : Str} {modStr : String}
    {imports : Slice U32} {partialAxioms : Slice (U32 × U32)}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hstr : strToUTF8? modName = some modStr)
    (hcall : parse.views.Input.enter_module_view s modIdx modName imports partialAxioms = .ok (r, s')) :
    ArenasExtend s s' ∧ ArenasExtend s' s ∧
    (r = .Ok () → ∃ k' g', s'.views.current.isSome = true ∧ RepM s' k' g' ctr) ∧
    (∀ err, r = .Err err → RepM s' k g ctr) := by
  sorry

/-- `Input::enter_root_view` simulates `KM.Step.enterRootView` / `enterRootViewRefused`. -/
theorem enter_root_view_sim {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {modIdx : U32} {modName : Str} {modStr : String}
    {imports : Slice U32} {partialAxioms : Slice (U32 × U32)}
    {axioms : List (Model.ModIdx × Model.Name)}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hstr : strToUTF8? modName = some modStr)
    (hax : partialAxioms.val.length = axioms.length ∧
      ∀ (i : Nat) (p : U32 × U32) (q : Model.ModIdx × Model.Name),
        partialAxioms.val[i]? = some p → axioms[i]? = some q →
        UInt32.ofNat p.1.val = q.1 ∧ DenotesName s p.2 q.2)
    (hcall : parse.views.Input.enter_root_view s modIdx modName imports partialAxioms = .ok (r, s')) :
    ∃ k',
      ArenasExtend s s' ∧ ArenasExtend s' s ∧
      Model.KM.Step blake3 k
        (.enterRootView (UInt32.ofNat modIdx.val) modStr
          (imports.val.map fun x => UInt32.ofNat x.val) axioms)
        (match r with | .Ok () => .ok | .Err _ => .err) k' ∧
      RepM s' k' g ctr := by
  sorry

/-- View helper V5 (`Input.view_declaration_name` & `replay_declaration_name`): may intern a fresh
`_leap_copy` name (using `minted_prefix` / `relocate_minted_prefix`) and update `views.minted` /
`views.local` / `views.generation` without modifying `s.t` or `s.env.decls`. When `protect = true`
(an import root's `declaration_name`), protected/fixed names are relocated into copies; committed
and replayed native artifacts (`protect = false` + `check_relocation`) keep `Model.FixedNamesUnrelocated`.
Does not require `transaction_ready()`, so it preserves either `RepM` or `RepMFailed`. -/
theorem view_declaration_name_sim {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {n ret : U32} {protect : Bool}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k)
    (hcall : parse.views.Input.view_declaration_name s n protect = .ok (ret, s')) :
    (if k.failed then RepMFailed s' k g ctr else RepM s' k g ctr) ∧ ArenasExtend s s' := by
  sorry

/-- `Input::replay_declaration_name` (`view_declaration_name s n false`): used during artifact
directory replay (`decls.read_directory`). -/
theorem replay_declaration_name_sim {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {n ret : U32}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hcall : parse.views.Input.replay_declaration_name s n = .ok (ret, s')) :
    RepM s' k g ctr ∧ ArenasExtend s s' := by
  sorry

/-- View naming call `declaration_name` (`view_declaration_name s n s.root`): valid on both
`RepM` and `RepMFailed` (no `transaction_ready()` guard), preserving `RepM`/`RepMFailed` and
`ArenasExtend`. -/
theorem declaration_name_repM_sim {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {n ret : U32}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k)
    (hcall : parse.views.Input.declaration_name s n = .ok (ret, s')) :
    (if k.failed then RepMFailed s' k g ctr else RepM s' k g ctr) ∧ ArenasExtend s s' := by
  sorry

/-- View naming call `display_name`: valid on both `RepM` and `RepMFailed`, may intern display
prefix names while preserving `RepM`/`RepMFailed` and `ArenasExtend`. -/
theorem display_name_repM_sim {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {n ret : U32}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k)
    (hcall : parse.views.Input.display_name s n = .ok (ret, s')) :
    (if k.failed then RepMFailed s' k g ctr else RepM s' k g ctr) ∧ ArenasExtend s s' := by
  sorry

/-- Read-only view queries (`visible_constant`, `declared`, `repeated`, `view_generation`):
valid on both `RepM` and `RepMFailed`, do not mutate `s`, and reflect `RepPacked`/`RepViews`. -/
theorem view_queries_repM_sim {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr) :
    (∀ n ret, parse.views.Input.visible_constant s n = .ok ret →
      n.val < arenaLen s.env.names → ret.val < arenaLen s.env.names) ∧
    (∀ n b, parse.views.Input.declared s n = .ok b →
      ∃ vis, parse.views.Input.visible_constant s n = .ok vis ∧ (g.rows vis).isSome = b) := by
  sorry

/-- View helper V6a (`Input.check_quotient_member`): read-only verification that a quotient
primitive of `kind` (`ctor`/`lift`/`ind`) has the same module owner as its `Quot` type and is the
unique primitive of its kind for that `Quot` family (`Model.QuotUnique`). -/
theorem check_quotient_member_sim {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {quot display : U32} {kind : Str}
    (hrep : RepM s k g ctr)
    (hcall : parse.views.Input.check_quotient_member s quot kind display = .ok (.Ok ())) :
    storage.packed.OwnerMap.owner s.views.owners quot = .ok s.views.current ∧
    parse.views.Input.quotient_member s quot kind display = .ok none := by
  sorry

/-- View helper V6b (`Input.check_quotient_members`): read-only verification of `Model.QuotUnique`
across all `Quot.mk`, `Quot.lift`, and `Quot.ind` buckets (called on `load_bootstrap_mapped`). -/
theorem check_quotient_members_sim {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (hrep : RepM s k g ctr)
    (hcall : parse.views.Input.check_quotient_members s = .ok (.Ok ())) :
    Model.QuotUnique k := by
  sorry

/-- View helper V7a (`Input.register_installed`): records newly installed declarations and
generated recursors in `views.{owners, copies, copy_of, local}` while preserving `ArenasExtend`
and `RepPacked`. -/
theorem register_installed_sim {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {names types : Slice U32}
    (hp : RepPacked s rows)
    (hcall : parse.views.Input.register_installed s names types = .ok s') :
    ArenasExtend s s' ∧ RepPacked s' rows := by
  sorry

/-- View helper V7b (`Input.register_artifact_declaration`): registers one replayed artifact
declaration `(name, display)` in `views` without mutating `s.t` or `s.env`. -/
theorem register_artifact_declaration_sim {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {nm disp : U32}
    (hp : RepPacked s rows)
    (hcall : parse.views.Input.register_artifact_declaration s nm disp = .ok s') :
    s'.t = s.t ∧ s'.env = s.env ∧ RepPacked s' rows := by
  sorry

/-! ### 3b. Session calls lifted to `RepM` / `RepMFailed` (`stateful-layer-m6.md` §5.2 V) -/

/-- Draw-explicit verbatim extraction of `parse.transaction.Input.checkpoint` (`Funs.lean:105941-105952`)
with the single `CHECKPOINTS`/`next_checkpoint` draw replaced by `drawAns`. -/
def checkpointWithDraw (drawAns : Option U64) (self : parse.Input) :
    Result ((core.result.Result parse.transaction.Checkpoint (error_ast.Error error.Diagnostic)) ×
      parse.Input) := do
  let (r, self1) ← parse.Input.flush self
  match r with
  | core.result.Result.Ok _ =>
    parse.transaction.Input.checkpoint_after_flush self1 drawAns
  | core.result.Result.Err e => ok (core.result.Result.Err e, self1)

/-- Exact source pin for `checkpointWithDraw`: when the extracted `CHECKPOINTS`/`next_checkpoint`
draw returns `o`, `parse.transaction.Input.checkpoint` is identically `checkpointWithDraw o`. -/
theorem checkpoint_eq_checkpointWithDraw
    {a : core.sync.atomic.Atomic Std.U64 (core.sync.atomic.private.Align8 Std.U64)}
    {o : Option U64} (s : parse.Input)
    (hC : parse.transaction.CHECKPOINTS = .ok a)
    (hN : parse.transaction.next_checkpoint a = .ok o) :
    parse.transaction.Input.checkpoint s = checkpointWithDraw o s := by
  sorry

/-- Lifted body-level `declareReply` simulation under `RepM`:
- on `.Ok ()`, steps `KM.Step.declareIdentical`, `declareNow`, or `declareDeferred` (establishing
  `Model.DeclareViewOK` against `k.view` and recording `owner := k.view.map (·.module)` in
  `views.owners` and `views.installed_blocks`), preserving `RepM` and `QuotEqNameM6` (which allows
  copy-named quotients and `IsEqName` equality resolution on an import root, while keeping exact
  `` `Eq `` on non-root inputs);
- on `.Err _`, handles both normal `transaction_result` refusal (`KM.Step.declareRefused` →
  `RepMFailed`) and import-root `root_declaration` early refusal (`KM.Step.sessionRefusedBefore`
  leaving `s'` unpoisoned and `RepM s' k g ctr` intact). -/
theorem declare_repM_body_sim {blake3 : List UInt8 → Model.Digest}
    {reply : env.Environment → DeclMapReply}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hquot : QuotEqNameM6 k)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hcall : declareReply reply s raw = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (r = .Ok () →
        ∃ d, DenotesDeclaration s raw d ∧
          QuotEqNameM6 k' ∧
          Model.KM.Step blake3 k (.session (.declare d)) .ok k' ∧
          RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ d, Model.KM.Step blake3 k (.session (.declare d)) .err k') ∧
        (k'.failed = false → k' = k ∧ RepM s' k' g' ctr) ∧
        (k'.failed = true → k' = { k with failed := true } ∧ RepMFailed s' k' g' ctr)) := by
  sorry

/-- Source-level corollary of `declare_repM_body_sim` at `deviceReply`. -/
theorem declare_repM_sim {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hquot : QuotEqNameM6 k)
    (hcall : declaration.Input.declare s raw = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (r = .Ok () →
        ∃ d, DenotesDeclaration s raw d ∧
          QuotEqNameM6 k' ∧
          Model.KM.Step blake3 k (.session (.declare d)) .ok k' ∧
          RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ d, Model.KM.Step blake3 k (.session (.declare d)) .err k') ∧
        (k'.failed = false → k' = k ∧ RepM s' k' g' ctr) ∧
        (k'.failed = true → k' = { k with failed := true } ∧ RepMFailed s' k' g' ctr)) :=
  declare_repM_body_sim hrep hinv hquot deviceReply_arcReplyOK
    (by rw [declare_eq_deviceReply]; exact hcall)

/-- Lifted `parse.Input.flush` simulation under `RepM` (with `FlushWorkerContracts`): steps
`KM.Step.flush` / `flushRefused`, preserving `RepViews` and `RepMarksM`. -/
theorem flush_repM_sim {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hwork : FlushWorkerContracts s k.toK g)
    (hcall : parse.Input.flush s = .ok (r, s')) :
    ∃ k' g',
      Model.KM.Step blake3 k (.session .flush) (match r with | .Ok _ => .ok | .Err _ => .err) k' ∧
      ArenasExtend s s' ∧
      (r = .Ok () → k' = k.flushed ∧ ArenasExtend s' s ∧
        s'.jobs.val = [] ∧ RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err → k' = { k with failed := true } ∧ RepMFailed s' k' g' ctr) := by
  sorry

/-- Lifted `whnf_under` simulation under `RepM` (with `FlushWorkerContracts`). -/
theorem whnf_under_repM_sim {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {e : U32} {n : Usize}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hwork : FlushWorkerContracts s k.toK g)
    (hcall : parse.query.Input.whnf_under s params e n = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (∀ res, r = .Ok res →
        ∃ ps tm resTm,
          List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
          DenotesTerm s' e tm ∧ DenotesTerm s' res resTm ∧
          Model.KM.Step blake3 k (.session (.query (.whnf ps tm n.val))) (.answer (.term resTm)) k' ∧
          RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ q, Model.KM.Step blake3 k (.session (.query q)) .err k') ∧
        (k'.failed = false → RepM s' k' g' ctr) ∧
        (k'.failed = true → RepMFailed s' k' g' ctr)) := by
  sorry

/-- Lifted `infer_under` simulation under `RepM` (with `FlushWorkerContracts`). -/
theorem infer_under_repM_sim {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {e : U32} {n : Usize}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hwork : FlushWorkerContracts s k.toK g)
    (hcall : parse.query.Input.infer_under s params e n = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (∀ res, r = .Ok res →
        ∃ ps tm resTm,
          List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
          DenotesTerm s' e tm ∧ DenotesTerm s' res resTm ∧
          Model.KM.Step blake3 k (.session (.query (.infer ps tm n.val))) (.answer (.term resTm)) k' ∧
          RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ q, Model.KM.Step blake3 k (.session (.query q)) .err k') ∧
        (k'.failed = false → RepM s' k' g' ctr) ∧
        (k'.failed = true → RepMFailed s' k' g' ctr)) := by
  sorry

/-- Lifted `is_def_eq_under` simulation under `RepM` (with `FlushWorkerContracts`). -/
theorem is_def_eq_under_repM_sim {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {a b : U32} {n : Usize}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hwork : FlushWorkerContracts s k.toK g)
    (hcall : parse.query.Input.is_def_eq_under s params a b n = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (∀ eq, r = .Ok eq →
        ∃ ps ta tb,
          List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
          DenotesTerm s' a ta ∧ DenotesTerm s' b tb ∧
          Model.KM.Step blake3 k (.session (.query (.defEq ps ta tb n.val))) (.answer (.flag eq)) k' ∧
          RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ q, Model.KM.Step blake3 k (.session (.query q)) .err k') ∧
        (k'.failed = false → RepM s' k' g' ctr) ∧
        (k'.failed = true → RepMFailed s' k' g' ctr)) := by
  sorry

/-- Lifted draw-explicit `checkpoint` simulation under `RepM`: flushes (via `hwork`), pushes a
session mark recording `k.view` and `k.masked` (`KM.Step.checkpoint`), and preserves `RepM` on
`.Ok cp` or `RepM`/`RepMFailed` on `.Err`. -/
theorem checkpoint_repM_sim {blake3 : List UInt8 → Model.Digest}
    {drawAns : Option U64}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result parse.transaction.Checkpoint (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hwork : FlushWorkerContracts s k.toK g)
    (hdraw : ∀ o, drawAns = some o → ctr < o.val)
    (hcall : checkpointWithDraw drawAns s = .ok (r, s')) :
    ∃ k' g' ctr',
      ctr ≤ ctr' ∧ ArenasExtend s s' ∧
      (∀ cp, r = .Ok cp →
        drawAns = some cp.owner ∧ ctr' = cp.owner.val ∧
        Model.KM.Step blake3 k (.session .checkpoint) .ok k' ∧
        ArenasExtend s' s ∧ RepM s' k' g' ctr') ∧
      (∀ err, r = .Err err →
        ctr' = ctr ∧
        Model.KM.Step blake3 k (.session .checkpoint) .err k' ∧
        (k'.failed = false → RepM s' k' g' ctr') ∧
        (k'.failed = true → RepMFailed s' k' g' ctr')) := by
  sorry

/-- Lifted `commit_checkpoint` simulation under `RepM`: flushes (via `hwork`), verifies session
mark ownership and the `m.view = none → k.view = none` guard (`KM.Step.commit`), and preserves
`RepM` on `.Ok ()` or `RepM`/`RepMFailed` on `.Err`. `hkind` captures Rust's type-level separation
between session `Checkpoint` handles and opaque `ModuleCheckpoint` wrappers. -/
theorem commit_checkpoint_repM_sim {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {cp : parse.transaction.Checkpoint}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hwork : FlushWorkerContracts s k.toK g)
    (hkind : ∀ m ms sm srest, k.marks = m :: ms → g.marks = sm :: srest →
      sm.cp.owner = cp.owner → m.kind = .session)
    (hcall : parse.transaction.Input.commit_checkpoint s cp = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (r = .Ok () →
        Model.KM.Step blake3 k (.session .commit) .ok k' ∧
        RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        Model.KM.Step blake3 k (.session .commit) .err k' ∧
        (k'.failed = false → RepM s' k' g' ctr) ∧
        (k'.failed = true → RepMFailed s' k' g' ctr)) := by
  sorry

/-- Lifted `rollback` simulation under `RepM` / `RepMFailed`: rolls back an owned innermost
session mark (`KM.Step.rollback`), restoring `m.view`, `m.masked`, and `k.artifacts.filter`,
producing unpoisoned `RepM` on `.Ok ()` and leaving `s` untouched on `.Err`. -/
theorem rollback_repM_sim {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {cp : parse.transaction.Checkpoint}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k)
    (hkind : ∀ m ms sm srest, k.marks = m :: ms → g.marks = sm :: srest →
      sm.cp.owner = cp.owner → m.kind = .session)
    (hcall : parse.transaction.Input.rollback s cp = .ok (r, s')) :
    ∃ k' g',
      (r = .Ok () →
        Model.KM.Step blake3 k (.session .rollback) .ok k' ∧
        RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        Model.KM.Step blake3 k (.session .rollback) .err k' ∧ s' = s) := by
  sorry

/-! ### 4. Named simulation lemmas — A (Module artifacts: draw-explicit open/begin/import, rollback, W `commit_encodes`, R `import_realizes`) -/

/-- Draw-explicit verbatim extraction of `parse.artifact.Input.open_module_artifact`
(`Funs.lean:105956-106036`) with only its two `parse.transaction.Input.checkpoint` calls replaced
by `checkpointWithDraw draw₁` (outer `publication`) and `checkpointWithDraw draw₂` (inner `module`). -/
def openModuleArtifactDraw (draw₁ draw₂ : Option U64) (self : parse.Input)
    (module : parse.artifact.Module) (imports : parse.artifact.ResolvedImports) :
    Result ((core.result.Result parse.artifact.ModuleCheckpoint (error_ast.Error error.Diagnostic)) ×
      parse.Input) := do
  let r ← parse.transaction.Input.transaction_ready self
  match r with
  | core.result.Result.Ok _ =>
    let b ← parse.views.Input.in_module self
    if b
    then
      let e ←
        core.convert.IntoFrom.into
          error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str (toStr
          "kernel artifact entry requires no active module")
      ok (core.result.Result.Err e, self)
    else
      let o ← parse.views.Input.native_module_name self module.index
      let b1 ←
        core.cmp.PartialEq.ne.trait_default
          (core.option.Option.Insts.CoreCmpPartialEqOption
          (core.cmp.PartialEqShared Str.Insts.CoreCmpPartialEqStr)) o (some
          module.name)
      if b1
      then
        let e ←
          core.convert.IntoFrom.into
            error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str (toStr
            "kernel artifact entry requires its registered module name")
        ok (core.result.Result.Err e, self)
      else
        let b2 ← parse.views.Input.has_unowned_declarations self
        if b2
        then
          let e ←
            core.convert.IntoFrom.into
              error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str (toStr
              "kernel artifact input contains unowned declarations; import a bootstrap section first")
          ok (core.result.Result.Err e, self)
        else
          let (r1, self1) ← checkpointWithDraw draw₁ self
          match r1 with
          | core.result.Result.Ok val =>
            let (r2, self2) ← checkpointWithDraw draw₂ self1
            match r2 with
            | core.result.Result.Ok checkpoint =>
              let s := alloc.vec.Vec.deref imports.direct
              let (r3, self3) ←
                parse.views.Input.enter_module_view self2 module.index
                  module.name s module.partial_axioms
              match r3 with
              | core.result.Result.Ok _ =>
                ok (core.result.Result.Ok
                  {
                    module := checkpoint,
                    publication := val,
                    toolchain := module.toolchain
                  }, self3)
              | core.result.Result.Err error1 =>
                let (r4, self4) ←
                  parse.artifact.Input.rollback_module_artifact self3
                    {
                      module := checkpoint,
                      publication := val,
                      toolchain := module.toolchain
                    }
                match r4 with
                | core.result.Result.Ok _ =>
                  ok (core.result.Result.Err error1, self4)
                | core.result.Result.Err e =>
                  ok (core.result.Result.Err e, self4)
            | core.result.Result.Err error1 =>
              let (r3, self3) ← parse.transaction.Input.rollback self2 val
              match r3 with
              | core.result.Result.Ok _ =>
                ok (core.result.Result.Err error1, self3)
              | core.result.Result.Err e =>
                ok (core.result.Result.Err e, self3)
          | core.result.Result.Err e => ok (core.result.Result.Err e, self1)
  | core.result.Result.Err e => ok (core.result.Result.Err e, self)

/-- Draw-explicit verbatim extraction of `parse.artifact.Input.begin_module_artifact`
(`Funs.lean:106424-106437`) with only `open_module_artifact` replaced by
`openModuleArtifactDraw draw₁ draw₂`. -/
def beginModuleArtifactDraw (draw₁ draw₂ : Option U64) (self : parse.Input)
    (module : parse.artifact.Module) :
    Result ((core.result.Result parse.artifact.ModuleCheckpoint (error_ast.Error error.Diagnostic)) ×
      parse.Input) := do
  let r ← parse.Input.ensure_publishes self
  match r with
  | core.result.Result.Ok _ =>
    let r1 ← parse.artifact.Module.resolve_imports module self
    match r1 with
    | core.result.Result.Ok val =>
      openModuleArtifactDraw draw₁ draw₂ self module val
    | core.result.Result.Err e => ok (core.result.Result.Err e, self)
  | core.result.Result.Err e => ok (core.result.Result.Err e, self)

/-- Draw-explicit verbatim extraction of `parse.artifact.Input.import_hashed_artifact`
(`Funs.lean:106245-106329`) with only `open_module_artifact` replaced by
`openModuleArtifactDraw draw₁ draw₂`. -/
def importHashedArtifactDraw {H : Type _} (SectionHasherInst : parse.artifact.SectionHasher H)
    (draw₁ draw₂ : Option U64) (self : parse.Input) (module : parse.artifact.Module)
    (bytes : Slice Std.U8) (expected_hash : Array Std.U8 32#usize) (hasher : H) :
    Result ((core.result.Result parse.artifact.manifest.Provenance
      (error_ast.Error error.Diagnostic)) × parse.Input) := do
  let a ← SectionHasherInst.hash hasher bytes
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a expected_hash
  if b
  then
    let e ←
      core.convert.IntoFrom.into
        error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str (toStr
        "kernel artifact section hash mismatch")
    ok (core.result.Result.Err e, self)
  else
    let r ← parse.artifact.Module.resolve_imports module self
    match r with
    | core.result.Result.Ok val =>
      let reader ← parse.artifact.wire.Reader.new bytes
      let s := alloc.vec.Vec.deref val.modules
      let (r1, reader1) ← parse.artifact.manifest.read reader module s
      match r1 with
      | core.result.Result.Ok val1 =>
        let (r2, self1) ←
          openModuleArtifactDraw draw₁ draw₂ self module val
        match r2 with
        | core.result.Result.Ok val2 =>
          let (result, self2) ← parse.artifact.replay self1 reader1 module val1
          match result with
          | core.result.Result.Ok result1 =>
            let (rows, addresses) := result1
            let (r3, self3) ←
              parse.artifact.Input.commit_artifact_checkpoint self2 val2.module
            match r3 with
            | core.result.Result.Ok _ =>
              let s1 := alloc.vec.Vec.deref addresses
              let installed_rows ←
                parse.artifact.InstalledRows.from_owned self3 rows s1
              let a1 ←
                alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from
                  module.name
              let a2 ←
                lift (alloc.sync.Arc.new
                  ({
                     «name» := a1,
                     hash := expected_hash,
                     toolchain := module.toolchain,
                     provenance := val1,
                     direct := val.direct,
                     rows := installed_rows
                   } : parse.artifact.Installed))
              let m ←
                storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
                  U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
                  PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord
                  self3.views.artifacts module.index a2
              let (r4, self4) ←
                parse.artifact.Input.commit_artifact_checkpoint
                  { self3 with views := { self3.views with artifacts := m } }
                  val2.publication
              match r4 with
              | core.result.Result.Ok _ => ok (r1, self4)
              | core.result.Result.Err e =>
                ok (core.result.Result.Err e, self4)
            | core.result.Result.Err error1 =>
              let (r4, self4) ←
                parse.transaction.Input.rollback self3 val2.publication
              match r4 with
              | core.result.Result.Ok _ =>
                ok (core.result.Result.Err error1, self4)
              | core.result.Result.Err e =>
                ok (core.result.Result.Err e, self4)
          | core.result.Result.Err error1 =>
            let (r3, self3) ←
              parse.artifact.Input.rollback_module_artifact self2 val2
            match r3 with
            | core.result.Result.Ok _ =>
              ok (core.result.Result.Err error1, self3)
            | core.result.Result.Err e => ok (core.result.Result.Err e, self3)
        | core.result.Result.Err e => ok (core.result.Result.Err e, self1)
      | core.result.Result.Err _ => ok (r1, self)
    | core.result.Result.Err e => ok (core.result.Result.Err e, self)

/-- Draw-explicit verbatim extraction of `parse.artifact.io.Input.import_module_artifact`
(`Funs.lean:106334-106342`). -/
def importModuleArtifactDraw (draw₁ draw₂ : Option U64) (self : parse.Input)
    (module : parse.artifact.Module) (bytes : Slice Std.U8)
    (expected_hash : Array Std.U8 32#usize) :
    Result ((core.result.Result parse.artifact.manifest.Provenance
      (error_ast.Error error.Diagnostic)) × parse.Input) :=
  importHashedArtifactDraw parse.artifact.io.Blake3.Insts.Leap_kernelParseArtifactSectionHasher
    draw₁ draw₂ self module bytes expected_hash ()

/-- Exact source pins for the four artifact draw-explicit functions: when the extracted
`CHECKPOINTS`/`next_checkpoint` draw returns `o`, each source function equals its `*Draw o o`
transcription identically. -/
theorem open_module_artifact_eq_draw
    {a : core.sync.atomic.Atomic Std.U64 (core.sync.atomic.private.Align8 Std.U64)}
    {o : Option U64} (s : parse.Input) (m : parse.artifact.Module)
    (imps : parse.artifact.ResolvedImports)
    (hC : parse.transaction.CHECKPOINTS = .ok a)
    (hN : parse.transaction.next_checkpoint a = .ok o) :
    parse.artifact.Input.open_module_artifact s m imps =
      openModuleArtifactDraw o o s m imps := by
  sorry

theorem begin_module_artifact_eq_draw
    {a : core.sync.atomic.Atomic Std.U64 (core.sync.atomic.private.Align8 Std.U64)}
    {o : Option U64} (s : parse.Input) (m : parse.artifact.Module)
    (hC : parse.transaction.CHECKPOINTS = .ok a)
    (hN : parse.transaction.next_checkpoint a = .ok o) :
    parse.artifact.Input.begin_module_artifact s m =
      beginModuleArtifactDraw o o s m := by
  sorry

theorem import_hashed_artifact_eq_draw {H : Type _}
    (inst : parse.artifact.SectionHasher H)
    {a : core.sync.atomic.Atomic Std.U64 (core.sync.atomic.private.Align8 Std.U64)}
    {o : Option U64} (s : parse.Input) (m : parse.artifact.Module)
    (bytes : Slice Std.U8) (expected_hash : Array Std.U8 32#usize) (hasher : H)
    (hC : parse.transaction.CHECKPOINTS = .ok a)
    (hN : parse.transaction.next_checkpoint a = .ok o) :
    parse.artifact.Input.import_hashed_artifact inst s m bytes expected_hash hasher =
      importHashedArtifactDraw inst o o s m bytes expected_hash hasher := by
  sorry

theorem import_module_artifact_eq_draw
    {a : core.sync.atomic.Atomic Std.U64 (core.sync.atomic.private.Align8 Std.U64)}
    {o : Option U64} (s : parse.Input) (m : parse.artifact.Module)
    (bytes : Slice Std.U8) (expected_hash : Array Std.U8 32#usize)
    (hC : parse.transaction.CHECKPOINTS = .ok a)
    (hN : parse.transaction.next_checkpoint a = .ok o) :
    parse.artifact.io.Input.import_module_artifact s m bytes expected_hash =
      importModuleArtifactDraw o o s m bytes expected_hash := by
  sorry

/-- Draw-explicit `begin_module_artifact` flushes pending jobs (via `hwork`), opens the paired
`(modOuter, modInner)` checkpoints (`publication` at `draw₁`, `module` at `draw₂`), enters `M`'s
view, and simulates `KM.Step.beginModule` / `beginModuleRefused*`. -/
theorem begin_module_artifact_sim {blake3 : List UInt8 → Model.Digest}
    {draw₁ draw₂ : Option U64}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {r : core.result.Result parse.artifact.ModuleCheckpoint (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hwork : FlushWorkerContracts s k.toK g)
    (hmod : DenotesModuleArg s rawMod M)
    (hdraws : (∀ o₁, draw₁ = some o₁ → ctr < o₁.val) ∧
      (∀ o₁ o₂, draw₁ = some o₁ → draw₂ = some o₂ → o₁.val < o₂.val))
    (hcall : beginModuleArtifactDraw draw₁ draw₂ s rawMod = .ok (r, s')) :
    ∃ k' g' ctr',
      ctr ≤ ctr' ∧ ArenasExtend s s' ∧
      (∀ mcp, r = .Ok mcp →
        draw₁ = some mcp.publication.owner ∧ draw₂ = some mcp.module.owner ∧
        ctr' = mcp.module.owner.val ∧
        Model.KM.Step blake3 k (.beginModule M) .ok k' ∧
        ArenasExtend s' s ∧
        RepM s' k' g' ctr') ∧
      (∀ err, r = .Err err →
        ctr' = ctr ∧
        Model.KM.Step blake3 k (.beginModule M) .err k' ∧
        (k'.failed = false → RepM s' k' g' ctr') ∧
        (k'.failed = true → RepMFailed s' k' g' ctr')) := by
  sorry

/-- `rollback_module_artifact` rolls back both `modInner` and `modOuter` checkpoints, restoring
unpoisoned `RepM` at `mOut.len` (from either `RepM` or `RepMFailed`) and simulating
`KM.Step.rollbackModule` / `rollbackModuleRefused`. `hkind` captures Rust's type-level separation
of `ModuleCheckpoint` from session `Checkpoint` handles. -/
theorem rollback_module_artifact_sim {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {mcp : parse.artifact.ModuleCheckpoint}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k)
    (hkind : ∀ mIn mOut ms smIn smOut srest,
      k.marks = mIn :: mOut :: ms → g.marks = smIn :: smOut :: srest →
      smIn.cp.owner = mcp.module.owner → smOut.cp.owner = mcp.publication.owner →
      mIn.kind = .modInner ∧ mOut.kind = .modOuter)
    (hcall : parse.artifact.Input.rollback_module_artifact s mcp = .ok (r, s')) :
    ∃ k' g',
      (r = .Ok () →
        Model.KM.Step blake3 k .rollbackModule .ok k' ∧ RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        Model.KM.Step blake3 k .rollbackModule .err k' ∧ s' = s) := by
  sorry

/-- Commit-side helper: `commit_artifact_checkpoint` flushes (via `hwork`) and commits one
checkpoint, or on error rolls back that checkpoint cleanly without leaving the input poisoned. -/
theorem commit_artifact_checkpoint_sim {s s' : parse.Input} {k : Model.KM} {g : RepGhost}
    {ctr : Nat} {cp : parse.transaction.Checkpoint}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k)
    (hwork : k.failed = false → FlushWorkerContracts s k.toK g)
    (hcall : parse.artifact.Input.commit_artifact_checkpoint s cp = .ok (r, s')) :
    (r = .Ok () → ArenasExtend s s' ∧ k.toK.FlushOK) ∧
    (∀ err, r = .Err err → s'.transaction_failed = false) := by
  sorry

/-- Commit-side helper: `artifact_commit_imports` is read-only and verifies `views.current = some M.index`,
`native_module_name M.index = some M.name`, and `imports.direct = views.direct_imports`. -/
theorem artifact_commit_imports_sim {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {imports : parse.artifact.ResolvedImports}
    (hrep : RepM s k g ctr) (hmod : DenotesModuleArg s rawMod M)
    (hcall : parse.artifact.Input.artifact_commit_imports s rawMod = .ok (.Ok imports)) :
    k.nativeNameOf M.index = some M.name ∧
    (∃ v, k.view = some v ∧ v.module = M.index) ∧
    imports.direct.val.map (fun x => UInt32.ofNat x.val) = M.imports.map Prod.fst := by
  sorry

/-- Semantic invariant of an artifact `arena.Encoder` building a section for module `M` from `k`
(`stateful-layer-m6.md` §5.2 W):
- `enc.module` matches `M.index` and `enc.input` satisfies `RepM` at `k`;
- `enc.imported` holds distinct installed artifacts in `closureOf' k (M.imports.map Prod.fst)`
  matching `k.artifactOf`;
- `enc.rows.{names,levels,terms}` and the corresponding wire buffers `enc.{names,levels,terms}`
  decode via `ModuleWire` + `Model.decode{Name,Level,Term}Table` (`SELF_SLOT`-only) to the exact
  denotations of `enc.rows`;
- `enc.rows.declarations` holds the own-module declaration handles in section order, and every
  declaration reference resolves to `SELF_SLOT` (own) or `(slot, rowIdx)` matching `Model.depRowOf`. -/
structure EncoderStateOK (enc : parse.artifact.arena.Encoder) (k : Model.KM) (M : Model.ModuleArg)
    (g : RepGhost) (ctr : Nat) : Prop where
  modEq : UInt32.ofNat enc.module.val = M.index
  repInput : RepM enc.input k g ctr
  importedValid : ∀ (slot : Nat) (art : parse.artifact.Installed),
    enc.imported.val[slot]? = some art →
    ∃ (idx : Model.ModIdx) (mArt : Model.Installed),
      idx ∈ Model.closureOf' k (M.imports.map Prod.fst) ∧
      k.artifactOf idx = some mArt ∧
      strToUTF8? art.«name» = some mArt.name ∧
      digestOfArray art.hash = mArt.hash ∧
      digestOfArray art.toolchain = mArt.toolchain
  importedNodup :
    (enc.imported.val.filterMap fun art => strToUTF8? art.«name»).Nodup
  namesTableOK :
    ∃ (recs : List ModuleWire.NameRec) (decNames : Array Model.Name),
      ModuleWire.readMany enc.rows.names.val.length ModuleWire.readName
        (bytesOfU8List enc.names.bytes.val) = some (recs, []) ∧
      Model.decodeNameTable recs = some decNames ∧
      List.Forall₂ (DenotesName enc.input) enc.rows.names.val decNames.toList
  levelsTableOK :
    ∃ (nRecs : List ModuleWire.NameRec) (decNames : Array Model.Name)
      (lRecs : List ModuleWire.LevelRec) (decLevels : Array Model.ULevel),
      ModuleWire.readMany enc.rows.names.val.length ModuleWire.readName
        (bytesOfU8List enc.names.bytes.val) = some (nRecs, []) ∧
      Model.decodeNameTable nRecs = some decNames ∧
      ModuleWire.readMany enc.rows.levels.val.length ModuleWire.readLevel
        (bytesOfU8List enc.levels.bytes.val) = some (lRecs, []) ∧
      Model.decodeLevelTable decNames lRecs = some decLevels ∧
      List.Forall₂ (DenotesLevel enc.input) enc.rows.levels.val decLevels.toList
  termsTableOK :
    ∃ (nRecs : List ModuleWire.NameRec) (decNames : Array Model.Name)
      (lRecs : List ModuleWire.LevelRec) (decLevels : Array Model.ULevel)
      (tRecs : List ModuleWire.TermRec) (decTerms : Array Model.STerm),
      ModuleWire.readMany enc.rows.names.val.length ModuleWire.readName
        (bytesOfU8List enc.names.bytes.val) = some (nRecs, []) ∧
      Model.decodeNameTable nRecs = some decNames ∧
      ModuleWire.readMany enc.rows.levels.val.length ModuleWire.readLevel
        (bytesOfU8List enc.levels.bytes.val) = some (lRecs, []) ∧
      Model.decodeLevelTable decNames lRecs = some decLevels ∧
      ModuleWire.readMany enc.rows.terms.val.length ModuleWire.readTerm
        (bytesOfU8List enc.terms.bytes.val) = some (tRecs, []) ∧
      Model.decodeTermTable decLevels tRecs = some decTerms ∧
      decTerms.size = enc.rows.terms.val.length

/-- Resolve one wire declaration reference `(slot, index)` in an `Encoder`'s tables into its
concrete handle in `enc.input`. -/
def EncoderResolvesDecl (enc : parse.artifact.arena.Encoder)
    (row : parse.artifact.wire.Row) (h : U32) : Prop :=
  (row.slot = parse.artifact.wire.SELF_SLOT ∧
    enc.rows.declarations.val[row.index.val]? = some h) ∨
  (∃ art, enc.imported.val[row.slot.val]? = some art ∧
    storage.packed.MappedArtifactRows.declaration art.rows
      ⟨BitVec.ofNat System.Platform.numBits row.index.val⟩ = .ok (some h))

/-- Writer helper W1 (`writer_decl_ref_exact`, `Encoder.declaration`): preserves `EncoderStateOK`
and maps every in-module declaration to `SELF_SLOT` (`enc'.rows.declarations[index] = n`) and
every imported declaration in `closure(M) \ {M}` to `(slot, rowIdx)` in `enc'.imported[slot]`
matching `Model.depRowOf`. -/
theorem encoder_declaration_exact {enc enc' : parse.artifact.arena.Encoder}
    {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat} {n : U32}
    {r : core.result.Result parse.artifact.wire.Row (error_ast.Error error.Diagnostic)}
    (henc : EncoderStateOK enc k M g ctr)
    (hcall : parse.artifact.arena.Encoder.declaration enc n = .ok (r, enc')) :
    enc'.input = enc.input ∧
    EncoderStateOK enc' k M g ctr ∧
    ∀ row, r = .Ok row → EncoderResolvesDecl enc' row n := by
  sorry

/-- Writer helper W1a (`Encoder.name`): encodes a name tree into `enc`'s local name table,
returning a `SELF_SLOT` wire row whose index in `enc'.rows.names` is `root` and preserving
`EncoderStateOK`. -/
theorem encoder_name_self_only {enc enc' : parse.artifact.arena.Encoder}
    {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {root : U32} {row : parse.artifact.wire.Row}
    (henc : EncoderStateOK enc k M g ctr)
    (hcall : parse.artifact.arena.Encoder.name enc root = .ok (.Ok row, enc')) :
    enc'.input = enc.input ∧
    EncoderStateOK enc' k M g ctr ∧
    row.slot = parse.artifact.wire.SELF_SLOT ∧
    enc'.rows.names.val[row.index.val]? = some root := by
  sorry

/-- Writer helper W1b (`Encoder.level`): encodes a universe level DAG into `enc`'s local level
table, returning a `SELF_SLOT` wire row whose index in `enc'.rows.levels` is `root` and preserving
`EncoderStateOK`. -/
theorem encoder_level_self_only {enc enc' : parse.artifact.arena.Encoder}
    {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {root : U32} {row : parse.artifact.wire.Row}
    (henc : EncoderStateOK enc k M g ctr)
    (hcall : parse.artifact.arena.Encoder.level enc root = .ok (.Ok row, enc')) :
    enc'.input = enc.input ∧
    EncoderStateOK enc' k M g ctr ∧
    row.slot = parse.artifact.wire.SELF_SLOT ∧
    enc'.rows.levels.val[row.index.val]? = some root := by
  sorry

/-- Writer helper W1c (`Encoder.term`): encodes a term DAG in post-order into `enc`'s local term
table using `encoder_name_self_only`, `encoder_level_self_only`, and `encoder_declaration_exact`,
returning a `SELF_SLOT` wire row whose index in `enc'.rows.terms` is `root` and preserving
`EncoderStateOK`. -/
theorem encoder_term_self_only {enc enc' : parse.artifact.arena.Encoder}
    {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {root : U32} {row : parse.artifact.wire.Row}
    (henc : EncoderStateOK enc k M g ctr)
    (hcall : parse.artifact.arena.Encoder.term enc root = .ok (.Ok row, enc')) :
    enc'.input = enc.input ∧
    EncoderStateOK enc' k M g ctr ∧
    row.slot = parse.artifact.wire.SELF_SLOT ∧
    enc'.rows.terms.val[row.index.val]? = some root := by
  sorry

/-- Writer helper W2 (`encoder_tables` / `writer_tables_self_only`, `Encoder.write_tables` —
closes Finding A): emits the name and level vectors into `w` so they decode via `ModuleWire`
using `SELF_SLOT` only, matching `enc.rows.names` and `enc.rows.levels`. -/
theorem encoder_tables_self_only {enc : parse.artifact.arena.Encoder}
    {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {w w' : parse.artifact.wire.Writer}
    (henc : EncoderStateOK enc k M g ctr)
    (hcall : parse.artifact.arena.Encoder.write_tables enc w = .ok (.Ok (), w')) :
    ∃ suffix names levels decNames decLevels,
      bytesOfU8List w'.bytes.val = bytesOfU8List w.bytes.val ++ suffix ∧
      (do
        let (ns, rest) ← ModuleWire.readVec 1 ModuleWire.readName suffix
        let (ls, rest') ← ModuleWire.readVec 1 ModuleWire.readLevel rest
        guard rest'.isEmpty
        pure (ns, ls)) = some (names, levels) ∧
      Model.decodeNameTable names = some decNames ∧
      Model.decodeLevelTable decNames levels = some decLevels ∧
      List.Forall₂ (DenotesName enc.input) enc.rows.names.val decNames.toList ∧
      List.Forall₂ (DenotesLevel enc.input) enc.rows.levels.val decLevels.toList := by
  sorry

/-- Writer helper W3 (`Encoder.write_terms`): emits the first-use term DAG whose non-declaration
references (levels and child terms) decode via `ModuleWire` using `SELF_SLOT` only, while
declaration references match `EncoderResolvesDecl`, decoding via `Model.decodeTermTable` to
`decTerms` of length `enc.rows.terms.val.length`. -/
theorem encoder_terms_self_only {enc : parse.artifact.arena.Encoder}
    {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {w w' : parse.artifact.wire.Writer}
    (henc : EncoderStateOK enc k M g ctr)
    (hcall : parse.artifact.arena.Encoder.write_terms enc w = .ok (.Ok (), w')) :
    ∃ suffix terms decNames decLevels decTerms,
      bytesOfU8List w'.bytes.val = bytesOfU8List w.bytes.val ++ suffix ∧
      (do
        let (ts, rest) ← ModuleWire.readVec 1 ModuleWire.readTerm suffix
        guard rest.isEmpty
        pure ts) = some terms ∧
      (∃ nRecs lRecs,
        ModuleWire.readMany enc.rows.names.val.length ModuleWire.readName
          (bytesOfU8List enc.names.bytes.val) = some (nRecs, []) ∧
        Model.decodeNameTable nRecs = some decNames ∧
        ModuleWire.readMany enc.rows.levels.val.length ModuleWire.readLevel
          (bytesOfU8List enc.levels.bytes.val) = some (lRecs, []) ∧
        Model.decodeLevelTable decNames lRecs = some decLevels ∧
        Model.decodeTermTable decLevels terms = some decTerms ∧
        decTerms.size = enc.rows.terms.val.length) := by
  sorry

/-- Writer helper W4a (`write_decl_records`, `decls.write_decl`): encodes one declaration `d`
(denoting `r : Model.Row`) into `w`, preserving `EncoderStateOK` and appending a suffix that
decodes via `ModuleWire.readPayload` to `pl` matching `d.unsafe_`, `d.«partial»`, `d.params`,
`d.ty`, and `d.kind`. -/
theorem write_decl_encodes {enc enc' : parse.artifact.arena.Encoder}
    {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {w w' : parse.artifact.wire.Writer} {d : env.Decl} {r : Model.Row}
    (henc : EncoderStateOK enc k M g ctr)
    (hden : DenotesRow enc.input d r)
    (hcall : parse.artifact.decls.write_decl enc w d = .ok (.Ok (), enc', w')) :
    enc'.input = enc.input ∧
    EncoderStateOK enc' k M g ctr ∧
    ∃ suffix pl,
      bytesOfU8List w'.bytes.val = bytesOfU8List w.bytes.val ++ suffix ∧
      ModuleWire.readPayload suffix = some (pl, []) ∧
      pl.unsafeFlag = r.unsafeFlag ∧
      pl.partialFlag = r.partialFlag ∧
      pl.params.length = r.params.length := by
  sorry

/-- Writer helper W4b (`manifest_written`, `manifest.write`): appends `MAGIC`, `VERSION`,
`toolchain`, `provenance`, `nm`, `direct`, and `refs` so the appended suffix decodes via
`ModuleWire.readManifestPrefix` followed by `ModuleWire.readVec 36 ModuleWire.readDependency`
to the exact manifest fields. -/
theorem manifest_write_encodes {w w' : parse.artifact.wire.Writer} {nm : Str} {nmStr : String}
    {toolchain : Array Std.U8 32#usize} {prov : parse.artifact.manifest.Provenance}
    {direct refs : Slice (alloc.sync.Arc parse.artifact.Installed)}
    (hnm : strToUTF8? nm = some nmStr)
    (hcall : parse.artifact.manifest.write w nm toolchain prov direct refs = .ok (.Ok (), w')) :
    ∃ suffix hd sparse,
      bytesOfU8List w'.bytes.val = bytesOfU8List w.bytes.val ++ suffix ∧
      (do
        let (mf, rest₁) ← ModuleWire.readManifestPrefix suffix
        let (sp, rest₂) ← ModuleWire.readVec 36 ModuleWire.readDependency rest₁
        guard rest₂.isEmpty
        pure (mf, sp)) = some (hd, sparse) ∧
      hd.toolchain = digestOfArray toolchain ∧
      Model.decodeProvenance hd.tag = provenanceOfRaw prov ∧
      hd.name = nmStr ∧
      List.Forall₂
        (fun art pair => strToUTF8? art.«name» = some pair.1 ∧ digestOfArray art.hash = pair.2)
        direct.val hd.direct ∧
      List.Forall₂
        (fun art pair => strToUTF8? art.«name» = some pair.1 ∧ digestOfArray art.hash = pair.2)
        refs.val sparse := by
  sorry

/-- Writer helper W4 (`block_order`, `decls.write_block`): encodes one owned declaration block
into `dir` (one `DirBlock` with `names.val.length` members, digest `addr`, and recursor parents
recorded) and `pay` (`names.val.length` `PayloadRec`s in exact entry order), preserving
`EncoderStateOK`. -/
theorem write_block_encodes {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {M : Model.ModuleArg} {prov : parse.artifact.manifest.Provenance}
    {names : Slice U32} {addr : Array Std.U8 32#usize}
    {enc enc' : parse.artifact.arena.Encoder}
    {dir dir' pay pay' : parse.artifact.wire.Writer}
    (henc : EncoderStateOK enc k M g ctr) (hinput : enc.input = s)
    (hcall : parse.artifact.decls.write_block s names addr enc dir pay =
      .ok (.Ok (), enc', dir', pay')) :
    enc'.input = s ∧
    EncoderStateOK enc' k M g ctr ∧
    ∃ dirSuffix paySuffix blk pls,
      bytesOfU8List dir'.bytes.val = bytesOfU8List dir.bytes.val ++ dirSuffix ∧
      bytesOfU8List pay'.bytes.val = bytesOfU8List pay.bytes.val ++ paySuffix ∧
      ModuleWire.readDirBlock (wireProvenanceOfRaw prov) dirSuffix = some (blk, []) ∧
      blk.digest = digestOfArray addr ∧
      blk.members.length = names.val.length ∧
      ModuleWire.readMany names.val.length ModuleWire.readPayload paySuffix = some (pls, []) := by
  sorry

/-- Writer helper W5 (`parse.artifact.encode`): assembles `manifest_write_encodes`,
`encoder_tables_self_only`, `write_block_encodes`, and `encoder_terms_self_only` into a
writer-shaped `ASection` satisfying `SectionOf k M σ`, `Encodes σ bytes`, and `blake3 bytes = h`. -/
theorem artifact_encode_sim {H : Type} {inst : parse.artifact.SectionHasher H}
    {blake3 : List UInt8 → Model.Digest}
    {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {rawProv : parse.artifact.manifest.Provenance}
    {imports : parse.artifact.ResolvedImports}
    {blocks : Slice (alloc.vec.Vec U32)} {hasher : H}
    {sec : parse.artifact.Section} {rows : parse.artifact.arena.Rows}
    {addrs : alloc.vec.Vec (Array Std.U8 32#usize × U32)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hmod : DenotesModuleArg s rawMod M)
    (hhash : ∀ bs h, inst.hash hasher bs = .ok h →
      digestOfArray h = blake3 (bytesOfU8List bs.val))
    (hcall : parse.artifact.encode inst s rawMod rawProv imports blocks hasher =
      .ok (.Ok (sec, rows, addrs))) :
    ∃ σ : Model.ASection,
      Model.SectionOf k M σ ∧
      Model.Encodes σ (bytesOfU8List sec.bytes.val) ∧
      blake3 (bytesOfU8List sec.bytes.val) = digestOfArray sec.hash := by
  sorry

/-- Writer helper W6 (`Input.commit_hashed_artifact`): owns-check, `commit_artifact_checkpoint`
(using `hwork`), `artifact_commit_imports`, `artifact_encode_sim`, and outer `publication`
commit/rollback, parameterized by `SectionHasher H`. -/
theorem commit_hashed_artifact_sim {H : Type} {inst : parse.artifact.SectionHasher H}
    {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {mcp : parse.artifact.ModuleCheckpoint}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {rawProv : parse.artifact.manifest.Provenance} {hasher : H}
    {r : core.result.Result parse.artifact.Section (error_ast.Error error.Diagnostic)}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k)
    (hwork : k.failed = false → FlushWorkerContracts s k.toK g)
    (hmod : DenotesModuleArg s rawMod M)
    (hkind : ∀ mIn mOut ms smIn smOut srest,
      k.marks = mIn :: mOut :: ms → g.marks = smIn :: smOut :: srest →
      smIn.cp.owner = mcp.module.owner → smOut.cp.owner = mcp.publication.owner →
      mIn.kind = .modInner ∧ mOut.kind = .modOuter)
    (hhash : ∀ bs h, inst.hash hasher bs = .ok h →
      digestOfArray h = blake3 (bytesOfU8List bs.val))
    (hcall : parse.artifact.Input.commit_hashed_artifact inst s mcp rawMod rawProv hasher =
      .ok (r, s')) :
    ∃ k' g',
      (∀ sec, r = .Ok sec →
        let bytes := bytesOfU8List sec.bytes.val
        let h := digestOfArray sec.hash
        ∃ σ : Model.ASection,
          Model.SectionOf k.flushed M σ ∧ Model.Encodes σ bytes ∧ blake3 bytes = h ∧
          Model.KM.Step blake3 k (.commitModule M (provenanceOfRaw rawProv)) (.section bytes h) k' ∧
          ArenasExtend s s' ∧ RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        Model.KM.Step blake3 k (.commitModule M (provenanceOfRaw rawProv)) .err k' ∧
        (if k'.failed then RepMFailed s' k' g' ctr else RepM s' k' g' ctr)) := by
  sorry

/-- Writer lemma W (`commit_encodes`, `stateful-layer-m6.md` §5.2): instantiates
`commit_hashed_artifact_sim` with the extracted BLAKE3 section hasher `blake3M6`. -/
theorem commit_encodes
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {mcp : parse.artifact.ModuleCheckpoint}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {rawProv : parse.artifact.manifest.Provenance}
    {r : core.result.Result parse.artifact.Section (error_ast.Error error.Diagnostic)}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k)
    (hwork : k.failed = false → FlushWorkerContracts s k.toK g)
    (hmod : DenotesModuleArg s rawMod M)
    (hkind : ∀ mIn mOut ms smIn smOut srest,
      k.marks = mIn :: mOut :: ms → g.marks = smIn :: smOut :: srest →
      smIn.cp.owner = mcp.module.owner → smOut.cp.owner = mcp.publication.owner →
      mIn.kind = .modInner ∧ mOut.kind = .modOuter)
    (hcall : parse.artifact.io.Input.commit_module_artifact s mcp rawMod rawProv = .ok (r, s')) :
    ∃ k' g',
      (∀ sec, r = .Ok sec →
        let bytes := bytesOfU8List sec.bytes.val
        let h := digestOfArray sec.hash
        ∃ σ : Model.ASection,
          Model.SectionOf k.flushed M σ ∧
          Model.Encodes σ bytes ∧
          blake3M6 bytes = h ∧
          Model.KM.Step blake3M6 k (.commitModule M (provenanceOfRaw rawProv)) (.section bytes h) k' ∧
          ArenasExtend s s' ∧
          RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        Model.KM.Step blake3M6 k (.commitModule M (provenanceOfRaw rawProv)) .err k' ∧
        (if k'.failed then RepMFailed s' k' g' ctr else RepM s' k' g' ctr)) := by
  sorry

/-- Reader helper R1 (`manifest_read`, `manifest.read`): consumes `ModuleWire.readManifestPrefix`
from `rd.remaining`, verifying `MAGIC`, `VERSION`, `toolchain`, `provenance`, `module.name`, and
direct imports (names, hashes, order) against `rawMod` and `direct`. -/
theorem import_manifest_read_sim {rd rd' : parse.artifact.wire.Reader}
    {rawMod : parse.artifact.Module}
    {direct : Slice (alloc.sync.Arc parse.artifact.Installed)}
    {prov : parse.artifact.manifest.Provenance}
    (hcall : parse.artifact.manifest.read rd rawMod direct = .ok (.Ok prov, rd')) :
    ∃ hd,
      ModuleWire.readManifestPrefix (bytesOfU8List rd.remaining.val) =
        some (hd, bytesOfU8List rd'.remaining.val) ∧
      hd.toolchain = digestOfArray rawMod.toolchain ∧
      provenanceOfRaw prov = Model.decodeProvenance hd.tag ∧
      strToUTF8? rawMod.«name» = some hd.name ∧
      List.Forall₂
        (fun art pair => strToUTF8? art.«name» = some pair.1 ∧ digestOfArray art.hash = pair.2)
        direct.val hd.direct := by
  sorry

/-- Reader helper R2 (`manifest.read_references`): consumes the sparse referenced-module vector
(`ModuleWire.readVec 36 ModuleWire.readDependency`), verifying distinctness (`Nodup`), closure
membership (`closureOf' k (M.imports.map Prod.fst)`), and matching installed name, toolchain, and
hash (`RefsInstalled`). -/
theorem import_manifest_references_sim {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rd rd' : parse.artifact.wire.Reader} {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {refs : alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed)}
    (hrep : RepM s k g ctr) (hmod : DenotesModuleArg s rawMod M)
    (hcall : parse.artifact.manifest.read_references rd s rawMod = .ok (.Ok refs, rd')) :
    ∃ sparse,
      ModuleWire.readVec 36 ModuleWire.readDependency (bytesOfU8List rd.remaining.val) =
        some (sparse, bytesOfU8List rd'.remaining.val) ∧
      (sparse.map Prod.fst).Nodup ∧
      List.Forall₂
        (fun art pair =>
          ∃ idx mArt,
            idx ∈ Model.closureOf' k (M.imports.map Prod.fst) ∧
            k.artifactOf idx = some mArt ∧
            strToUTF8? art.«name» = some pair.1 ∧
            digestOfArray art.hash = pair.2 ∧
            mArt.name = pair.1 ∧ mArt.hash = pair.2 ∧ mArt.toolchain = M.toolchain)
        refs.val sparse := by
  sorry

/-- Reader helper R3 (`tables_read`, `arena.read_tables`): consumes `ModuleWire.readVec 1 readName`
and `readLevel` from `rd`, interning the decoded `SELF_SLOT`-only tables into `s` so `arows'.names`
and `arows'.levels` denote `decNames` and `decLevels`, preserving `RepPacked` and `ArenasExtend`. -/
theorem import_read_tables_sim {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {arows arows' : parse.artifact.arena.Rows}
    (hp : RepPacked s rows)
    (hcall : parse.artifact.arena.read_tables s rd imported arows = .ok (.Ok (), s', rd', arows')) :
    ArenasExtend s s' ∧ RepPacked s' rows ∧
    ∃ nRecs lRecs decNames decLevels,
      (do
        let (ns, rest₁) ← ModuleWire.readVec 1 ModuleWire.readName (bytesOfU8List rd.remaining.val)
        let (ls, rest₂) ← ModuleWire.readVec 1 ModuleWire.readLevel rest₁
        pure ((ns, ls), rest₂)) = some ((nRecs, lRecs), bytesOfU8List rd'.remaining.val) ∧
      Model.decodeNameTable nRecs = some decNames ∧
      Model.decodeLevelTable decNames lRecs = some decLevels ∧
      List.Forall₂ (DenotesName s') arows'.names.val decNames.toList ∧
      List.Forall₂ (DenotesLevel s') arows'.levels.val decLevels.toList := by
  sorry

/-- Reader helper R4a (`decls.check_relocation`): read-only check that any relocated declaration
(`name ≠ display`) is neither a `fixedNames` entry nor a protected spelling (`FixedPreserving`). -/
theorem import_check_relocation_sim {s : parse.Input} {rows : U32 → Option env.Decl}
    {disp nm : U32} {dn : Model.Name}
    (hp : RepPacked s rows) (hden : DenotesName s disp dn)
    (hcall : parse.artifact.decls.check_relocation s disp nm = .ok (.Ok ())) :
    dn ∈ Model.fixedNames → nm = disp := by
  sorry

/-- Reader helper R4b (`Directory.read_block`): consumes one `ModuleWire.readDirBlock` from `rd`,
allocating `blk.members.length` fresh, duplicate-free handles in `arows'.declarations` satisfying
`check_relocation` (fixing `fixedNames`) and parent-suffix preservation (`RecSuffixPreserving`). -/
theorem import_directory_read_block_sim {dir dir' : parse.artifact.decls.Directory}
    {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {arows arows' : parse.artifact.arena.Rows}
    {res res' : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {blkIdx : U32} {prov : parse.artifact.manifest.Provenance}
    (hp : RepPacked s rows)
    (hcall : parse.artifact.decls.Directory.read_block dir s rd imported arows res blkIdx prov =
      .ok (.Ok (), dir', s', rd', arows', res')) :
    ArenasExtend s s' ∧ RepPacked s' rows ∧
    ∃ blk : ModuleWire.DirBlock,
      ModuleWire.readDirBlock (wireProvenanceOfRaw prov) (bytesOfU8List rd.remaining.val) =
        some (blk, bytesOfU8List rd'.remaining.val) ∧
      arows'.declarations.val.length = arows.declarations.val.length + blk.members.length ∧
      (arows'.declarations.val.drop arows.declarations.val.length).Nodup ∧
      ∀ h ∈ arows'.declarations.val.drop arows.declarations.val.length,
        h.val < arenaLen s'.env.names ∧ rows h = none := by
  sorry

/-- Reader helper R4 (`directory_read`, `decls.read_directory`): consumes
`ModuleWire.readVec 37 (ModuleWire.readDirBlock tag)` from `rd`, allocating fresh duplicate-free
declaration handles in `arows'.declarations` whose denoted names `ν` satisfy `FixedPreserving`
and `RecSuffixPreserving` against `dirBlocks`. -/
theorem import_read_directory_sim {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {arows arows' : parse.artifact.arena.Rows} {prov : parse.artifact.manifest.Provenance}
    {dir : parse.artifact.decls.Directory} {decNames : Array Model.Name}
    (hp : RepPacked s rows)
    (hnames : List.Forall₂ (DenotesName s) arows.names.val decNames.toList)
    (hcall : parse.artifact.decls.read_directory s rd imported arows prov =
      .ok (.Ok dir, s', rd', arows')) :
    ArenasExtend s s' ∧ RepPacked s' rows ∧
    ∃ dirBlocks : List ModuleWire.DirBlock,
      ModuleWire.readVec 37 (ModuleWire.readDirBlock (wireProvenanceOfRaw prov))
        (bytesOfU8List rd.remaining.val) =
        some (dirBlocks, bytesOfU8List rd'.remaining.val) ∧
      arows'.declarations.val.length = (dirBlocks.map (·.members.length)).sum ∧
      arows'.declarations.val.Nodup ∧
      (∀ h ∈ arows'.declarations.val, h.val < arenaLen s'.env.names ∧ rows h = none) ∧
      ∃ ν : Nat → Model.Name,
        (∀ i h, arows'.declarations.val[i]? = some h → DenotesName s' h (ν i)) ∧
        (∀ i j, i < arows'.declarations.val.length → j < arows'.declarations.val.length →
          ν i = ν j → i = j) := by
  sorry

/-- Reader helper R5a (`arena.read_level` & `arena.read_child`): consumes one `ModuleWire.readRow`
from `rd` and resolves `SELF_SLOT` in `arows` or `slot < imported.val.length` in `imported[slot]`. -/
theorem import_read_level_sim {rd rd' : parse.artifact.wire.Reader}
    {arows : parse.artifact.arena.Rows} {imported : Slice parse.artifact.InstalledRows}
    {lvl : U32} {poly : Bool}
    (hcall : parse.artifact.arena.read_level rd arows imported = .ok (.Ok (lvl, poly), rd')) :
    ∃ wr : ModuleWire.WireRow,
      ModuleWire.readRow (bytesOfU8List rd.remaining.val) =
        some (wr, bytesOfU8List rd'.remaining.val) ∧
      ((wr.slot = Model.selfSlot ∧ arows.levels.val[wr.index.toNat]? = some lvl) ∨
        (∃ ir, imported.val[wr.slot.toNat]? = some ir ∧
          storage.packed.MappedArtifactRows.level ir
            ⟨BitVec.ofNat System.Platform.numBits wr.index.toNat⟩ = .ok (some (lvl, poly)))) := by
  sorry

theorem import_read_child_sim {rd rd' : parse.artifact.wire.Reader}
    {arows : parse.artifact.arena.Rows} {imported : Slice parse.artifact.InstalledRows}
    {needs : Slice parse.artifact.arena.Needs} {req req' : parse.artifact.arena.Needs}
    {child : U32}
    (hcall : parse.artifact.arena.read_child rd arows imported needs req =
      .ok (.Ok child, rd', req')) :
    ∃ wr : ModuleWire.WireRow,
      ModuleWire.readRow (bytesOfU8List rd.remaining.val) =
        some (wr, bytesOfU8List rd'.remaining.val) ∧
      ((wr.slot = Model.selfSlot ∧ arows.terms.val[wr.index.toNat]? = some child) ∨
        (∃ ir, imported.val[wr.slot.toNat]? = some ir ∧
          storage.packed.MappedArtifactRows.term ir
            ⟨BitVec.ofNat System.Platform.numBits wr.index.toNat⟩ = .ok (some child))) := by
  sorry

/-- Reader helper R5 (`terms_read`, `arena.read_terms`): consumes `ModuleWire.readVec 1 readTerm`
from `rd`, building `arows'.terms` so every decoded `STerm` instantiates under `(ν, deps)` to the
exact `DenotesTerm s'` of `arows'.terms`, preserving `RepPacked` and `ArenasExtend`. -/
theorem import_read_terms_sim {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {arows arows' : parse.artifact.arena.Rows}
    {declBlocks : Slice U32} {declArities : Slice Usize}
    {needs : alloc.vec.Vec parse.artifact.arena.Needs × parse.artifact.arena.Needs}
    {decLevels : Array Model.ULevel} {ν : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    (hp : RepPacked s rows)
    (hlevels : List.Forall₂ (DenotesLevel s) arows.levels.val decLevels.toList)
    (hdecls : ∀ i h, arows.declarations.val[i]? = some h → DenotesName s h (ν i))
    (hdeps : ∀ slot ir idx h, imported.val[slot]? = some ir →
      storage.packed.MappedArtifactRows.declaration ir
        ⟨BitVec.ofNat System.Platform.numBits idx⟩ = .ok (some h) →
      DenotesName s h (deps slot idx))
    (hcall : parse.artifact.arena.read_terms s rd imported arows declBlocks declArities =
      .ok (.Ok needs, s', rd', arows')) :
    ArenasExtend s s' ∧ RepPacked s' rows ∧
    ∃ tRecs decTerms,
      ModuleWire.readVec 1 ModuleWire.readTerm (bytesOfU8List rd.remaining.val) =
        some (tRecs, bytesOfU8List rd'.remaining.val) ∧
      Model.decodeTermTable decLevels tRecs = some decTerms ∧
      List.Forall₂ (fun h st => DenotesTerm s' h (st.inst ν deps))
        arows'.terms.val decTerms.toList ∧
      ∀ h ∈ arows'.terms.val, h.val < termLen s'.t.scope := by
  sorry

/-- Reader helper R6 (`links_valid`, `decls.validate_inductive_links`, `artifact/decls.rs:765-805`):
read-only verification that every member of `decls` is an inductive former, constructor, or
recursor, every constructor matches a former in `decls` with the same `params` and appears in a
former's `ctors`, and every recursor targets a former in `decls`. -/
theorem import_validate_inductive_links_sim {s : parse.Input} {decls : Slice env.Decl}
    (hcall : parse.artifact.decls.validate_inductive_links s decls = .ok (.Ok ())) :
    ∀ d ∈ decls.val,
      match d.kind with
      | .Inductive _ _ _ _ _ _ _ _ _ => True
      | .Constructor ind params _ =>
          ∃ f ∈ decls.val, f.«name» = ind ∧
            ∃ ni ctors rec refl nst all r i,
              f.kind = .Inductive params ni ctors rec refl nst all r i ∧
              d.«name» ∈ ctors.val
      | .Recursor _ _ _ _ _ _ ind =>
          ∃ f ∈ decls.val, f.«name» = ind ∧
            ∃ np ni ctors rec refl nst all r i,
              f.kind = .Inductive np ni ctors rec refl nst all r i
      | _ => False := by
  sorry

/-- Reader helper R7a (`BlockReader.declaration`): consumes one `ModuleWire.readPayload` from `rd`
without mutating `s`, producing `d` with `DeclHandlesIn s.t d` whose denotation matches
`decodeRow` instantiated at `(ν, deps)`. -/
theorem import_block_reader_declaration_sim {br : parse.artifact.decls.BlockReader}
    {s : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {grp : parse.artifact.decls.Group}
    {idx : Usize} {d : env.Decl}
    {decNames : Array Model.Name} {decLevels : Array Model.ULevel} {decTerms : Array Model.STerm}
    {ν : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    (hp : RepPacked s rows)
    (hnames : List.Forall₂ (DenotesName s) br.rows.names.val decNames.toList)
    (hlevels : List.Forall₂ (DenotesLevel s) br.rows.levels.val decLevels.toList)
    (hterms : List.Forall₂ (fun h st => DenotesTerm s h (st.inst ν deps))
      br.rows.terms.val decTerms.toList)
    (hdecls : ∀ i h, br.rows.declarations.val[i]? = some h → DenotesName s h (ν i))
    (hcall : parse.artifact.decls.BlockReader.declaration br s rd grp idx = .ok (.Ok d, rd')) :
    DeclHandlesIn s.t d ∧
    ∃ pl : ModuleWire.PayloadRec,
      ModuleWire.readPayload (bytesOfU8List rd.remaining.val) =
        some (pl, bytesOfU8List rd'.remaining.val) ∧
      ∃ dm : ModuleWire.DirMember, ∃ sr : Model.SRow,
        Model.decodeRow decNames decLevels decTerms dm pl = some sr ∧
        DenotesRow s d (sr.inst (ν idx.val) ν deps) := by
  sorry

/-- Reader helper R7 (`BlockReader.read_block`): consumes `size.val` `ModuleWire.readPayload`
records from `rd`, runs `mutual_definitions` recheck on `Group.Partial` when `has_partial_axioms`,
`validate_inductive_links` on `Group.Inductive`, and `quotient::check_replayed` on `Group.Single`
`.Quot`, installs those `size.val` rows into `rows'` (leaving existing rows unchanged), and
registers them in `s'.views`. -/
theorem import_read_block_sim {br : parse.artifact.decls.BlockReader}
    {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {grp : parse.artifact.decls.Group}
    {size start : Usize}
    (hp : RepPacked s rows)
    (hcall : parse.artifact.decls.BlockReader.read_block br s rd grp size start =
      .ok (.Ok (), s', rd')) :
    ∃ rows' pls,
      ArenasExtend s s' ∧ RepPacked s' rows' ∧
      ModuleWire.readMany size.val ModuleWire.readPayload (bytesOfU8List rd.remaining.val) =
        some (pls, bytesOfU8List rd'.remaining.val) ∧
      (∀ h raw, rows h = some raw → rows' h = some raw) ∧
      (∀ j < size.val, ∃ h d,
        br.rows.declarations.val[start.val + j]? = some h ∧ rows' h = some d) := by
  sorry

/-- Reader helper R8 (`blocks_read`, `decls.read_blocks`): chains `import_read_block_sim` over
every block in `dir`, consuming all `(dir.sizes.val.map (·.val)).sum` `ModuleWire.readPayload`
records from `rd` and installing every declaration of `arows.declarations` into `rows'`. -/
theorem import_read_blocks_sim {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {arows : parse.artifact.arena.Rows} {dir : parse.artifact.decls.Directory}
    {needs : Slice parse.artifact.arena.Needs}
    (hp : RepPacked s rows)
    (hcall : parse.artifact.decls.read_blocks s rd imported arows dir needs =
      .ok (.Ok (), s', rd')) :
    ∃ rows' pls,
      ArenasExtend s s' ∧ RepPacked s' rows' ∧
      ModuleWire.readMany ((dir.sizes.val.map (·.val)).sum) ModuleWire.readPayload
        (bytesOfU8List rd.remaining.val) =
        some (pls, bytesOfU8List rd'.remaining.val) ∧
      (∀ h raw, rows h = some raw → rows' h = some raw) ∧
      (∀ h ∈ arows.declarations.val, (rows' h).isSome) := by
  sorry

/-- Reader helper R9 (`parse.artifact.replay`): chains R2–R8, `reader.end()`, and
`literal_dependencies` on the post-manifest wire suffix of a writer-shaped section `σ` inside an
open module checkpoint, establishing `RefsInstalled`, `Realized`, and `FixedNamesUnrelocated`. -/
theorem import_replay_sim {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rd : parse.artifact.wire.Reader} {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {prov : parse.artifact.manifest.Provenance}
    {arows : parse.artifact.arena.Rows}
    {addrs : alloc.vec.Vec (Array Std.U8 32#usize × U32)}
    {σ : Model.ASection} {manifestPrefix : List UInt8}
    (hrep : RepM s k g ctr) (hmod : DenotesModuleArg s rawMod M)
    (henc : Model.Encodes σ (manifestPrefix ++ bytesOfU8List rd.remaining.val))
    (hpre : ∃ hd, ModuleWire.readManifestPrefix (manifestPrefix ++ bytesOfU8List rd.remaining.val) =
      some (hd, bytesOfU8List rd.remaining.val))
    (hprov : provenanceOfRaw prov = σ.provenance)
    (hcall : parse.artifact.replay s rd rawMod prov = .ok (.Ok (arows, addrs), s')) :
    ∃ (ν : Nat → Model.Name) (new : List Model.MEntry) (rows' : U32 → Option env.Decl),
      ArenasExtend s s' ∧ RepPacked s' rows' ∧
      Model.RefsInstalled k M σ ∧ Model.Realized k M σ ν new ∧
      (∀ e ∈ new, ∀ r ∈ e.rows, ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn r.name) := by
  sorry

/-- Reader helper R9a (`openModuleArtifactDraw`): flushes pending jobs (via `hwork`), opens
the paired `(publication, module)` checkpoints at `(draw₁, draw₂)`, and enters `M`'s view inside
`importHashedArtifactDraw`, preserving `ArenasExtend` and establishing `RepM` on `.Ok mcp` or
`RepM`/`RepMFailed` on `.Err`. -/
theorem import_open_module_artifact_sim {draw₁ draw₂ : Option U64}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost}
    {ctr : Nat} {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {imports : parse.artifact.ResolvedImports}
    {r : core.result.Result parse.artifact.ModuleCheckpoint (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hwork : FlushWorkerContracts s k.toK g)
    (hmod : DenotesModuleArg s rawMod M)
    (hdraws : (∀ o₁, draw₁ = some o₁ → ctr < o₁.val) ∧
      (∀ o₁ o₂, draw₁ = some o₁ → draw₂ = some o₂ → o₁.val < o₂.val))
    (hcall : openModuleArtifactDraw draw₁ draw₂ s rawMod imports = .ok (r, s')) :
    ∃ k' g' ctr',
      ctr ≤ ctr' ∧ ArenasExtend s s' ∧
      (∀ mcp, r = .Ok mcp →
        draw₁ = some mcp.publication.owner ∧ draw₂ = some mcp.module.owner ∧
        ctr' = mcp.module.owner.val ∧
        k.toK.FlushOK ∧ ArenasExtend s' s ∧ RepM s' k' g' ctr') ∧
      (∀ err, r = .Err err →
        ctr' = ctr ∧
        if k'.failed then RepMFailed s' k' g' ctr' else RepM s' k' g' ctr') := by
  sorry

/-- Reader helper R9b (`importHashedArtifactDraw`): verifies the section hash via `hasher`,
reads the manifest, calls `openModuleArtifactDraw` (using `hwork` and fresh `(draw₁, draw₂)`),
`replay`, and `commit_artifact_checkpoint` (rolling back cleanly via `rollback_module_artifact` on
error), establishing `RefsInstalled`, `Realized`, and `RepM` at the post-import state. -/
theorem import_hashed_artifact_sim {H : Type} {inst : parse.artifact.SectionHasher H}
    {blake3 : List UInt8 → Model.Digest}
    {draw₁ draw₂ : Option U64}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {rawBytes : Slice Std.U8} {rawHash : Array Std.U8 32#usize} {hasher : H}
    {σ : Model.ASection} {prov : parse.artifact.manifest.Provenance}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hwork : FlushWorkerContracts s k.toK g)
    (hmod : DenotesModuleArg s rawMod M)
    (hdraws : (∀ o₁, draw₁ = some o₁ → ctr < o₁.val) ∧
      (∀ o₁ o₂, draw₁ = some o₁ → draw₂ = some o₂ → o₁.val < o₂.val))
    (hhashFn : ∀ bs h, inst.hash hasher bs = .ok h →
      digestOfArray h = blake3 (bytesOfU8List bs.val))
    (hhash : blake3 (bytesOfU8List rawBytes.val) = digestOfArray rawHash)
    (henc : Model.Encodes σ (bytesOfU8List rawBytes.val))
    (hcall : importHashedArtifactDraw inst draw₁ draw₂ s rawMod rawBytes rawHash hasher =
      .ok (.Ok prov, s')) :
    ∃ (ν : Nat → Model.Name) (new : List Model.MEntry) (g' : RepGhost),
      provenanceOfRaw prov = σ.provenance ∧ k.toK.FlushOK ∧
      Model.RefsInstalled k.flushed M σ ∧ Model.Realized k.flushed M σ ν new ∧
      (∀ e ∈ new, ∀ r ∈ e.rows, ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn r.name) ∧
      ArenasExtend s s' ∧
      RepM s'
        { k.flushed with
          entries := k.flushed.entries ++ new
          artifacts := (M.index, k.flushed.entries.length + new.length,
            ⟨M.name, digestOfArray rawHash, M.toolchain, σ.provenance,
              M.imports.map Prod.fst, Model.rowNamesOf new⟩) :: k.artifacts }
        g' ctr := by
  sorry

/-- Reader lemma R (`import_realizes`, `stateful-layer-m6.md` §5.2): instantiates
`import_hashed_artifact_sim` with the extracted BLAKE3 section hasher `blake3M6`. -/
theorem import_realizes
    {draw₁ draw₂ : Option U64}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {rawBytes : Slice Std.U8} {rawHash : Array Std.U8 32#usize}
    {σ : Model.ASection} {prov : parse.artifact.manifest.Provenance}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hwork : FlushWorkerContracts s k.toK g)
    (hmod : DenotesModuleArg s rawMod M)
    (hdraws : (∀ o₁, draw₁ = some o₁ → ctr < o₁.val) ∧
      (∀ o₁ o₂, draw₁ = some o₁ → draw₂ = some o₂ → o₁.val < o₂.val))
    (hhash : blake3M6 (bytesOfU8List rawBytes.val) = digestOfArray rawHash)
    (henc : Model.Encodes σ (bytesOfU8List rawBytes.val))
    (hcall : importModuleArtifactDraw draw₁ draw₂ s rawMod rawBytes rawHash =
      .ok (.Ok prov, s')) :
    ∃ (ν : Nat → Model.Name) (new : List Model.MEntry) (g' : RepGhost),
      provenanceOfRaw prov = σ.provenance ∧
      k.toK.FlushOK ∧
      Model.RefsInstalled k.flushed M σ ∧
      Model.Realized k.flushed M σ ν new ∧
      (∀ e ∈ new, ∀ r ∈ e.rows, ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn r.name) ∧
      ArenasExtend s s' ∧
      RepM s'
        { k.flushed with
          entries := k.flushed.entries ++ new
          artifacts := (M.index, k.flushed.entries.length + new.length,
            ⟨M.name, digestOfArray rawHash, M.toolchain, σ.provenance,
              M.imports.map Prod.fst, Model.rowNamesOf new⟩) :: k.artifacts }
        g' ctr := by
  sorry

/-- Full `importModuleArtifactDraw` simulation combining `import_realizes` (R) with the DAG writer's
certified `SectionOf k_W M_W σ` and `Model.Module.ImportSound` (`deps_correspond` +
`renaming_of_partial` + `import_entries_valid`) to step `KM.Step.importModule`. -/
theorem import_module_artifact_sim
    {draw₁ draw₂ : Option U64}
    {s s' : parse.Input} {k kW : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M MW : Model.ModuleArg}
    {rawBytes : Slice Std.U8} {rawHash : Array Std.U8 32#usize}
    {σ : Model.ASection}
    {r : core.result.Result parse.artifact.manifest.Provenance (error_ast.Error error.Diagnostic)}
    {secOfHash : Model.Digest → Option Model.ASection}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hwork : FlushWorkerContracts s k.toK g)
    (hinvW : Model.KM.Inv kW)
    (hcertR : Model.ArtifactsCertified secOfHash k)
    (hcertW : Model.ArtifactsCertified secOfHash kW)
    (hmod : DenotesModuleArg s rawMod M)
    (hdraws : (∀ o₁, draw₁ = some o₁ → ctr < o₁.val) ∧
      (∀ o₁ o₂, draw₁ = some o₁ → draw₂ = some o₂ → o₁.val < o₂.val))
    (hsecW : Model.SectionOf kW MW σ)
    (hhash : blake3M6 (bytesOfU8List rawBytes.val) = digestOfArray rawHash)
    (henc : Model.Encodes σ (bytesOfU8List rawBytes.val))
    (hsecH : secOfHash (digestOfArray rawHash) = some σ)
    (hcall : importModuleArtifactDraw draw₁ draw₂ s rawMod rawBytes rawHash = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (∀ prov, r = .Ok prov →
        Model.KM.Step blake3M6 k (.importModule M (bytesOfU8List rawBytes.val) (digestOfArray rawHash))
          .ok k' ∧
        RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        Model.KM.Step blake3M6 k (.importModule M (bytesOfU8List rawBytes.val) (digestOfArray rawHash))
          .err k' ∧
        (k'.failed = false → RepM s' k' g' ctr) ∧
        (k'.failed = true → RepMFailed s' k' g' ctr)) := by
  sorry

/-! ### 5. Named simulation lemmas — F (`freeze_within` / `freeze` / `thaw` / `from_image`, `stateful-layer-m6.md` §5.2) -/

/-- Freeze helper F1a (`native.record`): calls `native.authorized` for each visible native
operation, preserving `TermsPhysOK`, `TermNamesIn`, `TermsCellsEq` (covering packed nodes,
metadata, and levels via rewind), and `HolderOK`. -/
theorem native_record_phys_frame {rows : U32 → Option env.Decl}
    {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {vs vs' : NativeVerdicts} {ops : Slice U32}
    (ht : TermsPhysOK t) (hn : TermNamesIn t ev.names)
    (hrows : EnvRows ev rows) (hen : EnvNamesIn rows (arenaLen ev.names))
    (hkeys : NameKeysOK ev) (hctx : ContextNamesIn ctx ev.names)
    (hhold : HolderOK t ev ctx.known vs)
    (hcall : native.record t ev ctx vs ops = .ok (t', vs')) :
    TermsPhysOK t' ∧ TermNamesIn t' ev.names ∧
    TermsCellsEq t' t ∧
    HolderOK t' ev ctx.known vs' := by
  sorry

/-- Freeze helper F1b (`Frozen.renew_pages`): replaces only shared image page caches without
changing any logical record, preserving `RepFrozen fr k s₀`. -/
theorem frozen_renew_pages_eq {fr fr' : snapshot.thaw.Frozen} {k : Model.FrozenK} {s₀ : parse.Input}
    (hfr : RepFrozen fr k s₀)
    (hcall : snapshot.thaw.Frozen.renew_pages fr = .ok fr') :
    RepFrozen fr' k s₀ := by
  sorry

/-- Freeze/thaw helper F1c (`env.Environment.from_loaded`): builds a fresh unleased `Environment`
from frozen/loaded bases and maps, establishing `EnvRows`, `NameKeysOK`, `EnvNamesIn`, and
empty transaction journals. -/
theorem env_from_loaded_ok {names : verified_arena.Arena (alloc.sync.Arc Str)}
    {nameKeys : verified_arena.Arena env.NameKey}
    {nameMap : storage.Map (alloc.sync.Arc Str) U32}
    {nameIntern : storage.Map env.NameKey U32}
    {decls : storage.Map U32 (alloc.sync.Arc env.Decl)}
    {ev : env.Environment} {rows : U32 → Option env.Decl}
    (hdecls : ∀ n, lookupDeclInMap decls n = .ok (rows n))
    (hcall : env.Environment.from_loaded names nameKeys nameMap nameIntern decls = .ok ev) :
    EnvRows ev rows ∧ ev.names = names ∧ ev.name_keys = nameKeys := by
  sorry

/-- Freeze helper F1 (`snapshot.thaw.freeze_within`): checks `ensure_quiescent`, `in_module`,
and lease absence before sealing; records visible native verdicts via `native_record_phys_frame`;
seals storage/tables/views and optionally calls `frozen_renew_pages_eq`. Accepts either `RepM`
or `RepMFailed` (a poisoned input is refused by `ensure_quiescent`, returning `s` unchanged). -/
theorem freeze_within_sim {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {budget : Usize}
    {r : core.result.Result (alloc.sync.Arc snapshot.thaw.Frozen)
      (core.io.error.Error × parse.Input)}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k)
    (hcall : snapshot.thaw.freeze_within s budget = .ok r) :
    (∀ fr, r = .Ok fr → k.failed = false ∧ k.Quiescent ∧ RepFrozen fr k s) ∧
    (∀ err s', r = .Err (err, s') →
      (if k.failed then RepMFailed s' k g ctr else RepM s' k g ctr) ∧
      ArenasExtend s s' ∧ ArenasExtend s' s) := by
  sorry

/-- `snapshot.thaw.freeze`: delegates to `freeze_within` (`pages::LIMIT`). Accepts either `RepM`
or `RepMFailed`: on `.Ok fr`, guarantees `k.failed = false ∧ k.Quiescent ∧ RepFrozen fr k s`;
on `.Err (_, s')`, returns the input with `RepM`/`RepMFailed` and exact arenas intact. -/
theorem freeze_sim {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result (alloc.sync.Arc snapshot.thaw.Frozen)
      (core.io.error.Error × parse.Input)}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k)
    (hcall : snapshot.thaw.freeze s = .ok r) :
    (∀ fr, r = .Ok fr → k.failed = false ∧ k.Quiescent ∧ RepFrozen fr k s) ∧
    (∀ err s', r = .Err (err, s') →
      (if k.failed then RepMFailed s' k g ctr else RepM s' k g ctr) ∧
      ArenasExtend s s' ∧ ArenasExtend s' s) := by
  sorry

/-- `snapshot.thaw.thaw`: from structural `RepFrozen fr k s₀` produces a fresh unpoisoned
`parse.Input` satisfying `RepM s' k.thaw g' 0` with `TermsCellsEq` and `NamesCellsEq` agreeing
with `s₀`. -/
theorem thaw_sim {fr : alloc.sync.Arc snapshot.thaw.Frozen} {k : Model.FrozenK} {s₀ : parse.Input}
    {threads : NonZeroUsize} {s' : parse.Input}
    (hfr : RepFrozen fr k s₀)
    (hcall : snapshot.thaw.thaw fr threads = .ok s') :
    ∃ g', TermsCellsEq s'.t s₀.t ∧ NamesCellsEq s'.env s₀.env ∧ RepM s' k.thaw g' 0 := by
  sorry

/-- Structural record-level encoding invariant relating an immutable format-v10 flat `Image` to
the quiescent source input `s₀` it was encoded from (`snapshot.encode.encode`, `stateful-layer-m6.md`
§5.2 I): `img.count = s₀.count`, all 20 format-v10 sections are present, and `PageRecord.decode`
across the packed term arenas, levels, names, name keys, and declaration catalogue agrees cell-for-
cell with `s₀`. -/
structure ImageEncodesInput (img : flat.Image) (s₀ : parse.Input) : Prop where
  countEq : img.count = s₀.count
  sectionsLen : img.sections.val.length = 20
  packedNodesEq : ∀ i : Usize, i.val < arenaLen s₀.t.scope.packed →
    ∃ v, scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord.decode img i = .ok v ∧
      arenaCell s₀.t.scope.packed i.val = some v
  extraEq : ∀ i : Usize, i.val < arenaLen s₀.t.scope.extra →
    ∃ v, ArrayU322.Insts.Leap_kernelStoragePageRecord.decode img i = .ok v ∧
      arenaCell s₀.t.scope.extra i.val = some v
  levelArgsEq : ∀ i : Usize, i.val < arenaLen s₀.t.scope.level_args →
    ∃ v, U32.Insts.Leap_kernelStoragePageRecord.decode img i = .ok v ∧
      arenaCell s₀.t.scope.level_args i.val = some v
  wideMasksEq : ∀ i : Usize, i.val < arenaLen s₀.t.scope.wide_masks →
    ∃ v, U64.Insts.Leap_kernelStoragePageRecord.decode img i = .ok v ∧
      arenaCell s₀.t.scope.wide_masks i.val = some v
  natsEq : ∀ i : Usize, i.val < arenaLen s₀.t.scope.nats →
    ∃ v, alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord.decode img i = .ok v ∧
      arenaCell s₀.t.scope.nats i.val = some v
  strsEq : ∀ i : Usize, i.val < arenaLen s₀.t.scope.strs →
    ∃ v, alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord.decode img i = .ok v ∧
      arenaCell s₀.t.scope.strs i.val = some v
  freeBoundsEq : ∀ i : Usize, i.val < arenaLen s₀.t.scope.free_bounds →
    ∃ v, ArrayU322.Insts.Leap_kernelStoragePageRecord.decode img i = .ok v ∧
      arenaCell s₀.t.scope.free_bounds i.val = some v
  levelsEq : ∀ i : Usize, i.val < arenaLen s₀.t.u.levels →
    ∃ v, level_ast.Univ.Insts.Leap_kernelStoragePageRecord.decode img i = .ok v ∧
      arenaCell s₀.t.u.levels i.val = some v
  namesEq : ∀ i : Usize, i.val < arenaLen s₀.env.names →
    ∃ v, alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord.decode img i = .ok v ∧
      arenaCell s₀.env.names i.val = some v
  nameKeysEq : ∀ i : Usize, i.val < arenaLen s₀.env.name_keys →
    ∃ v, env.NameKey.Insts.Leap_kernelStoragePageRecord.decode img i = .ok v ∧
      arenaCell s₀.env.name_keys i.val = some v
  declsEq : ∃ n : Nat,
    (∀ i : Usize, i.val < n →
      ∃ k d, PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord.decode img i = .ok (k, d) ∧
        lookupDeclInMap s₀.env.decls k = .ok (some d)) ∧
    (∀ k d, lookupDeclInMap s₀.env.decls k = .ok (some d) →
      ∃ i : Usize, i.val < n ∧
        PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord.decode img i = .ok (k, d))

/-- Bootstrap registry encoder (`parse.artifact.io.bootstrap.encode_bootstrap_registry`):
serializes `s`'s quiescent module views and artifact registry for `(sections, toolchain)` without
mutating `s`, establishing `Model.NoUnowned k ∧ Model.SectionsMatch k secs tc`. -/
theorem encode_bootstrap_registry_sim {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawSecs : Slice (U32 × Array Std.U8 32#usize)} {rawTc : Array Std.U8 32#usize}
    {reg : alloc.vec.Vec Std.U8}
    (hrep : RepM s k g ctr) (hq : k.Quiescent)
    (hcall : parse.artifact.io.bootstrap.encode_bootstrap_registry s rawSecs rawTc = .ok (.Ok reg)) :
    Model.NoUnowned k ∧
    Model.SectionsMatch k
      (rawSecs.val.map fun p => (UInt32.ofNat p.1.val, digestOfArray p.2))
      (digestOfArray rawTc) := by
  sorry

/-- Snapshot writer (`snapshot.encode.encode` on `ByteBuf`, `stateful-layer-m6.md` §5.2 I):
encodes a quiescent `RepM` input (via either the fresh 20-section or `shared_base_image` extending
path) so that any `flat.Image.load` over a `Backing` exposing `buf.bytes` satisfies
`ImageEncodesInput img s`. -/
theorem snapshot_encode_sim {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {bootstrap : Slice Std.U8} {src : U64 × U64} {ioErr : core.io.error.Error} {buf : ByteBuf}
    (hrep : RepM s k g ctr) (hq : k.Quiescent)
    (hcall : snapshot.encode.encode (ByteBuf.writeInst ioErr) (ByteBuf.seekInst ioErr)
      s bootstrap src ByteBuf.empty = .ok (.Ok buf)) :
    ∀ (backing : Backing) (img : flat.Image),
      BackingBytes backing buf.bytes →
      flat.Image.load backing src = .ok (.Ok img) →
      ImageEncodesInput img s := by
  sorry

/-- Bootstrap image helper (`snapshot.thaw.from_image`): decodes a flat image satisfying
structural `ImageEncodesInput img s₀` (from a quiescent `RepM s₀ k₀ g₀ ctr₀` producer) into a fresh
`parse.Input` satisfying `RepPacked s' g₀.rows`, `TermsCellsEq`, `NamesCellsEq`,
`s'.transaction_failed = false`, `s'.transaction = none`, and `s'.jobs.val = []`. -/
theorem from_image_sim {img : alloc.sync.Arc flat.Image} {s₀ s' : parse.Input}
    {k₀ : Model.KM} {g₀ : RepGhost} {ctr₀ : Nat} {threads : NonZeroUsize}
    (hrep₀ : RepM s₀ k₀ g₀ ctr₀) (hq₀ : k₀.Quiescent)
    (henc : ImageEncodesInput img s₀)
    (hcall : snapshot.thaw.from_image img threads = .ok (.Ok s')) :
    RepPacked s' g₀.rows ∧ TermsCellsEq s'.t s₀.t ∧ NamesCellsEq s'.env s₀.env ∧
      s'.transaction_failed = false ∧ s'.transaction = none ∧ s'.jobs.val = [] := by
  sorry

/-- Bootstrap registry decoder (`parse.artifact.io.bootstrap.decode_bootstrap_registry`) paired
with `check_quotient_members` inside `load_bootstrap_mapped{,_root}`: restores `RepViews` for
`k₀.loadBootstrap isRoot` on the decoded input `s'`. -/
theorem load_bootstrap_mapped_sim {s₀ s' : parse.Input} {k₀ : Model.KM} {g₀ : RepGhost}
    {ctr₀ : Nat} {backing : Backing}
    {rawSecs : Slice (U32 × Array Std.U8 32#usize)} {rawTc : Array Std.U8 32#usize}
    {reg : alloc.vec.Vec Std.U8} {hreg : reg.val.length ≤ Usize.max}
    {ioErr : core.io.error.Error} {buf : ByteBuf}
    {threads : NonZeroUsize} (isRoot : Bool)
    (hrep₀ : RepM s₀ k₀ g₀ ctr₀) (hq₀ : k₀.Quiescent)
    (hregEnc : parse.artifact.io.bootstrap.encode_bootstrap_registry s₀ rawSecs rawTc = .ok (.Ok reg))
    (himgEnc : snapshot.encode.encode (ByteBuf.writeInst ioErr) (ByteBuf.seekInst ioErr)
      s₀ (Slice.from reg.val hreg) (0#u64, 0#u64) ByteBuf.empty = .ok (.Ok buf))
    (hback : BackingBytes backing buf.bytes)
    (hload : (if isRoot then snapshot.load_bootstrap_mapped_root else snapshot.load_bootstrap_mapped)
      backing rawSecs rawTc threads = .ok (.Ok s')) :
    ∃ g', TermsCellsEq s'.t s₀.t ∧ NamesCellsEq s'.env s₀.env ∧
      RepM s' (k₀.loadBootstrap isRoot) g' 0 := by
  sorry

end Layered.Stateful
