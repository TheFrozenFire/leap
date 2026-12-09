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
2. Relation extensions (§5.1): `RepPacked` (generalizing `InputUnpacked` to flat-backed maps/bases),
   `EqRouteImmutable`, `RepViews` (replacing `ViewsIdle` across all `ModuleViews` + `OwnerMap` +
   `MappedArtifactRows` fields), `RepM` / `RepMFailed`, `RepFrozen`, and `rep_to_repM`.
3. Named simulation lemmas (§5.2):
   - **V (Views & naming):** `new_root_sim`, `name_native_module_sim`, `add_module_sim`,
     `select_partial_axioms_sim`, `restore_partial_definitions_sim`, `select_all_sim`,
     `enter_module_view_sim`, `enter_root_view_sim`, `view_declaration_name_sim`,
     `replay_declaration_name_sim`, `check_quotient_member_sim`, `check_quotient_members_sim`,
     `register_installed_sim`, `register_artifact_declaration_sim`, and the six view/naming
     operations (`visible_constant`, `declaration_name`, `declared`, `display_name`, `repeated`,
     `view_generation`, valid on both `RepM` and `RepMFailed`).
   - **A (Artifacts — W & R):** `begin_module_artifact_sim`, `rollback_module_artifact_sim`,
     W1–W5 (`commit_artifact_checkpoint_sim`, `artifact_commit_imports_sim`,
     `encoder_declaration_exact`, `encoder_tables_self_only`, `encoder_terms_self_only`,
     `write_block_encodes`, `artifact_encode_sim`) → `commit_encodes` (accepting `RepM` or
     `RepMFailed`), R1–R9 (`import_manifest_read_sim`, `import_manifest_references_sim`,
     `import_read_tables_sim`, `import_read_directory_sim`, `import_read_terms_sim`,
     `import_validate_inductive_links_sim`, `import_read_block_sim`, `import_read_blocks_sim`,
     `import_replay_sim`) → `import_realizes` → `import_module_artifact_sim`.
   - **F (`freeze`/`thaw`/`from_image`):** `freeze_within_sim`, `freeze_sim` (accepting `RepM`
     or `RepMFailed`), `thaw_sim`, and `from_image_sim`.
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

/-- Packed / flat-backed physical invariant generalizing `InputUnpacked` (§5.1):
covers flat-backed `storage::Map`, `Base`, `OwnerMap`, `MappedArtifactRows`, and `HintIndex`
alongside local overlays and mapped-page read laws (`storage/page_cache.rs`, `flat.rs`). -/
structure RepPacked (s : parse.Input) (rows : U32 → Option env.Decl) : Prop where
  envRows : EnvRows s.env rows
  keys : NameKeysOK s.env
  terms : TermsPhysOK s.t
  termNames : TermNamesIn s.t s.env.names
  envNames : EnvNamesIn rows (arenaLen s.env.names)
  envHandles : EnvHandlesIn s.t rows
  quotValid : QuotKindValid rows
  unleased : Unleased s

/-- `Eq`-route immutability invariant (`stateful-layer-m6.md` §5.1, `views.rs:451, 712, 717, 888`):
once `visible_constant` resolves `Eq` inside an open view `views.current` to an installed visible
declaration `eq₀`, the local routing of `Eq` does not change while that view remains open. -/
def EqRouteImmutable (s : parse.Input) (rows : U32 → Option env.Decl) : Prop :=
  ∀ eqDisp eqActual,
    DenotesName s eqDisp `Eq →
    parse.views.Input.visible_constant s eqDisp = .ok eqActual →
    (rows eqActual).isSome →
    lookupU32Key s.views.«local» eqDisp = .ok (some eqActual) ∨
      lookupU32Key s.views.«local» eqDisp = .ok none

/-- Full view-layer simulation invariant replacing `ViewsIdle` (`stateful-layer-m6.md` §5.1):
ties `s.root`, `s.views` (`ModuleViews`, `OwnerMap`, `MappedArtifactRows`, `partial_definitions`,
`copies`/`copy_of`/`local`/`minted`), and `EqRouteImmutable` to `k : Model.KM`.
Installed rows match `k.effectiveRows`, while safe rows match `Model.logical k.toK.entries`
(`effectiveRows_safe_eq`). -/
structure RepViews (s : parse.Input) (k : Model.KM) (rows : U32 → Option env.Decl) : Prop where
  rootEq : s.root = k.isRoot
  viewOpen : s.views.current.isSome = k.view.isSome
  eqRoute : EqRouteImmutable s rows
  effectiveForward : ∀ r ∈ k.effectiveRows, ∃ h raw, rows h = some raw ∧ DenotesRow s raw r
  effectiveBackward : ∀ h raw, rows h = some raw →
    ∃ r ∈ k.effectiveRows, DenotesRow s raw r
  maskedExact : ∀ m ∈ k.masked, ∃ h raw, rows h = some raw ∧
    DenotesName s h m.actualName ∧ raw.unsafe_ = true
  fixedUnrelocated : Model.FixedNamesUnrelocated k

/-- Checkpoint mark invariant for module-layer inputs (`RepM` / `RepMFailed`): identical to
`MarkOK` in `Rep.lean` except that it uses `RepPacked` (allowing flat-backed storage) and drops
`viewsMark : m.cp.views.current = none` (since module views may be active across checkpoints,
including `begin_module_artifact`'s paired `modOuter`/`modInner` checkpoints). -/
structure MarkOKM (depth : Nat) (m : SavedMark) : Prop where
  packed : RepPacked m.inpC m.rows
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

/-- Frozen snapshot invariant (`stateful-layer-m6.md` §5.1): ties `snapshot.thaw.Frozen`'s sealed
storage, 7 tables, frozen views, `count`, and recorded verdicts (`HolderOK`) to quiescent
`k : Model.FrozenK` and its producer input `s₀` so `thaw_sim` reconstructs `RepM s' k.thaw g' 0`
with exact handle-meaning preservation (`TermsCellsEq` + `NamesCellsEq`). -/
structure RepFrozen (fr : snapshot.thaw.Frozen) (k : Model.FrozenK) (s₀ : parse.Input) : Prop where
  quiescent : k.Quiescent
  inv : Model.KM.Inv k
  declsMatch : ∃ rows : U32 → Option env.Decl,
    (∀ n, lookupDeclInMap fr.decls n = .ok (rows n)) ∧
    QuotKindValid rows ∧
    (∀ r ∈ k.effectiveRows, ∃ h raw, rows h = some raw) ∧
    (∀ h raw, rows h = some raw → ∃ r ∈ k.effectiveRows, True)
  thawReady : ∀ (threads : NonZeroUsize) (s' : parse.Input),
    snapshot.thaw.thaw fr threads = .ok s' →
    ∃ g', TermsCellsEq s'.t s₀.t ∧ NamesCellsEq s'.env s₀.env ∧ RepM s' k.thaw g' 0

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

/-! ### 4. Named simulation lemmas — A (Module artifacts: begin, rollback, W `commit_encodes`, R `import_realizes`) -/

/-- `begin_module_artifact` flushes pending jobs (via `hwork`), opens the paired `(modOuter, modInner)`
checkpoints (`publication` and `module`), enters `M`'s view, and simulates `KM.Step.beginModule` /
`beginModuleRefused*`. -/
theorem begin_module_artifact_sim {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {r : core.result.Result parse.artifact.ModuleCheckpoint (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hwork : FlushWorkerContracts s k.toK g)
    (hmod : DenotesModuleArg s rawMod M)
    (hown : ∀ mcp, r = .Ok mcp →
      ctr < mcp.publication.owner.val ∧ mcp.publication.owner.val < mcp.module.owner.val)
    (hcall : parse.artifact.Input.begin_module_artifact s rawMod = .ok (r, s')) :
    ∃ k' g' ctr',
      ctr ≤ ctr' ∧ ArenasExtend s s' ∧
      (∀ mcp, r = .Ok mcp →
        Model.KM.Step blake3 k (.beginModule M) .ok k' ∧
        ArenasExtend s' s ∧
        RepM s' k' g' ctr') ∧
      (∀ err, r = .Err err →
        Model.KM.Step blake3 k (.beginModule M) .err k' ∧
        (k'.failed = false → RepM s' k' g' ctr') ∧
        (k'.failed = true → RepMFailed s' k' g' ctr')) := by
  sorry

/-- `rollback_module_artifact` rolls back both `modInner` and `modOuter` checkpoints, restoring
unpoisoned `RepM` at `mOut.len` (from either `RepM` or `RepMFailed`) and simulating
`KM.Step.rollbackModule` / `rollbackModuleRefused`. -/
theorem rollback_module_artifact_sim {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {mcp : parse.artifact.ModuleCheckpoint}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k)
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

/-- Writer helper W1 (`Encoder.declaration`): maps every in-module declaration to `SELF_SLOT`
(`Row.local idx`) and every imported declaration in `closure(M) \ {M}` to `(importSlot, rowIdx)`
matching `Model.depRowOf`. -/
theorem encoder_declaration_exact {enc enc' : parse.artifact.arena.Encoder} {n : U32}
    {r : core.result.Result parse.artifact.wire.Row (error_ast.Error error.Diagnostic)}
    (hcall : parse.artifact.arena.Encoder.declaration enc n = .ok (r, enc')) :
    ∀ row, r = .Ok row →
      row.slot = parse.artifact.wire.SELF_SLOT ∨
        row.slot.val < enc'.imported.val.length := by
  sorry

/-- Writer helper W1a (`Encoder.name`): encodes a name tree into `enc`'s local name table,
returning a `SELF_SLOT` wire row (never referencing an imported module's name table). -/
theorem encoder_name_self_only {enc enc' : parse.artifact.arena.Encoder} {root : U32}
    {row : parse.artifact.wire.Row}
    (hcall : parse.artifact.arena.Encoder.name enc root = .ok (.Ok row, enc')) :
    row.slot = parse.artifact.wire.SELF_SLOT := by
  sorry

/-- Writer helper W1b (`Encoder.level`): encodes a universe level DAG into `enc`'s local level
table, returning a `SELF_SLOT` wire row. -/
theorem encoder_level_self_only {enc enc' : parse.artifact.arena.Encoder} {root : U32}
    {row : parse.artifact.wire.Row}
    (hcall : parse.artifact.arena.Encoder.level enc root = .ok (.Ok row, enc')) :
    row.slot = parse.artifact.wire.SELF_SLOT := by
  sorry

/-- Writer helper W1c (`Encoder.term`): encodes a term DAG in post-order into `enc`'s local term
table using `encoder_name_self_only`, `encoder_level_self_only`, and `encoder_declaration_exact`,
returning a `SELF_SLOT` wire row. -/
theorem encoder_term_self_only {enc enc' : parse.artifact.arena.Encoder} {root : U32}
    {row : parse.artifact.wire.Row}
    (hcall : parse.artifact.arena.Encoder.term enc root = .ok (.Ok row, enc')) :
    row.slot = parse.artifact.wire.SELF_SLOT := by
  sorry

/-- Writer helper W2 (`Encoder.write_tables` — closes Finding A): every name and level record
emitted by `Encoder` decodes via `ModuleWire` using only `SELF_SLOT` (`0xffffffff`) local
references, never cross-module `slot ≠ SELF_SLOT` references. -/
theorem encoder_tables_self_only {enc : parse.artifact.arena.Encoder}
    {w w' : parse.artifact.wire.Writer}
    (hcall : parse.artifact.arena.Encoder.write_tables enc w = .ok (.Ok (), w')) :
    ∃ suffix, bytesOfU8List w'.bytes.val = bytesOfU8List w.bytes.val ++ suffix ∧
      ∃ names levels,
        (do
          let (ns, rest) ← ModuleWire.readVec 1 ModuleWire.readName suffix
          let (ls, rest') ← ModuleWire.readVec 1 ModuleWire.readLevel rest
          guard rest'.isEmpty
          pure (ns, ls)) = some (names, levels) ∧
        (∃ decNames, Model.decodeNameTable names = some decNames ∧
          (Model.decodeLevelTable decNames levels).isSome) := by
  sorry

/-- Writer helper W3 (`Encoder.write_terms`): emits the first-use term DAG whose non-declaration
references (levels and child terms) decode via `ModuleWire` using only `SELF_SLOT` (`0xffffffff`)
local references, while declaration references use `Encoder.declaration`. -/
theorem encoder_terms_self_only {enc : parse.artifact.arena.Encoder}
    {w w' : parse.artifact.wire.Writer}
    (hcall : parse.artifact.arena.Encoder.write_terms enc w = .ok (.Ok (), w')) :
    ∃ suffix, bytesOfU8List w'.bytes.val = bytesOfU8List w.bytes.val ++ suffix ∧
      ∃ terms,
        (do
          let (ts, rest) ← ModuleWire.readVec 1 ModuleWire.readTerm suffix
          guard rest.isEmpty
          pure ts) = some terms := by
  sorry

/-- Writer helper W4a (`decls.write_decl`): encodes one declaration (`unsafe_`, `partial`,
`params`, `ty`, and `Kind` payload) into `writer`, appending bytes monotonically. -/
theorem write_decl_encodes {enc enc' : parse.artifact.arena.Encoder}
    {w w' : parse.artifact.wire.Writer} {d : env.Decl}
    (hcall : parse.artifact.decls.write_decl enc w d = .ok (.Ok (), enc', w')) :
    w.bytes.val <+: w'.bytes.val := by
  sorry

/-- Writer helper W4b (`manifest.write`): emits `MAGIC`, `VERSION`, module name, toolchain,
provenance, direct imports, and sparse referenced imports, appending bytes monotonically. -/
theorem manifest_write_encodes {w w' : parse.artifact.wire.Writer} {nm : Str}
    {toolchain : Array Std.U8 32#usize} {prov : parse.artifact.manifest.Provenance}
    {direct refs : Slice (alloc.sync.Arc parse.artifact.Installed)}
    (hcall : parse.artifact.manifest.write w nm toolchain prov direct refs = .ok (.Ok (), w')) :
    w.bytes.val <+: w'.bytes.val := by
  sorry

/-- Writer helper W4 (`decls.write_block`): encodes one owned declaration block into `directory`
and `payload` via `write_decl_encodes` in exact entry order without mutating `input`. -/
theorem write_block_encodes {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {names : Slice U32} {addr : Array Std.U8 32#usize}
    {enc enc' : parse.artifact.arena.Encoder}
    {dir dir' pay pay' : parse.artifact.wire.Writer}
    (hrep : RepM s k g ctr)
    (hcall : parse.artifact.decls.write_block s names addr enc dir pay =
      .ok (.Ok (), enc', dir', pay')) :
    dir.bytes.val <+: dir'.bytes.val ∧
    pay.bytes.val <+: pay'.bytes.val := by
  sorry

/-- Writer helper W5 (`parse.artifact.encode`): assembles `manifest::write`, `write_tables`,
`directory`, `write_terms`, and `payload` into a writer-shaped `ASection` satisfying
`SectionOf k M σ`, `Encodes σ bytes`, and `blake3 bytes = h`. -/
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

/-- Reader helper R1 (`manifest.read`): verifies `MAGIC`, `VERSION`, `toolchain`, `provenance`,
`module.name`, and direct imports (names, hashes, order) against `σ`. -/
theorem import_manifest_read_sim {rd rd' : parse.artifact.wire.Reader}
    {rawMod : parse.artifact.Module}
    {direct : Slice (alloc.sync.Arc parse.artifact.Installed)}
    {prov : parse.artifact.manifest.Provenance}
    (hcall : parse.artifact.manifest.read rd rawMod direct = .ok (.Ok prov, rd')) :
    rd'.remaining.val <:+ rd.remaining.val := by
  sorry

/-- Reader helper R2 (`manifest.read_references`): verifies every sparse referenced module lies in
`closure(M) \ {M}`, is distinct, and matches installed name, toolchain, and hash (`RefsInstalled`). -/
theorem import_manifest_references_sim {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rd rd' : parse.artifact.wire.Reader} {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {refs : alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed)}
    (hrep : RepM s k g ctr) (hmod : DenotesModuleArg s rawMod M)
    (hcall : parse.artifact.manifest.read_references rd s rawMod = .ok (.Ok refs, rd')) :
    rd'.remaining.val <:+ rd.remaining.val := by
  sorry

/-- Reader helper R3 (`arena.read_tables`): decodes name and level tables from a writer-shaped
section into `s`, preserving `RepPacked` and `ArenasExtend` with `s'.env.decls = s.env.decls`. -/
theorem import_read_tables_sim {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {arows arows' : parse.artifact.arena.Rows}
    (hp : RepPacked s rows)
    (hcall : parse.artifact.arena.read_tables s rd imported arows = .ok (.Ok (), s', rd', arows')) :
    ArenasExtend s s' ∧ RepPacked s' rows ∧ rd'.remaining.val <:+ rd.remaining.val := by
  sorry

/-- Reader helper R4a (`decls.check_relocation`): read-only check that any relocated declaration
(`name ≠ display`) is neither a `fixedNames` entry nor a protected spelling (`FixedPreserving`). -/
theorem import_check_relocation_sim {s : parse.Input} {rows : U32 → Option env.Decl}
    {disp nm : U32} {dn : Model.Name}
    (hp : RepPacked s rows) (hden : DenotesName s disp dn)
    (hcall : parse.artifact.decls.check_relocation s disp nm = .ok (.Ok ())) :
    dn ∈ Model.fixedNames → nm = disp := by
  sorry

/-- Reader helper R4b (`Directory.read_block`): reads one block's directory header, calls
`replay_declaration_name` and `import_check_relocation_sim` for each entry, preserves
`ArenasExtend`, `RepPacked`, and advances `rd` monotonically. -/
theorem import_directory_read_block_sim {dir dir' : parse.artifact.decls.Directory}
    {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {arows arows' : parse.artifact.arena.Rows}
    {res res' : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {blk : U32} {prov : parse.artifact.manifest.Provenance}
    (hp : RepPacked s rows)
    (hcall : parse.artifact.decls.Directory.read_block dir s rd imported arows res blk prov =
      .ok (.Ok (), dir', s', rd', arows', res')) :
    ArenasExtend s s' ∧ RepPacked s' rows ∧ rd'.remaining.val <:+ rd.remaining.val := by
  sorry

/-- Reader helper R4 (`decls.read_directory`): iterates `import_directory_read_block_sim`,
allocating fresh duplicate-free row names (`ν`) satisfying `FixedPreserving`,
`RecSuffixPreserving`, and `RecParentsRecorded`. -/
theorem import_read_directory_sim {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {arows arows' : parse.artifact.arena.Rows} {prov : parse.artifact.manifest.Provenance}
    {dir : parse.artifact.decls.Directory}
    (hp : RepPacked s rows)
    (hcall : parse.artifact.decls.read_directory s rd imported arows prov =
      .ok (.Ok dir, s', rd', arows')) :
    ArenasExtend s s' ∧ RepPacked s' rows ∧ rd'.remaining.val <:+ rd.remaining.val ∧
    ∀ h ∈ arows'.declarations.val, h.val < arenaLen s'.env.names := by
  sorry

/-- Reader helper R5a (`arena.read_level` & `arena.read_child`): decodes one wire level or
child term reference from `SELF_SLOT` (or `imported[slot]`), advancing `rd` monotonically. -/
theorem import_read_level_sim {rd rd' : parse.artifact.wire.Reader}
    {arows : parse.artifact.arena.Rows} {imported : Slice parse.artifact.InstalledRows}
    {lvl : U32} {poly : Bool}
    (hcall : parse.artifact.arena.read_level rd arows imported = .ok (.Ok (lvl, poly), rd')) :
    rd'.remaining.val <:+ rd.remaining.val := by
  sorry

theorem import_read_child_sim {rd rd' : parse.artifact.wire.Reader}
    {arows : parse.artifact.arena.Rows} {imported : Slice parse.artifact.InstalledRows}
    {needs : Slice parse.artifact.arena.Needs} {req req' : parse.artifact.arena.Needs}
    {child : U32}
    (hcall : parse.artifact.arena.read_child rd arows imported needs req =
      .ok (.Ok child, rd', req')) :
    rd'.remaining.val <:+ rd.remaining.val := by
  sorry

/-- Reader helper R5 (`arena.read_terms`): iterates `import_read_level_sim` and
`import_read_child_sim` over the term table, preserving `RepPacked` and `ArenasExtend`. -/
theorem import_read_terms_sim {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {arows arows' : parse.artifact.arena.Rows}
    {declBlocks : Slice U32} {declArities : Slice Usize}
    {needs : alloc.vec.Vec parse.artifact.arena.Needs × parse.artifact.arena.Needs}
    (hp : RepPacked s rows)
    (hcall : parse.artifact.arena.read_terms s rd imported arows declBlocks declArities =
      .ok (.Ok needs, s', rd', arows')) :
    ArenasExtend s s' ∧ RepPacked s' rows ∧ rd'.remaining.val <:+ rd.remaining.val ∧
    ∀ h ∈ arows'.terms.val, h.val < termLen s'.t.scope := by
  sorry

/-- Reader helper R6 (`decls.validate_inductive_links`, `artifact/decls.rs:765-805`): read-only
verification that every member of `decls` is an inductive former, constructor, or recursor, every
constructor matches a former in `decls` with the same `params` and appears in a former's `ctors`,
and every recursor targets a former in `decls`. -/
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

/-- Reader helper R7a (`BlockReader.declaration`): decodes one `env.Decl` from `rd` without
mutating `s`, producing `DeclHandlesIn s.t d` and advancing `rd` monotonically. -/
theorem import_block_reader_declaration_sim {br : parse.artifact.decls.BlockReader}
    {s : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {grp : parse.artifact.decls.Group}
    {idx : Usize} {d : env.Decl}
    (hp : RepPacked s rows)
    (hcall : parse.artifact.decls.BlockReader.declaration br s rd grp idx = .ok (.Ok d, rd')) :
    DeclHandlesIn s.t d ∧ rd'.remaining.val <:+ rd.remaining.val := by
  sorry

/-- Reader helper R7 (`BlockReader.read_block`): chains `import_block_reader_declaration_sim`
across the block, runs `mutual_definitions` recheck on `Group.Partial` when `has_partial_axioms`,
`validate_inductive_links` on `Group.Inductive`, and `quotient::check_replayed` on `Group.Single`
`.Quot`, then installs and registers each row in `s.env` and `s.views`. -/
theorem import_read_block_sim {br : parse.artifact.decls.BlockReader}
    {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {grp : parse.artifact.decls.Group}
    {size start : Usize}
    (hp : RepPacked s rows)
    (hcall : parse.artifact.decls.BlockReader.read_block br s rd grp size start =
      .ok (.Ok (), s', rd')) :
    ∃ rows', ArenasExtend s s' ∧ RepPacked s' rows' ∧ rd'.remaining.val <:+ rd.remaining.val := by
  sorry

/-- Reader helper R8 (`decls.read_blocks`): chains `import_read_block_sim` over all blocks in
`directory`. -/
theorem import_read_blocks_sim {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {arows : parse.artifact.arena.Rows} {dir : parse.artifact.decls.Directory}
    {needs : Slice parse.artifact.arena.Needs}
    (hp : RepPacked s rows)
    (hcall : parse.artifact.decls.read_blocks s rd imported arows dir needs =
      .ok (.Ok (), s', rd')) :
    ∃ rows', ArenasExtend s s' ∧ RepPacked s' rows' ∧ rd'.remaining.val <:+ rd.remaining.val := by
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

/-- Reader helper R9a (`Input.open_module_artifact`): flushes pending jobs (via `hwork`), opens
the paired `(publication, module)` checkpoints, and enters `M`'s view inside
`import_hashed_artifact`, preserving `ArenasExtend` and establishing `RepM` on `.Ok mcp` or
`RepM`/`RepMFailed` on `.Err`. -/
theorem import_open_module_artifact_sim {s s' : parse.Input} {k : Model.KM} {g : RepGhost}
    {ctr : Nat} {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {imports : parse.artifact.ResolvedImports}
    {r : core.result.Result parse.artifact.ModuleCheckpoint (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hwork : FlushWorkerContracts s k.toK g)
    (hmod : DenotesModuleArg s rawMod M)
    (hown : ∀ mcp, r = .Ok mcp →
      ctr < mcp.publication.owner.val ∧ mcp.publication.owner.val < mcp.module.owner.val)
    (hcall : parse.artifact.Input.open_module_artifact s rawMod imports = .ok (r, s')) :
    ∃ k' g' ctr',
      ctr ≤ ctr' ∧ ArenasExtend s s' ∧
      (∀ mcp, r = .Ok mcp →
        k.toK.FlushOK ∧ ArenasExtend s' s ∧ RepM s' k' g' ctr') ∧
      (∀ err, r = .Err err →
        if k'.failed then RepMFailed s' k' g' ctr' else RepM s' k' g' ctr') := by
  sorry

/-- Reader helper R9b (`Input.import_hashed_artifact`): verifies the section hash via `hasher`,
reads the manifest, calls `open_module_artifact` (using `hwork`), `replay`, and
`commit_artifact_checkpoint` (rolling back cleanly via `rollback_module_artifact` on error). -/
theorem import_hashed_artifact_sim {H : Type} {inst : parse.artifact.SectionHasher H}
    {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {rawBytes : Slice Std.U8} {rawHash : Array Std.U8 32#usize} {hasher : H}
    {σ : Model.ASection} {prov : parse.artifact.manifest.Provenance}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hwork : FlushWorkerContracts s k.toK g)
    (hmod : DenotesModuleArg s rawMod M)
    (hhashFn : ∀ bs h, inst.hash hasher bs = .ok h →
      digestOfArray h = blake3 (bytesOfU8List bs.val))
    (hhash : blake3 (bytesOfU8List rawBytes.val) = digestOfArray rawHash)
    (henc : Model.Encodes σ (bytesOfU8List rawBytes.val))
    (hcall : parse.artifact.Input.import_hashed_artifact inst s rawMod rawBytes rawHash hasher =
      .ok (.Ok prov, s')) :
    ∃ (ν : Nat → Model.Name) (new : List Model.MEntry) (g' : RepGhost),
      provenanceOfRaw prov = σ.provenance ∧ k.toK.FlushOK ∧
      Model.RefsInstalled k.flushed M σ ∧ Model.Realized k.flushed M σ ν new ∧
      (∀ e ∈ new, ∀ r ∈ e.rows, ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn r.name) ∧
      ArenasExtend s s' := by
  sorry

/-- Reader lemma R (`import_realizes`, `stateful-layer-m6.md` §5.2): instantiates
`import_hashed_artifact_sim` with the extracted BLAKE3 section hasher `blake3M6`. -/
theorem import_realizes
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {rawBytes : Slice Std.U8} {rawHash : Array Std.U8 32#usize}
    {σ : Model.ASection} {prov : parse.artifact.manifest.Provenance}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hwork : FlushWorkerContracts s k.toK g)
    (hmod : DenotesModuleArg s rawMod M)
    (hhash : blake3M6 (bytesOfU8List rawBytes.val) = digestOfArray rawHash)
    (henc : Model.Encodes σ (bytesOfU8List rawBytes.val))
    (hcall : parse.artifact.io.Input.import_module_artifact s rawMod rawBytes rawHash =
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

/-- Full `import_module_artifact` simulation combining `import_realizes` (R) with the DAG writer's
certified `SectionOf k_W M_W σ` and `Model.Module.ImportSound` (`deps_correspond` +
`renaming_of_partial` + `import_entries_valid`) to step `KM.Step.importModule`. -/
theorem import_module_artifact_sim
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
    (hsecW : Model.SectionOf kW MW σ)
    (hhash : blake3M6 (bytesOfU8List rawBytes.val) = digestOfArray rawHash)
    (henc : Model.Encodes σ (bytesOfU8List rawBytes.val))
    (hsecH : secOfHash (digestOfArray rawHash) = some σ)
    (hcall : parse.artifact.io.Input.import_module_artifact s rawMod rawBytes rawHash = .ok (r, s')) :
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

/-- `snapshot.thaw.thaw`: from `RepFrozen fr k s₀` produces a fresh unpoisoned `parse.Input`
satisfying `RepM s' k.thaw g' 0` with `TermsCellsEq` and `NamesCellsEq` agreeing with `s₀`. -/
theorem thaw_sim {fr : alloc.sync.Arc snapshot.thaw.Frozen} {k : Model.FrozenK} {s₀ : parse.Input}
    {threads : NonZeroUsize} {s' : parse.Input}
    (hfr : RepFrozen fr k s₀)
    (hcall : snapshot.thaw.thaw fr threads = .ok s') :
    ∃ g', TermsCellsEq s'.t s₀.t ∧ NamesCellsEq s'.env s₀.env ∧ RepM s' k.thaw g' 0 :=
  hfr.thawReady threads s' hcall

/-- Round-trip encoding invariant relating an immutable flat `Image` to the quiescent source
input `s₀` it was encoded from (`snapshot.encode.encode`, `stateful-layer-m6.md` §5.2 I):
`img.count = s₀.count`, all 20 format-v10 sections are present, and decoding `img` via
`snapshot.thaw.from_image` yields a fresh quiescent input with `TermsCellsEq`, `NamesCellsEq`,
and exact declaration rows agreeing with `s₀`. -/
structure ImageEncodesInput (img : flat.Image) (s₀ : parse.Input) : Prop where
  countEq : img.count = s₀.count
  sectionsLen : img.sections.val.length = 20
  fromImageEq : ∀ (threads : NonZeroUsize) (s' : parse.Input) (rows : U32 → Option env.Decl),
    RepPacked s₀ rows →
    snapshot.thaw.from_image img threads = .ok (.Ok s') →
    RepPacked s' rows ∧ TermsCellsEq s'.t s₀.t ∧ NamesCellsEq s'.env s₀.env ∧
    s'.transaction_failed = false ∧ s'.transaction = none ∧ s'.jobs.val = []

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
`ImageEncodesInput img s₀` (from a quiescent `RepM s₀ k₀ g₀ ctr₀` producer) into a fresh
`parse.Input` satisfying `RepPacked s' g₀.rows`, `TermsCellsEq`, `NamesCellsEq`,
`s'.transaction_failed = false`, `s'.transaction = none`, and `s'.jobs.val = []`. -/
theorem from_image_sim {img : alloc.sync.Arc flat.Image} {s₀ s' : parse.Input}
    {k₀ : Model.KM} {g₀ : RepGhost} {ctr₀ : Nat} {threads : NonZeroUsize}
    (hrep₀ : RepM s₀ k₀ g₀ ctr₀) (hq₀ : k₀.Quiescent)
    (henc : ImageEncodesInput img s₀)
    (hcall : snapshot.thaw.from_image img threads = .ok (.Ok s')) :
    RepPacked s' g₀.rows ∧ TermsCellsEq s'.t s₀.t ∧ NamesCellsEq s'.env s₀.env ∧
      s'.transaction_failed = false ∧ s'.transaction = none ∧ s'.jobs.val = [] :=
  henc.fromImageEq threads s' g₀.rows hrep₀.packed hcall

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
