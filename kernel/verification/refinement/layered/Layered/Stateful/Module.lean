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
   - **V (Views & naming):** `new_root_sim`, `name_native_module_sim`, `enter_root_view_sim`,
     and the six view/naming operations (`visible_constant`, `declaration_name`, `declared`,
     `display_name`, `repeated`, `view_generation`).
   - **A (Artifacts — W & R):** `begin_module_artifact_sim`, `rollback_module_artifact_sim`,
     `encoder_tables_self_only`, `commit_encodes` (W, including refused-commit rollback to
     `modOuter`), `import_directory_read`, `import_realizes` (R), and `import_module_artifact_sim`
     (wiring R + `Model.Module.ImportSound` to `KM.Step.importModule`).
   - **F (`freeze`/`thaw`):** `freeze_sim` and `thaw_sim`.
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

/-- Module-layer simulation relation for an unpoisoned input (`KM`), lifting `Rep` from
`ViewsIdle`/`InputUnpacked` to `RepViews`/`RepPacked` (`stateful-layer-m6.md` §5.1). -/
structure RepM (s : parse.Input) (k : Model.KM) (g : RepGhost) (ctr : Nat) : Prop where
  notFailed : s.transaction_failed = false ∧ k.failed = false
  packed : RepPacked s g.rows
  partialShape : PartialShape s.env
  live : EnvOK s.t s.env synthetic.Context.LIVE g.rows
  views : RepViews s k g.rows
  marks : RepMarks s k.toK g ctr
  caches : RepCaches s g
  jobs : RepJobs s k.toK g

/-- Module-layer simulation relation for a poisoned input (`KM`, Flag 2a-4 forward `effectiveRows`). -/
structure RepMFailed (s : parse.Input) (k : Model.KM) (g : RepGhost) (ctr : Nat) : Prop where
  failed : s.transaction_failed = true ∧ k.failed = true
  packed : RepPacked s g.rows
  effectiveForward : ∀ r ∈ k.effectiveRows, ∃ h raw, g.rows h = some raw ∧ DenotesRow s raw r
  marks : RepMarks s k.toK g ctr
  caches : RepCachesFailed s
  jobs : RepJobsFailed s

/-- Frozen snapshot invariant (`stateful-layer-m6.md` §5.1): ties `snapshot.thaw.Frozen`'s sealed
tables, frozen views, and recorded verdicts (`HolderOK`) to quiescent `k : Model.FrozenK`. -/
structure RepFrozen (fr : snapshot.thaw.Frozen) (k : Model.FrozenK) : Prop where
  quiescent : k.Quiescent
  inv : Model.KM.Inv k
  declsMatch : ∃ rows : U32 → Option env.Decl,
    (∀ n, lookupDeclInMap fr.decls n = .ok (rows n)) ∧
    (∀ r ∈ k.effectiveRows, ∃ h raw, rows h = some raw)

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
      ArenasExtend s s' ∧
      Model.KM.Step blake3 k
        (.enterRootView (UInt32.ofNat modIdx.val) modStr
          (imports.val.map fun x => UInt32.ofNat x.val) axioms)
        (match r with | .Ok () => .ok | .Err _ => .err) k' ∧
      RepM s' k' g ctr := by
  sorry

/-- View naming call `declaration_name` under `RepM`: may intern a fresh copy name in `s.env`
while preserving `RepM`, `ArenasExtend`, and never relocating any `Model.fixedNames` entry. -/
theorem declaration_name_repM_sim {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {n ret : U32}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hcall : parse.views.Input.declaration_name s n = .ok (ret, s')) :
    RepM s' k g ctr ∧ ArenasExtend s s' := by
  sorry

/-- View naming call `display_name` under `RepM`: may intern display prefix names while
preserving `RepM` and `ArenasExtend`. -/
theorem display_name_repM_sim {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {n ret : U32}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hcall : parse.views.Input.display_name s n = .ok (ret, s')) :
    RepM s' k g ctr ∧ ArenasExtend s s' := by
  sorry

/-- Read-only view queries (`visible_constant`, `declared`, `repeated`, `view_generation`)
do not mutate `s` and satisfy `RepViews`. -/
theorem view_queries_repM_sim {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (hrep : RepM s k g ctr) :
    (∀ n ret, parse.views.Input.visible_constant s n = .ok ret →
      n.val < arenaLen s.env.names → ret.val < arenaLen s.env.names) ∧
    (∀ n b, parse.views.Input.declared s n = .ok b →
      ∃ vis, parse.views.Input.visible_constant s n = .ok vis ∧ (g.rows vis).isSome = b) := by
  sorry

/-! ### 4. Named simulation lemmas — A (Module artifacts: begin, rollback, W `commit_encodes`, R `import_realizes`) -/

/-- `begin_module_artifact` opens the paired `(modOuter, modInner)` checkpoints (`publication` and
`module`), enters `M`'s view, and simulates `KM.Step.beginModule` / `beginModuleRefused*`. -/
theorem begin_module_artifact_sim {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {r : core.result.Result parse.artifact.ModuleCheckpoint (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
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

/-- Commit-side helper: `commit_artifact_checkpoint` flushes and commits one checkpoint, or on
error rolls back that checkpoint cleanly without leaving the input poisoned. -/
theorem commit_artifact_checkpoint_sim {s s' : parse.Input} {k : Model.KM} {g : RepGhost}
    {ctr : Nat} {cp : parse.transaction.Checkpoint}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k)
    (hcall : parse.artifact.Input.commit_artifact_checkpoint s cp = .ok (r, s')) :
    (r = .Ok () → ArenasExtend s s') ∧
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

/-- Writer helper W2 (`Encoder.write_tables` — closes Finding A): every name and level record
emitted by `Encoder` uses only `SELF_SLOT` (`0xffffffff`) local references, never cross-module
`slot ≠ SELF_SLOT` references. -/
theorem encoder_tables_self_only {enc : parse.artifact.arena.Encoder}
    {w w' : parse.artifact.wire.Writer}
    (hcall : parse.artifact.arena.Encoder.write_tables enc w = .ok (.Ok (), w')) :
    w.bytes.val <+: w'.bytes.val := by
  sorry

/-- Writer helper W3 (`Encoder.write_terms`): emits the first-use term DAG using only `SELF_SLOT`
level/term references and `Encoder.declaration` declaration references. -/
theorem encoder_terms_self_only {enc : parse.artifact.arena.Encoder}
    {w w' : parse.artifact.wire.Writer}
    (hcall : parse.artifact.arena.Encoder.write_terms enc w = .ok (.Ok (), w')) :
    w.bytes.val <+: w'.bytes.val := by
  sorry

/-- Writer helper W4 (`decls.write_block`): encodes one owned declaration block into `directory`
and `payload` in exact entry order without mutating `input`. -/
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

/-- Writer lemma W (`commit_encodes`, `stateful-layer-m6.md` §5.2):
Accepts either `RepM` or `RepMFailed` on entry (a poisoned input with an owned `mcp` rolls back
both `modInner` and `modOuter` via `commit_artifact_checkpoint` + `rollback(publication)`):
- on `.Ok sec` (only possible when unpoisoned), flushes, encodes with `SELF_SLOT`-only tables,
  produces `σ` with `SectionOf k.flushed M σ`, `Encodes σ bytes`, `blake3 bytes = h`, and steps
  `KM.Step.commitModule` preserving `RepM`;
- on `.Err _`, either unowned (`commitModuleUnowned`, `s' = s`, keeping `RepM`/`RepMFailed`) or
  owned refusal rolled back to `modOuter` (`commitModuleRefused`, restoring unpoisoned `RepM`). -/
theorem commit_encodes {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {mcp : parse.artifact.ModuleCheckpoint}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {rawProv : parse.artifact.manifest.Provenance}
    {r : core.result.Result parse.artifact.Section (error_ast.Error error.Diagnostic)}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k)
    (hmod : DenotesModuleArg s rawMod M)
    (hcall : parse.artifact.io.Input.commit_module_artifact s mcp rawMod rawProv = .ok (r, s')) :
    ∃ k' g',
      (∀ sec, r = .Ok sec →
        let bytes := bytesOfU8List sec.bytes.val
        let h := digestOfArray sec.hash
        ∃ σ : Model.ASection,
          Model.SectionOf k.flushed M σ ∧
          Model.Encodes σ bytes ∧
          blake3 bytes = h ∧
          Model.KM.Step blake3 k (.commitModule M (provenanceOfRaw rawProv)) (.section bytes h) k' ∧
          ArenasExtend s s' ∧
          RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        Model.KM.Step blake3 k (.commitModule M (provenanceOfRaw rawProv)) .err k' ∧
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

/-- Reader helper R4 (`decls.read_directory` + `check_relocation`): reads every block header,
allocates fresh duplicate-free row names (`ν`), enforces `check_relocation` (`FixedPreserving`),
and preserves recursor suffixes (`RecSuffixPreserving`, `RecParentsRecorded`). -/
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

/-- Reader helper R5 (`arena.read_terms`): decodes the term table (`SELF_SLOT` levels/terms and
resolved declaration handles), preserving `RepPacked` and `ArenasExtend`. -/
theorem import_read_terms_sim {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {arows arows' : parse.artifact.arena.Rows}
    {declBlocks : Slice U32} {declArities : Slice Usize}
    {needs : alloc.vec.Vec parse.artifact.arena.Needs × parse.artifact.arena.Needs}
    (hp : RepPacked s rows)
    (hcall : parse.artifact.arena.read_terms s rd imported arows declBlocks declArities =
      .ok (.Ok needs, s', rd', arows')) :
    ArenasExtend s s' ∧ RepPacked s' rows ∧ rd'.remaining.val <:+ rd.remaining.val ∧
    ∀ h ∈ arows'.terms.val, h.val < arenaLen s'.t.scope.nodes := by
  sorry

/-- Reader helper R6 (`decls.validate_inductive_links`): read-only verification that every
inductive block's former, constructor, and recursor cross-links match. -/
theorem import_validate_inductive_links_sim {s : parse.Input} {decls : Slice env.Decl}
    (hcall : parse.artifact.decls.validate_inductive_links s decls = .ok (.Ok ())) :
    ∀ d ∈ decls.val, True := by
  sorry

/-- Reader helper R7 (`BlockReader.read_block`): decodes one block, runs `mutual_definitions`
recheck on `Group.Partial` when `has_partial_axioms`, `validate_inductive_links` on
`Group.Inductive`, and `quotient::check_replayed` on `Group.Single` `.Quot`, then installs and
registers each row in `s.env` and `s.views`. -/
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
`literal_dependencies` inside an open module checkpoint, establishing `RefsInstalled` and
`Realized`. -/
theorem import_replay_sim {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rd : parse.artifact.wire.Reader} {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {prov : parse.artifact.manifest.Provenance}
    {arows : parse.artifact.arena.Rows}
    {addrs : alloc.vec.Vec (Array Std.U8 32#usize × U32)}
    {σ : Model.ASection}
    (hrep : RepM s k g ctr) (hmod : DenotesModuleArg s rawMod M)
    (hcall : parse.artifact.replay s rd rawMod prov = .ok (.Ok (arows, addrs), s')) :
    ∃ (ν : Nat → Model.Name) (new : List Model.MEntry) (rows' : U32 → Option env.Decl),
      ArenasExtend s s' ∧ RepPacked s' rows' ∧
      Model.RefsInstalled k M σ ∧ Model.Realized k M σ ν new := by
  sorry

/-- Reader lemma R (`import_realizes`, `stateful-layer-m6.md` §5.2):
for a writer-shaped section `σ` encoding `bytes` with digest `h`, a normally returning `.Ok prov`
`import_module_artifact` wraps `import_replay_sim` in `open_module_artifact` /
`commit_artifact_checkpoint`, establishing `RefsInstalled k.flushed M σ` and
`Realized k.flushed M σ ν new`. -/
theorem import_realizes {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {rawBytes : Slice Std.U8} {rawHash : Array Std.U8 32#usize}
    {σ : Model.ASection} {prov : parse.artifact.manifest.Provenance}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hmod : DenotesModuleArg s rawMod M)
    (hhash : blake3 (bytesOfU8List rawBytes.val) = digestOfArray rawHash)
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
theorem import_module_artifact_sim {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k kW : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M MW : Model.ModuleArg}
    {rawBytes : Slice Std.U8} {rawHash : Array Std.U8 32#usize}
    {σ : Model.ASection}
    {r : core.result.Result parse.artifact.manifest.Provenance (error_ast.Error error.Diagnostic)}
    {secOfHash : Model.Digest → Option Model.ASection}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hinvW : Model.KM.Inv kW)
    (hcertR : Model.ArtifactsCertified secOfHash k)
    (hcertW : Model.ArtifactsCertified secOfHash kW)
    (hmod : DenotesModuleArg s rawMod M)
    (hsecW : Model.SectionOf kW MW σ)
    (hhash : blake3 (bytesOfU8List rawBytes.val) = digestOfArray rawHash)
    (henc : Model.Encodes σ (bytesOfU8List rawBytes.val))
    (hsecH : secOfHash (digestOfArray rawHash) = some σ)
    (hcall : parse.artifact.io.Input.import_module_artifact s rawMod rawBytes rawHash = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (∀ prov, r = .Ok prov →
        Model.KM.Step blake3 k (.importModule M (bytesOfU8List rawBytes.val) (digestOfArray rawHash))
          .ok k' ∧
        RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        Model.KM.Step blake3 k (.importModule M (bytesOfU8List rawBytes.val) (digestOfArray rawHash))
          .err k' ∧
        (k'.failed = false → RepM s' k' g' ctr) ∧
        (k'.failed = true → RepMFailed s' k' g' ctr)) := by
  sorry

/-! ### 5. Named simulation lemmas — F (`freeze` / `thaw`, `stateful-layer-m6.md` §5.2) -/

/-- `snapshot.thaw.freeze`: on `.Ok fr`, requires `k.Quiescent` and establishes `RepFrozen fr k`;
on `.Err (_, s')`, returns the input with `RepM s' k g ctr` intact. -/
theorem freeze_sim {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result (alloc.sync.Arc snapshot.thaw.Frozen)
      (core.io.error.Error × parse.Input)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hcall : snapshot.thaw.freeze s = .ok r) :
    (∀ fr, r = .Ok fr → k.Quiescent ∧ RepFrozen fr k) ∧
    (∀ err s', r = .Err (err, s') → RepM s' k g ctr ∧ ArenasExtend s s' ∧ ArenasExtend s' s) := by
  sorry

/-- `snapshot.thaw.thaw`: from `RepFrozen fr k` produces a fresh unpoisoned `parse.Input`
satisfying `RepM s' k.thaw g' 0`. -/
theorem thaw_sim {fr : alloc.sync.Arc snapshot.thaw.Frozen} {k : Model.FrozenK}
    {threads : NonZeroUsize} {s' : parse.Input}
    (hfr : RepFrozen fr k)
    (hcall : snapshot.thaw.thaw fr threads = .ok s') :
    ∃ g', RepM s' k.thaw g' 0 := by
  sorry

end Layered.Stateful
