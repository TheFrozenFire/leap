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

/-- Writer lemma W (`commit_encodes`, `stateful-layer-m6.md` §5.2):
- on `.Ok sec`, flushes, encodes all local tables with `SELF_SLOT` only (`writer_tables_self_only`),
  produces an abstract section `σ` satisfying `SectionOf k.flushed M σ`, `Encodes σ bytes`,
  `blake3 bytes = h`, and steps `KM.Step.commitModule` preserving `RepM`;
- on `.Err _`, either unowned (`commitModuleUnowned`, `s' = s`) or owned refusal rolled back to
  `modOuter` (`commitModuleRefused`, restoring unpoisoned `RepM` per the M6 refused-commit rule). -/
theorem commit_encodes {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {mcp : parse.artifact.ModuleCheckpoint}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {rawProv : parse.artifact.manifest.Provenance}
    {r : core.result.Result parse.artifact.Section (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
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
        RepM s' k' g' ctr) := by
  sorry

/-- Reader lemma R (`import_realizes`, `stateful-layer-m6.md` §5.2):
for a writer-shaped section `σ` encoding `bytes` with digest `h`, a normally returning `.Ok prov`
`import_module_artifact` verifies the manifest, local tables, directory (`FreshName`,
`RecSuffixPreserving`, `FixedPreserving`), terms, blocks, and partial rechecks, establishing
`RefsInstalled k.flushed M σ` and `Realized k.flushed M σ ν new`. -/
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
