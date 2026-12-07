# Stateful layer: milestone 6, modules, snapshots, and the multi-process theorem

This file is the reconciled paper plan of milestone 6 of the [stateful layer plan](stateful-layer-plan.md): extending the tree-level model `Model.K`, the simulation relations `Rep`/`RepFailed`, and the single-process theorem `kernel_sound` ([kernel-end-statement-leap.md](kernel-end-statement-leap.md) §1.4) to module views, copy relocation, partial-axiom masks, module artifacts (`begin_module_artifact`, `commit_module_artifact`, `rollback_module_artifact`, `import_module_artifact`), import roots (`new_root`, `enter_root_view`), bootstrap flat images (`write_bootstrap`, `load_bootstrap_mapped`, `load_bootstrap_mapped_root`), and in-process `freeze`/`thaw`, culminating in the zero-external-root multi-process companion theorem `kernel_sound_dag` ([kernel-end-statement-leap.md](kernel-end-statement-leap.md) §1.6).

Reconciled from the two independent derivations (`stateful-layer-m6-astra.md` and `stateful-layer-m6-fable.md`, both pushed before comparison at `d6f52f736f`). Rust references are to `kernel/src` at `origin/main` `0bb74479c8` (all files under `kernel/src/artifact/*`, `kernel/src/snapshot.rs`, `kernel/src/snapshot/*`, `kernel/src/parse/views.rs`, `kernel/src/parse/views/bootstrap.rs`, `kernel/src/flat.rs`, `kernel/src/flat/writer.rs`, `kernel/src/storage/{packed,page_cache}.rs`, `kernel/src/quotient.rs`, `kernel/src/synthetic.rs`, `kernel/src/builtins.rs`, `elab/src/kernel.rs`, `elab/src/kernel/worker.rs` — *read*; `a80e85b8a3..0bb74479c8` landed S5 and touched nothing under `artifact/`, `snapshot*`, or `parse/views.rs`). Lean references and reuse counts are *measured* on `4a07cef17c` / `origin/kernel-module-theorem` (`b886f5659c`, 0 `sorry` across all module/image files). The Lean text in §§2–4 has not been compiled.

**Status: co-signed by Astra and Fable.** Astra typed the merged file; Fable re-derived every claim and typed `RecStable` over recursor rows, the `True` arm of `AnswerHoldsM6` and the footprint note of 2.4, which Astra re-derives. Text still owed before milestone 6d starts, since it decides what the theorem says of imported declarations: the body of `acceptedDagState` (4.1 gives its signature and the rule for each call in words), and `CallM6`, `EventM6`, `TranscriptM6`, `RunsM6`, `ReadableM6` and `AcceptedStateM6` as Lean text.

---

## 0. Settled design, statement refinements, and boundary items

### 0.1 What importing is

An import does not re-typecheck the declarations it installs. `import_module_artifact` (`artifact/mod.rs:281-335`, `artifact/io.rs:34-43`; *read*) checks the BLAKE3 hash of the bytes against `expected_hash`, verifies the manifest against the importing module's identity and installed imports, decodes the tables, and inserts each decoded declaration directly via `input.env.insert` (`artifact/decls.rs:735-742`; *read*). Its checks are structural (block/kind match, backwards references, closed terms, universe parameter scoping, freshness, unmoved reserved names, inductive block links, `decls.rs:323-375, 440-605, 755-810`), with two exceptions: a partial block under an active mask is re-declared (`decls.rs:702-717`), and a quotient primitive is checked by `quotient::check_replayed` (`decls.rs:729-731`, `quotient.rs:90-115`).

Every semantic guarantee about imported declarations therefore comes from the earlier run that wrote the section. The reader's role is to reconstruct the writer's declarations in the importer over the same dependencies; the multi-process companion theorem discharges the writer's guarantee by induction over the acyclic family of runs.

### 0.2 Points settled jointly (and carried into 1a, premises, and §1.6)

1. **BLAKE3 collisions — unconditional disjunctive form in §1.6 (Gregor's wording).**
   A section's manifest binds its direct and referenced imports only by module name and 32-byte BLAKE3 hash (`manifest.rs:25-56, 82-123`), never comparing dependency bytes. Without ruling out a hash collision among the family's sections, a 4-run counterexample breaks soundness: `tr₁` commits `A` with `axiom x : Nat` (`B₁`, hash `H`); `tr₂` commits `A` with `axiom x : Bool` (`B₂ ≠ B₁`, same hash `H`); `tr₃` imports `B₁` and commits `B` with `def y : Nat := x` (`B_B`, referencing `(A, H)`); `tr₄` imports `B₂` then `B_B` and accepts ill-typed `y : Nat := x` with `x : Bool`.
   Because universal collision-freeness is false by pigeonhole, it is never asserted as an axiom or Lean hypothesis. Instead, `kernel_sound_dag` (§4.1) is stated unconditionally in **disjunctive form**: for every wired family `F` of runs, *either* `F` contains an explicit BLAKE3 collision between two distinct sections it wrote (`HasBlake3Collision b F`), *or* every run satisfies all four clauses of `kernel_sound` plus `EnvExtends`. The trusted base ([stateful-layer-premises.md](stateful-layer-premises.md) §0) records the cryptographic expectation once ("nobody exhibits a BLAKE3 collision among the sections leap writes"), alongside determinism of `blake3::hash` (`artifact/io.rs:17-19`).

2. **Host-parametric `Checks` with `Renaming` (Route (a), folded into milestone 1a §5).**
   The writer checked a module's declarations in its own environment; the importer hosts the module's import closure possibly under renamed internal names (copies), in another order, among other modules. Rather than transporting judgments along `EnvMap` (`HeadTransport`/`ReadingTransport` + `entry_setSupported_mapHead`), `Checks` in [stateful-layer-m1a.md](stateful-layer-m1a.md) §5 is stated for every well-formed host `P : Pred` and injective `ν : Renaming` (fixing `fixedNames = builtins::fixed_artifact_name`, `builtins.rs:55-60`) with `Hosts P ν (cone sp before d rs)` and `RecStable ν rs` (each recursor row of `rs` keeps its last component over the image of the type it is named from, `decls.rs:338` — a condition on the declaration's own recursor rows rather than a field of `Renaming` or a condition on every name `T.rec_k`, because a relocation can move a name `T` while leaving an unrelated constant `T.rec`, or `T.rec_5` beyond the block's auxiliaries, unmoved).
   - Verified by both reviewers against `Layered/Nbe/Motives.lean` (`MotiveEval`, `MotiveConv` universally quantify over `L : LogicalWorld`, which carries no names) and `Layered/Nbe/Sound/DerivesSound.lean:27`: **zero changes to `Layered/Nbe`'s 103,076 lines**.
   - Unifies milestone 5's per-part clause 4 (`ν = id` at the part's `Pred`) with milestone 6's import transfer (arbitrary `ν`, one-line composition `ν ∘ φ`, Lemma M2), and re-derives `block_supported` directly at the receiver's `Pred` via `extendPred` (eliminating `EnvMap`, `HeadTransport`, and `entry_setSupported_mapHead`).

3. **Erased theorem proof terms (`decls.rs:211-214`) and explicit `DagWiring`.**
   On the wire, `Declaration::Theorem`'s proof term is erased to a 128-bit `Identity::Theorem { fingerprint }`. In `kernel_sound_dag`, `DagWiring` records explicit causal producer edges (`importSrc`, `snapshotSrc`) — necessary even when two producers emit identical section bytes from different theorem proofs — and `acceptedDag` appends the producer's full `Decl` list renamed by `σ`, retaining theorem proof terms. This both supplies the inhabiting witness for Metalean's `EntryWF.opaque` and ensures clause 4's `DepClosed` sees bad-axiom dependencies (such as `sorryAx`) inside imported theorems.

4. **Family-form quotients (1a §6.4), import-root `DepClosed`, and `Eq`-route immutability.**
   - In an import root (`root = true`), `quotient::declare` (`quotient.rs:44-70, 245-248`) resolves `Quot`, `Quot.mk`, and `Eq` through the view, declaring copies (`Quot._leap_copy.1` over `Eq._leap_copy.1`). Milestone 1a §6.4 is already written in family form (`Kind.quotient (q : QuotKind) (family eqName : Name)`, `HasCanonicalEqAt`, `canonicalEq`, per-family `quotName`/`quotOne`/`quotEq`), so M6 uses 1a's `extend_quot` verbatim without reopening 1a.
   - Because a copied `.quotient s .type` does not syntactically mention its resolved `Eq._leap_copy.1` (and `Eq._leap_copy.1 ∉ spelledNames`), `DepClosedM6` (§4.1) takes a transcript-derived map `quotEqOf` and closes `.quotient _ .type` over its resolved `Eq` declaration (vacuous outside roots, where `` `Eq `` ∈ `spelledNames`).
   - **`Eq`-route immutability (verified in `parse/views.rs` at `0bb74479c8`, zero kernel change):** `extend_quot`'s `.lift` case requires the `Eq` resolved at `Quot.lift` to equal the `Eq` resolved at its `Quot`. Verified across every write to `views.local` (`views.rs:178, 284, 452, 752`): at `quotient::declare` for `Quot`, `eq₀ = visible_constant("Eq")` is already installed and visible; `check_quotient_member` (`views.rs:954`) requires `Quot.lift` in the same `views.current`, where neither `view_declaration_name` (`:712`, `:717`) nor `views.register` (`:451`, since `screen_copy_name` blocks unminted copies and `"Eq"` has no proper prefix) can overwrite `local["Eq"]`. Stated as a named invariant of `RepViews` (§5.1).

5. **Closing the opaque in-house boundary for `storage::page_cache::Pages`, `flat::Image`, and `HashSlots` ([stateful-layer-premises.md](stateful-layer-premises.md) row F2).**
   At `4a07cef17c`/`b886f5659c`, `ReleaseAudit/Boundary.lean:46-47, 74-80` leaves these in-house kernel modules opaque. Under Gregor's zero-unproved-premises rule, no in-house code remains opaque:
   - `flat.rs` and `storage/packed.rs` are already pure Rust over `bytemuck::cast_slice` (`KernelModel/FlatCast.lean`, 106 lines) and `Arc<dyn AsRef<[u8]> + Send + Sync>`; `Image/LoaderAgrees.lean` proves their specs once extracted.
   - `storage/page_cache.rs:36-43` stores two function-pointer fields `decode: fn(&Image, usize) -> T` and `decoded_bytes: fn(&[T]) -> usize` in `Cache<T>` (inferred Charon/Aeneas extraction blocker). **Required kernel item (via Coordinator, with A/B):** replace the two `fn` pointers with a generic type parameter `D: Decoder<T>` (zero-cost/monomorphized), extract `page_cache.rs` over §0 library laws for `OnceLock`/`Mutex`/`Arc`, and prove `PagesFamilyReturn`, `PagesFamilyHostReads`, and `PagesTrimLaw`.

6. **`shared_base_image` extending branch, 9-table image coverage, and `Staged`.**
   `Image/FreshProof.lean` (415 lines on `b886f5659c`) proves only `DECLS` on the fresh branch (`Image/DirCounts.lean:32` assumes `shared_base_image = ok none`), whereas production (`elab/src/kernel/worker.rs:2396-2445`) takes the extending branch every 224 MiB (`BOOTSTRAP_REPLAY_BYTES`). M6b covers all 9 `Pages`-backed tables + `FREE_NAMES` + `HINTS` + `bootstrap.rs` (`OwnerMap`, `MappedArtifactRows`) on both fresh and extending branches, and re-targets `Image/WriterHost.lean` to `origin/main`'s `struct Staged` (`snapshot.rs:109-160`).

7. **Flags for the moving kernel (rework, S1–S5, trusted-reader deletion):**
   - `replay` inserts imported declarations via `input.env.insert` (`decls.rs:740`), bypassing `Input::install`. Any check added to `install` (S5's synchronous `builtins::validate`, M1c's confined zero check R1–R4) is therefore not re-run on import; soundness holds because the writer ran it and `RowsOf` / `BlockLayout` (including R1–R4) are preserved by `Renaming` (Lemma M3).
   - Deleting `parse/trusted.rs` removes `snapshot::{create,write,load_mapped}`, `from_export_image`, `Staged::rename_unchanged`, `Provenance::StockBootstrap`, and `Group::BootstrapInductive` (`decls.rs:18, 37, 52-55, 561-564, 724-728`), simplifying M6b and dropping the unowned case of `Visible`.
   - S1 removes cross-call `pending_batch` from `ensure_quiescent`; S2 makes `Input::context` eager across view/mask/thaw transitions; S3 removes `Input.checks: Store` from `clear_checking_stores_for_mask`; S4 simplifies pooled stores across masks; S5 already landed at `0bb74479c8`.

---

## 1. Call alphabet at `origin/main` (`0bb74479c8`)

Audited against every `pub fn` in `kernel/src/` and every call site in `elab/src/kernel.rs` and `elab/src/kernel/worker.rs` (*read*):

| Category | Rust entry point (`0bb74479c8`) | Return | Caller (`elab/`) |
|---|---|---|---|
| **M1–M5 Session (17 calls)** | `Input::new`, builders, `declare`, `flush`, `checkpoint`, `commit_checkpoint`, `rollback`, queries, inspections, memory calls | As in `EndStatement/Calls.lean:100-118` | `kernel.rs`, `worker.rs` |
| **Root creation** | `Input::new_root(threads)` (`parse.rs:334`) | `InputId` (`root = true`) | `worker.rs:2000` |
| **Module identity & root view** | `Input::name_native_module(index, name)` (`views.rs:531`) | `Result<()>` | `worker.rs:1959, 2415` |
| | `Input::enter_root_view(index, name, imports, partial_axioms)` (`views.rs:627`) | `Result<()>` | `worker.rs:2540` |
| **View naming & inspection** *(active in M6)* | `visible_constant`, `declaration_name`, `declared`, `display_name`, `repeated`, `view_generation` (`views.rs:684-866`) | `Name` / `bool` / `u64` | `kernel.rs:171, 176-177, 259, 510, 965, 978, 993` |
| **Module artifacts** | `begin_module_artifact(module)` (`artifact/mod.rs:192`) | `Result<ModuleCheckpoint>` | `worker.rs:2349` |
| | `commit_module_artifact(cp, module, prov)` (`artifact/io.rs:23`) | `Result<Section>` (`bytes`, `hash`) | `worker.rs:2357` |
| | `rollback_module_artifact(cp)` (`artifact/mod.rs:234`) | `Result<()>` | `worker.rs:2371` |
| | `import_module_artifact(module, bytes, expected_hash)` (`artifact/io.rs:34`) | `Result<Provenance>` | `worker.rs:2452, 2564` |
| **Bootstrap snapshots** | `snapshot::write_bootstrap(input, path, sections, toolchain)` (`snapshot.rs:194`) | `io::Result<()>` | `worker.rs:2078, 2406` |
| | `snapshot::load_bootstrap_mapped(backing, sections, toolchain, threads)` (`snapshot.rs:208`) | `io::Result<InputId>` (`root = false`) | `worker.rs:2509` |
| | `snapshot::load_bootstrap_mapped_root(backing, sections, toolchain, threads)` (`snapshot.rs:225`) | `io::Result<InputId>` (`root = true`) | `worker.rs:2517` |
| **In-process freeze/thaw** | `snapshot::freeze(input)` (`snapshot/thaw.rs:43`) | `Result<Arc<Frozen>, (io::Error, Input)>` | `worker.rs:1772` |
| | `snapshot::thaw(base, threads)` (`snapshot/thaw.rs:140`) | `InputId` (`root = false`) | `worker.rs:1774, 1857` |

**Outside `Call`:** `enter_module`, `base_modules`, `base_owner`, `plan_bootstrap_recursor` are `#[cfg(test)] pub(crate)`. `snapshot::create` (`read_trusted`), `snapshot::load_mapped`, and `snapshot::path` are benchmark/CLI-only (`Kernel::load`, `elab/src/gate.rs:294`, `kernel/src/main.rs:12`) and explicitly outside `kernel_sound_dag` ([kernel-end-statement-leap.md](kernel-end-statement-leap.md) §1.6).

---

## 2. The model's extension (`KM`), steps, and lemmas M1–M3

### 2.1 Minimal abstract state

`KM` extends `Model.K` with only the module/artifact/mask state that model steps and `getDecl` observe. Display-name routing (`copies`, `copy_of`, `repeated`, `local`, `minted`) does not affect `E` or `Sound` and lives in `RepViews` (§5.1).

```lean
namespace Model

abbrev ModIdx := UInt32
abbrev Digest := Vector UInt8 32

structure Installed where
  name       : String
  hash       : Digest
  toolchain  : Digest
  provenance : Provenance
  direct     : List ModIdx
  rows       : List Name         -- section's declaration rows, in section order, by internal name

structure View where
  module  : ModIdx
  closure : List ModIdx          -- transitive import closure, itself included
  root    : Bool

structure MaskedDef where
  actualName : Name
  original   : Row               -- `original.partialFlag = true ∧ original.unsafeFlag = false`

structure MEntry extends Entry where
  owner    : Option ModIdx       -- owning module of all rows in this entry (cut automatically on rollback)
  imported : Bool

structure KM where
  entries   : List MEntry
  marks     : List Nat                                   -- entry-length marks, innermost first
  viewMarks : List (Option View × List MaskedDef)        -- parallel to `marks` (`views.begin`/`views.rollback`)
  failed    : Bool
  natives   : List (ModIdx × String)
  artifacts : List (ModIdx × Nat × Installed)            -- `(index, installedAtEntriesLen, record)`
  view      : Option View
  isRoot    : Bool
  masked    : List MaskedDef                             -- active partial-axiom masks in `view`

/-- Underlying 1a `K` projection (`entries.map (·.toEntry)`). -/
def KM.toK (k : KM) : K := ⟨k.entries.map (·.toEntry), k.marks, k.failed⟩

/-- Owning module of an installed row name, derived directly from `k.entries`. -/
def KM.ownerOf (k : KM) (n : Name) : Option ModIdx :=
  (k.entries.find? (fun e => e.rows.any (·.name == n))).bind (·.owner)

/-- Active installed artifact for module index `idx`. -/
def KM.artifactOf (k : KM) (idx : ModIdx) : Option Installed :=
  (k.artifacts.find? (fun p => p.1 == idx)).map (·.2.2)

/-- A row visible to declarations in the current view. -/
def Visible (k : KM) (n : Name) : Prop :=
  match k.view with
  | none => True
  | some v => match k.ownerOf n with | none => True | some o => o ∈ v.closure

/-- Rows as observed by `getDecl`: masked partial defs appear as unsafe axioms while `view` is open. -/
def KM.effectiveRows (k : KM) : List Row
```

`KM.init root` has empty `entries`, `marks`, `viewMarks`, `natives`, `artifacts`, `masked`, `failed := false`, `view := none`, `isRoot := root`. Putting `owner` on `MEntry`, tagging each artifact record with the `entries.length` at which it was installed, and keeping `viewMarks` parallel to `marks` means both ordinary `rollback` (even across nested checkpoints containing imports or committed modules, `parse/transaction.rs:520, 603`) and `rollbackModule` restore `ownerOf`, `artifacts`, `view`, and `masked` cleanly by truncation.

### 2.2 Why views, copies, masks, and multi-`Quot` do not complicate `Sound`

1. **Copies and diamond `subsumes`/`canonical_ranks` (`views.rs:288-418, 476-511`) never alter `E`.** Every copy is installed at its own distinct structural `Name`; `select`/`subsumes` only update `views.local` in `RepViews`, so no calculus equivalence between subsuming copies is needed.
2. **Partial-axiom masking leaves safe rows and `E` invariant (`effectiveRows_safe_eq`):** `select_partial_axioms` (`views.rs:222-257`) swaps `partialFlag = true` (`safe = false`) with `unsafeFlag = true, Kind::Axiom` (`safe = false`). Hence `k.effectiveRows.filter Row.safe = logical k.toK.entries`: `E`, `Roles`, `Pred`, and every safe judgment are unchanged across mask entry/exit, while `k.masked` simulates `getDecl` on masked flagged rows.
3. **Multiple `Quot` families are already covered by 1a §6.4.** Every `.quotient .type fam eqName` installs its own `Entry.quot ηEq`, and `check_quotient_member` / `check_quotient_members` enforce per-family uniqueness (`QuotUnique`).
4. **Spelled names resolved by a declaration's view and Lemma M1 (`cone_in_closure`):**
   In `parse/views.rs:799-802` (*read*), `Input::spelling` resolves a spelling only when `self.views.visible(n)` holds. Moreover, of the 25 names in `spelledNames` (`synthetic::SPELLINGS`, `synthetic.rs:29-33`), 20 belong to `fixedNames` (`builtins::fixed_artifact_name`, `builtins.rs:55-60`); the remaining 5 (`And`, `outParam`, `semiOutParam`, `optParam`, `autoParam`) are only ever tested by the kernel on constants already present in the submitted/unfolded term (`nbe.rs:3757`, `inductive::Gadgets`) — never introduced without a mention. Thus in M6, every entry's `e.spelled` (1a §2 & §5) is taken as `{n ∈ fixedNames ∩ spelledNames | Visible k n ∧ n declared in k}`, so `e.spelled ⊆ fixedNames ∩ spelledNames` (hence fixed pointwise by every `Renaming`) and every row named in `e.spelled` is visible to `e.owner`.

**Lemma M1 (`cone_in_closure`).** In a reachable state (`KM.Inv k`), for every entry `e ∈ k.entries` with `e.owner = some o`, every row in `cone e.spelled before e.decl e.rows` is owned by a module in `o`'s import closure (or unowned, which cannot occur in an artifact module since `open_module_artifact` refuses unowned declarations, `mod.rs:187-189`). *Proof.* By induction along `k.entries`: `RowsOf` inside an open view requires every mentioned constant/projection and literal/quotient prerequisite to satisfy `Visible` (`check_dependencies`, `parse.rs:1578-1622`; `get_dependency`, `views.rs:1000-1010`; `spelling`, `views.rs:799-809`), `KM.Inv` requires `∀ n ∈ e.spelled, VisibleAt e.owner n`, and module closures are transitive (`views.rs:180-194`). ∎

### 2.3 Steps and `KM.Inv`

`Step` is parameterized by `blake3 : List UInt8 → Digest` (instantiated at `b.blake3` in `kernel_sound_dag`). The 1a steps lift to `KM`:
- `declareNow` / `declareDeferred`: require `sp ⊆ fixedNames ∩ spelledNames` with `∀ n ∈ sp, Visible k n`, every mentioned name and literal/quotient prerequisite `Visible k`, `isRoot` protection and `check_quotient_member`, and append `MEntry` with `owner := k.view.map (·.module)` and `imported := false`.
- `checkpoint`: requires `k.FlushOK`, pushes `k.entries.length` to `marks` and `(k.view, k.masked)` to `viewMarks`.
- `commit`: requires `k.FlushOK`, pops both `marks` and `viewMarks`.
- `rollback`: when `k.marks = m :: ms` and `k.viewMarks = (v, mask) :: vms`, sets `entries := k.entries.take m`, `marks := ms`, `viewMarks := vms`, `artifacts := k.artifacts.filter (·.2.1 ≤ m)`, `view := v`, `masked := mask`, `failed := false`.

New `Ok` steps (with standard refused variants):

```lean
-- Parameterized by `(blake3 : List UInt8 → Digest)`:
| nameNative : k.failed = false → k.marks = [] → freshNative i s k →
    Step blake3 k (.nameNative i s) .ok { k with natives := (i, s) :: k.natives }
| beginModule : k.failed = false → k.isRoot = false → k.view = none →
    NoUnowned k → ImportsInstalled k M → ValidMask k M.partialAxioms → k.toK.FlushOK →
    let v := some ⟨M.index, closureOf k M, false⟩
    let mask := maskOf k M.partialAxioms
    Step blake3 k (.beginModule M) .ok
      { k.flushed with marks := k.entries.length :: k.entries.length :: k.marks,
                       viewMarks := (v, mask) :: (none, []) :: k.viewMarks,
                       view := v, masked := mask }
| commitModule : k.view = some v → v.module = M.index → k.toK.FlushOK →
    k.marks = m₁ :: m₂ :: ms → k.viewMarks = _ :: _ :: vms →
    SectionOf k M σ → Encodes σ bytes → blake3 bytes = h →
    Step blake3 k (.commitModule M prov) (.section bytes h)
      { k.flushed with marks := ms, viewMarks := vms, view := none, masked := [],
                       artifacts := (M.index, k.entries.length,
                         ⟨M.name, h, M.toolchain, prov, M.imports, σ.rowNames⟩) :: k.artifacts }
| importModule : k.failed = false → k.view = none → NoUnowned k → k.toK.FlushOK →
    blake3 bytes = h → Encodes σ bytes → RefsInstalled k M σ →
    Realized k M σ ν new → (∀ e ∈ new, e.checked = true ∧ e.owner = some M.index ∧ e.imported = true) →
    (∀ i (hi : i < new.length),
      let pre := (k.flushed.entries ++ new.take i).map (·.toEntry)
      RowsOf pre new[i].decl new[i].rows ∧
      Checks new[i].spelled pre new[i].decl new[i].rows ∧
      new[i].spelled ⊆ fixedNames ∩ spelledNames ∧
      ∀ n ∈ new[i].spelled, VisibleInClosure k M n) →
    Step blake3 k (.importModule M bytes h) .ok
      { k.flushed with entries := k.flushed.entries ++ new,
                       artifacts := (M.index, k.flushed.entries.length + new.length,
                         ⟨M.name, h, M.toolchain, σ.provenance, M.imports, rowNamesOf new⟩) :: k.artifacts }
| rollbackModule : k.marks = m₁ :: m₂ :: ms → k.viewMarks = _ :: (v₂, mask₂) :: vms →
    Step blake3 k .rollbackModule .ok
      { k with entries := k.entries.take m₂, marks := ms, viewMarks := vms,
               artifacts := k.artifacts.filter (·.2.1 ≤ m₂),
               failed := false, view := v₂, masked := mask₂ }
| enterRootView : k.failed = false → k.isRoot = true → k.marks ≠ [] → k.view = none →
    ImportsEntered k imports → ValidMask k axioms →
    Step blake3 k (.enterRootView i s imports axioms) .ok
      { k with view := some ⟨i, closureOf' k imports, true⟩, masked := maskOf k axioms }
| writeBootstrap : k.failed = false → k.isRoot = false → k.marks = [] → k.view = none →
    AllChecked k → NoUnowned k → SectionsMatch k secs tc →
    Step blake3 k (.writeBootstrap path secs tc) (.bytes imgBytes) k
| loadBootstrap (isRoot : Bool) :
    -- initialized from writer's `k_W` (with `marks = []`, `viewMarks = []`, `view = none`, `masked = []`, `isRoot := isRoot`)
| freeze : k.failed = false → k.isRoot = false → k.marks = [] → k.view = none → AllChecked k →
    -- produces `FrozenK := k`
| thaw : -- new input initialized from `FrozenK` (`isRoot := false`)
```

`KM.Inv` extends 1a's `Inv k.toK` with: `k.viewMarks.length = k.marks.length`; `artifacts` timestamps monotone and `≤ k.entries.length`; every installed artifact's `rows` are installed rows owned by its module in order; `ArtifactsClosed` (every import named by an installed artifact is installed); `FixedNamesUnrelocated` (in native modules, every `fixedNames` row keeps its exact name); `QuotUnique` (per-family uniqueness and same-module ownership); `spelledVisible` (`∀ e ∈ k.entries, e.spelled ⊆ fixedNames ∩ spelledNames ∧ ∀ n ∈ e.spelled, VisibleAt e.owner n`); and `masked` contains only installed partial rows.

### 2.4 Host-parametric `Checks`, Lemmas M2 and M3, and per-judgment store invariant

Using 1a §5's `cone (sp : List Name) (before : List Entry) (d : Decl) (rs : List Row)`, `Renaming` (`f`, `inj`, `fixed : ∀ n ∈ fixedNames, f n = n`), `RecStable ν rs`, `Hosts P ν C`, and `Checks sp before d rs`:

- **Lemma M2 (`checks_rename`).** If `Checks sp before d rs`, `sp ⊆ fixedNames`, `φ : Renaming`, `RecStable φ rs`, and `cone sp before' (d.rename φ) (rs.map (·.rename φ)) = (cone sp before d rs).map (·.rename φ)` as sets, then `Checks sp before' (d.rename φ) (rs.map (·.rename φ))`. *Proof.* Since `sp ⊆ fixedNames`, `φ.f` fixes every `n ∈ sp`. For any host `(P, ν)` of the renamed cone with `RecStable ν (rs.map (·.rename φ))`, `(P, ν ∘ φ)` hosts `cone sp before d rs` and satisfies `RecStable (ν ∘ φ) rs` (a recursor row `r` of `rs` named `.str base s` has `(r.rename φ).name = .str (φ.f base) s` by `RecStable φ rs`, and it is a recursor row of the renamed rows, so `ν.f (.str (φ.f base) s) = .str ((ν.f ∘ φ.f) base) s`); apply `Checks sp before d rs` at `(P, ν ∘ φ)`. ∎
- **Lemma M3 (`rowsOf_rename`).** Under the same cone condition, `RecStable φ rs`, freshness of the renamed row names in `before'`, and receiver per-family quotient uniqueness (`check_quotient_member`), `RowsOf before d rs → RowsOf before' (d.rename φ) (rs.map (·.rename φ))`. *Proof.* Per declaration kind: positive conditions (`ReservedOK` prerequisites, stored constructors read by `BlockLayout`, `HasCanonicalEqAt`, quotient family prerequisites) read rows inside the cone; freshness and per-family quotient uniqueness are hypotheses; syntactic relations (`BlockLayout` including uniform occurrences, `group_order`, `has_own_prefix`, confined R1–R4, generated recursor names via `RecStable φ rs`, and `canonicalQuotTypeAt` / the 4-name exact-quotient guard via `φ.fixed`) are equivariant under `Renaming`. ∎
- **Per-judgment store invariant for milestones 3–4 (no change to `Layered/Nbe`):** Every cached entry in a worker `Store` (WHNF, inferred type, positive conversion, native verdict) is a judgment about terms that holds in every host `(P, ν)` of those terms' cone. Every rule in `Layered/Nbe` (`MotiveEval`/`MotiveConv`) already quantifies over all `L : LogicalWorld` agreeing with the rule's input names (`WorldAgreesC`), and `LogicalWorld` carries no names; the renaming lives solely in the map from kernel ids to model names. One item for the re-pin: the footprint of a judgment contains every spelling the context resolved (`GenContextC.Resolved`, `CFootprint.ofSpelling`, `L/Nbe/Motives.lean:88, 152`; *read* at `4a07cef17c`, where the list is the older kernel's). For the cone of 2.2 item 4 to be the footprint, the unconditional part of the footprint at the reworked kernel is the 20 fixed spellings, and `And` and the four binder gadgets enter it through the constant that mentions them, which is how the kernel uses them (`nbe.rs:3757`, `inductive.rs:540-577`; *read*). That is a change to the definition of `Resolved` and to the lemmas that use the five, not to the `∀ L` form.

---

## 3. Abstract sections and zero-premise accounting

### 3.1 Abstract sections (`ASection` and `Encodes`)

Matching `artifact/mod.rs:353-459`, `decls.rs:39-246`, `arena.rs:92-257` (*read*):

```lean
inductive DRef | self (row : Nat) | dep (slot : Nat) (row : Nat)
inductive STerm -- `Term` with `const (r : DRef) (us : List ULevel)` and `proj (owner : DRef) …`

structure SRow where
  display     : Name
  parent      : Option Nat
  params      : List Name
  type        : STerm
  kind        : SKind
  unsafeFlag  : Bool
  partialFlag : Bool
  identity    : SIdentity

structure ASection where
  name       : String
  provenance : Provenance
  direct     : List (String × Digest)
  referenced : List (String × Digest)
  blocks     : List (List SRow)

/-- `bytes` is the wire form of `σ`, via the trunk's pure decoder (`ModuleWire.lean`, 384 lines). -/
def Encodes (σ : ASection) (bytes : List UInt8) : Prop :=
  ModuleWire.decodeSection bytes = some σ.records

def ASection.inst (σ : ASection) (own : Nat → Name) (deps : Nat → Nat → Name) : List Row
def SectionOf (k : KM) (M : ModuleArg) (σ : ASection) : Prop
def Realized (k : KM) (M : ModuleArg) (σ : ASection) (ν : Nat → Name) (new : List Entry) : Prop
def RefsInstalled (k : KM) (M : ModuleArg) (σ : ASection) : Prop
```

Because `Encodes` is defined through the deterministic function `ModuleWire.decodeSection`, a byte vector determines at most one writer-shaped `ASection`.

### 3.2 Zero-premise accounting — module artifacts (`kernel/src/artifact/*`)

Every fact relied on at `import_module_artifact` is closed either by a reader check or by the writer's theorem (+ `HasBlake3Collision` disjunction):

| Fact needed on import | Closed by | Rust site (`0bb74479c8`) / Lean lemma |
|---|---|---|
| Byte digest matches `expected_hash` | **Reader check** | `artifact/mod.rs:316` |
| Wire envelope (`MAGIC`, `VERSION = 2`, toolchain, provenance, module name, direct imports names+hashes+order, no trailing bytes) | **Reader check** | `manifest.rs:58-90`, `mod.rs:519`, `wire.rs:91-97` |
| Sparse referenced modules lie in `closure(M) \ {M}`, distinct, matching name, toolchain, installed hash | **Reader check** | `manifest.rs:94-123` |
| Transitive dependency artifacts in receiver came from identical bytes as in writer | **Writer (`manifest_written`) + collision disjunction (Lemma D)** | `manifest.rs:25-56, 82-121` |
| All `.name`/`.level`/`.term` wire refs have `slot = SELF_SLOT` | **Writer (`writer_tables_self_only`)** | `arena.rs:136-257` |
| Non-`SELF_SLOT` `.decl` wire refs index valid rows of `sparse[slot]` matching writer's declarations | **Writer (`writer_decl_ref_exact`)** | `arena.rs:100-134`, `mod.rs:157-176` |
| Decoded tables match writer's trees renamed by `σ` | **Writer (`encoder_tables`) + Reader (`tables_read`, `terms_read`)** | `arena.rs:442-638` |
| Local names fresh, duplicate-free, non-copy-display, preserve `rec`/`rec_k` parent suffix, fix `fixedNames` | **Reader (`directory_read`, `check_relocation`) + Writer (`block_order`)** | `decls.rs:68-85, 323-375` |
| Block order, flags, universe param `Nodup`/scoping, closedness, acyclic forward refs, inductive links | **Both Writer + Reader checks** | `decls.rs:385-658, 718-882` |
| Safe declaration typing, unfolding, erased theorem proof `v_W`, `BlockEv`, `BlockLayout` (incl. S5 & M1c R1–R4) | **Writer (`Inv`, flushed before encode at `mod.rs:268-273`) + M2, M3** | `mod.rs:268-273` |
| Quotient family uniqueness & same-module ownership | **Reader (`quotient::check_replayed`, `check_quotient_member`)** | `decls.rs:729-731`, `quotient.rs:90-115` |
| Partial block validity under receiver's mask | **Reader (re-declares via `input.mutual_definitions`)** | `decls.rs:702-717` |
| Literal support (`Nat`/`String`) present & visible at exact fixed names | **Reader (`literal_dependencies`) + Writer `FixedNamesUnrelocated`** | `mod.rs:522-526`, `decls.rs:405-410` |

### 3.3 Zero-premise accounting — bootstrap flat images & `freeze`/`thaw`

| Fact needed on `load_bootstrap_mapped{,_root}` / `thaw` | Closed by | Rust site (`0bb74479c8`) / Lean lemma |
|---|---|---|
| Alignment, magic/version/ABI/source `(0,0)`, disjoint in-bounds directory, counts, hash-table capacities, hint bounds | **Reader (`Image::load`, `read_directory`)** | `flat.rs:174-250, 301-317` (`Image/LoaderAgrees.lean`) |
| All 9 `Pages`-backed tables (`nodes`, `meta`, `levels`, `level_map`, `names`, `name_keys`, `name_map`, `name_intern`, `decls`) + `free_names` + `hints` decode identically to writer's `Input` (fresh AND `shared_base_image` extending branches) | **Writer (`snapshot_encode_fresh`, `snapshot_encode_extending`) + extracted `Pages`** | `snapshot/encode.rs:231-675`, `decode.rs:51-226`, `thaw.rs:166-216`, `storage/page_cache.rs` |
| `BOOTSTRAP` registry (magic, toolchain, exact `sections`/hashes, `DECLS`/`DECL_INDEX` 1-to-1 match, total duplicate-free `OwnerMap`, `MappedArtifactRows`, `copies`/`copy_of`/`repeated`) | **Writer (`encode_bootstrap_registry_spec`) + Reader (`decode_bootstrap_registry`)** | `artifact/io/bootstrap.rs:13-260`, `views/bootstrap.rs:37-101`, `storage/packed.rs:46-350` |
| Quotient family uniqueness across loaded image | **Reader (`check_quotient_members`)** | `snapshot.rs:217`, `views.rs:964-995` |
| `hints.packed` hash-cons lookup soundness | **Consumer check (`matches_hint` checks full node equality)** | `scope_backend.rs:403-408` ([stateful-layer-premises.md](stateful-layer-premises.md) F3) |
| `freeze`/`thaw`: quiescent preflight, `native::record` `HolderOK` & `native_authorized_phys_frame`, `renew_pages` read invariance, independent `Input` sharing sealed bases/views | **Simulation lemmas F (`freeze_sim`, `thaw_sim`)** | `snapshot/thaw.rs:43-163` |

---

## 4. Multi-process DAG companion theorem (`kernel_sound_dag`, §1.6)

**Relation to `kernel_sound` (§1.4):** `kernel_sound` stays on the 17-call session alphabet (single-run, no modules or snapshots). Every module, view, snapshot, and `freeze`/`thaw` call is covered by `kernel_sound_dag` below (including a single-run family `[tr]`).

### 4.1 Extended calls, transcript predicates, and statement (unconditional disjunctive form)

`CallM6` extends `Call` (`EndStatement/Calls.lean:98-120`) with the 16 calls of §1 (`newRoot`, `nameNativeModule`, `enterRootView`, `visibleConstant`, `declarationName`, `declared`, `displayName`, `repeated`, `viewGeneration`, `beginModuleArtifact`, `commitModuleArtifact`, `rollbackModuleArtifact`, `importModuleArtifact`, `writeBootstrap`, `loadBootstrapMapped`, `loadBootstrapMappedRoot`, `freeze`, `thaw`). Under the `Staged` OS file-I/O host external (`snapshot.rs:109-160`), `CallReturnM6 (.writeBootstrap iid path secs tc)` records `Result (List UInt8)` (`.Ok bytes`, the exact byte sequence written to `BufWriter<File>` before `Staged::rename` publishes it to `path`); `CallReturnM6 (.commitModuleArtifact iid cp arg prov)` records `Result (List UInt8 × Digest)` (`.Ok (bytes, hash)`). `InventoryModeledM6 b` asserts that every `leap-kernel` entry point called by `elab/src/kernel/worker.rs` and non-benchmark `elab/src/kernel.rs` belongs to `CallM6` (excluding benchmark-only `snapshot::{create,load_mapped,path}`).

```lean
namespace Leap.Statement

structure Site where
  run : Nat
  ev  : Nat
  deriving DecidableEq

/-- All section byte vectors emitted by `Ok` `commitModuleArtifact` events in `F`. -/
def emittedSections (F : List TranscriptM6) : List (List UInt8) :=
  F.flatMap fun tr => tr.filterMap fun ev =>
    match ev.call, ev.ret with
    | .commitModuleArtifact _ _ _ _, .Ok (bytes, _) => some bytes
    | _, _ => none

/-- Causal wiring of a finite acyclic family of transcripts `F`:
    every `Ok` artifact import points to an earlier `Ok` commit emitting the exact same bytes;
    every `Ok` bootstrap load points to an earlier `Ok` `writeBootstrap` emitting the exact same image bytes;
    every `Ok` `thaw` borrows a `FrozenId` returned by an earlier `Ok` `freeze` in the same run. -/
structure DagWiring (F : List TranscriptM6) where
  importSrc     : Site → Option Site
  snapshotSrc   : Site → Option Site
  acyclic       : ∀ s t, (importSrc s = some t ∨ snapshotSrc s = some t) →
                    t.run < s.run ∨ (t.run = s.run ∧ t.ev < s.ev)
  importMatch   : ∀ k tr_k i ev iid arg bytes hash prov,
                    F[k]? = some tr_k → tr_k[i]? = some ev →
                    ev.call = .importModuleArtifact iid arg bytes hash → ev.ret = .Ok prov →
                    ∃ t tr_j ev_j iid_j cp_j arg_j prov_j,
                      importSrc ⟨k, i⟩ = some t ∧ F[t.run]? = some tr_j ∧ tr_j[t.ev]? = some ev_j ∧
                      ev_j.call = .commitModuleArtifact iid_j cp_j arg_j prov_j ∧
                      ev_j.ret = .Ok (bytes, hash)
  snapshotMatch : ∀ k tr_k i ev bytes secs tc threads iid',
                    F[k]? = some tr_k → tr_k[i]? = some ev →
                    (ev.call = .loadBootstrapMapped bytes secs tc threads ∨
                     ev.call = .loadBootstrapMappedRoot bytes secs tc threads) → ev.ret = .Ok iid' →
                    ∃ t tr_j ev_j iid_j path_j,
                      snapshotSrc ⟨k, i⟩ = some t ∧ F[t.run]? = some tr_j ∧ tr_j[t.ev]? = some ev_j ∧
                      ev_j.call = .writeBootstrap iid_j path_j secs tc ∧ ev_j.ret = .Ok bytes
  thawInRun     : ∀ k tr_k i ev fid threads iid',
                    F[k]? = some tr_k → tr_k[i]? = some ev →
                    ev.call = .thaw fid threads → ev.ret = .Ok iid' →
                    ∃ j < i, ∃ ev_j iid_j, tr_k[j]? = some ev_j ∧
                      ev_j.call = .freeze iid_j ∧ ev_j.ret = .Ok fid

/-- Explicit BLAKE3 collision between two distinct module sections written by runs in `F`. -/
def HasBlake3Collision (b : BuildIdentity) (F : List TranscriptM6) : Prop :=
  ∃ s₁ s₂, s₁ ∈ emittedSections F ∧ s₂ ∈ emittedSections F ∧ s₁ ≠ s₂ ∧ b.blake3 s₁ = b.blake3 s₂

/-- Handle meanings across `F`: extends §1.2's `Readable` per run with rollback across
    `rollbackModuleArtifact`, inheritance across `thaw` and `loadBootstrapMapped{,Root}`,
    and readability of handles returned by `declarationName` / `displayName`. -/
structure ReadableDag (F : List TranscriptM6) (W : DagWiring F)
    (ms : Nat → Nat → InputId → Meaning) : Prop where
  perRun   : ∀ k tr_k, F[k]? = some tr_k → ReadableM6 tr_k (ms k)
    -- `ReadableM6` is §1.2's `Readable` with `kept`/`restored` treating `rollbackModuleArtifact`
    -- as restoring `ms` to its matching `beginModuleArtifact`, and `declarationName`/`displayName`
    -- returning a handle defined in `ms k (i + 1) iid`.
  thawed   : ∀ k tr_k i ev fid threads iid' j ev_j iid_f,
    F[k]? = some tr_k → tr_k[i]? = some ev → ev.call = .thaw fid threads → ev.ret = .Ok iid' →
    j < i → tr_k[j]? = some ev_j → ev_j.call = .freeze iid_f → ev_j.ret = .Ok fid →
    ms k (i + 1) iid' = ms k j iid_f
  loaded   : ∀ k tr_k i ev bytes secs tc threads iid' t tr_j ev_j iid_w path_j,
    F[k]? = some tr_k → tr_k[i]? = some ev →
    (ev.call = .loadBootstrapMapped bytes secs tc threads ∨
     ev.call = .loadBootstrapMappedRoot bytes secs tc threads) → ev.ret = .Ok iid' →
    W.snapshotSrc ⟨k, i⟩ = some t → F[t.run]? = some tr_j → tr_j[t.ev]? = some ev_j →
    ev_j.call = .writeBootstrap iid_w path_j secs tc → ev_j.ret = .Ok bytes →
    ms k (i + 1) iid' = ms t.run t.ev iid_w

/-- Per-input accepted state tracked recursively along `W.acyclic`:
    settled declarations, pending declarations, open module's committed declarations,
    checkpoint stacks, and resolved `Eq` name for each `.quotient _ .type`.
    On `importModuleArtifact` at `⟨k, i⟩`, `importRen ⟨k, i⟩` supplies the receiver's
    injective renaming `σ` (existentially quantified alongside `ms`), appending the producer
    `W.importSrc ⟨k, i⟩`'s committed `Decl` list (with theorem proof terms!) renamed by `σ`
    and its renamed `quotEq` entries. On `loadBootstrapMapped{,Root}` and `thaw`, the new
    input inherits the producer's `(settled, [], none, [], quotEq)` verbatim. -/
def acceptedDagState (F : List TranscriptM6) (W : DagWiring F)
    (ms : Nat → Nat → InputId → Meaning) (importRen : Site → Renaming)
    (k i : Nat) (iid : InputId) : AcceptedStateM6
def acceptedDag F W ms importRen k i iid : List Decl := (acceptedDagState F W ms importRen k i iid).settled
def quotEqOf    F W ms importRen k i iid : Name → Option Name := (acceptedDagState F W ms importRen k i iid).quotEq

/-- `DepClosed` extended with `quotEqOf`: for any `.quotient s .type` in `ds'`, the `Eq`
    declaration resolved in its view (`quotEqOf s.name`) is also in `ds'` (vacuous outside
    import roots, where `` `Eq `` ∈ `spelledNames`). -/
def DepClosedM6 (quotEqOf : Name → Option Name) (ds ds' : List Decl) : Prop :=
  DepClosed ds ds' ∧
  ∀ d ∈ ds', ∀ s, d = .quotient s .type →
    ∀ eqNm, quotEqOf s.name = some eqNm →
      ∀ d₀ ∈ ds, eqNm ∈ d₀.sigs.map (·.name) → d₀ ∈ ds'

/-- `AnswerHoldsM6`: extends §1.10's `AnswerHolds` to M6 calls.
    - Queries (`whnfUnder`, `inferUnder`, `defEqUnder`) and `getDecl`: identical to §1.10
      (note: a masked partial row returns `unsafeFlag = true`, still satisfying `unsafeFlag ∨ partialFlag`).
    - `commitModuleArtifact` returning `Ok (bytes, hash)`: `hash = b.blake3 bytes`
      (wire-level semantic soundness is witnessed whenever any run imports `bytes`).
    - Naming/view queries (`visibleConstant`, `declarationName`, `declared`, `displayName`,
      `repeated`, `viewGeneration`) and lifecycle calls (`newRoot`, `nameNativeModule`,
      `enterRootView`, `begin`/`rollback`/`importModuleArtifact`, `write`/`loadBootstrap`,
      `freeze`/`thaw`): `True` (handle agreement is in `ReadableDag`, accepted declarations in `Realizes`). -/
def AnswerHoldsM6 (b : BuildIdentity) {ζ : Sigs} (E : Env ζ) (ρ : Roles E) (ds : List Decl)
    (m : Meaning) (ev : EventM6) : Prop :=
  match ev.call, ev.ret with
  | .commitModuleArtifact _ _ _ _, .Ok (bytes, hash) => hash = b.blake3 bytes
  | .session c, r => AnswerHolds E ρ ds m ⟨c, r⟩     -- the 17 session calls, as in §1.10
  | _, _ => True

/-- Unconditional companion multi-process soundness theorem (§1.6, zero external-root premises):
    either `F` exhibits an explicit BLAKE3 collision between two distinct sections it wrote,
    or every run satisfies all four clauses of `kernel_sound` and `EnvExtends`. -/
theorem kernel_sound_dag (b : BuildIdentity) :
    NonVacuous b ∧
    InventoryModeledM6 b ∧
    ∀ (F : List TranscriptM6) (W : DagWiring F),
      (∀ k tr, F[k]? = some tr → RunsM6 b tr) →
      HasBlake3Collision b F ∨
      ∃ ms (importRen : Site → Renaming), ReadableDag F W ms ∧
      ∀ k tr, F[k]? = some tr →
        ∃ (envAt : (i : Nat) → i ≤ tr.length → InputId → Σ ζ : Sigs, Σ E : Env ζ, Roles E),
          (∀ i (hi : i ≤ tr.length) iid,
            EnvWF (E i hi iid) ∧
            Realizes (E i hi iid) (ρ i hi iid) (acceptedDag F W ms importRen k i iid) ∧
            (∀ j ev, j < i → tr[j]? = some ev → ev.input = iid → ev.SinceLastRollback tr j i →
              AnswerHoldsM6 b (E i hi iid) (ρ i hi iid)
                (acceptedDag F W ms importRen k i iid) (ms k (j + 1) iid) ev) ∧
            (∀ ds', ds'.Sublist (acceptedDag F W ms importRen k i iid) →
              DepClosedM6 (quotEqOf F W ms importRen k i iid)
                (acceptedDag F W ms importRen k i iid) ds' →
              StandardAxioms ds' →
              ∃ (ζ' : Sigs) (E' : Env ζ') (ρ' : Roles E'),
                EnvWF E' ∧ Realizes E' ρ' ds' ∧ Consistent E')) ∧
          (∀ i₀ i (hi₀ : i₀ ≤ tr.length) (hi : i ≤ tr.length) iid,
            i₀ ≤ i → NoRollbackBetween tr iid i₀ i →
            EnvExtends (E i₀ hi₀ iid) (ρ i₀ hi₀ iid) (E i hi iid) (ρ i hi iid))
```

### 4.2 Proof architecture (`dag_trace_sim`, Lemma D, and Lemma D′)

By excluded middle on `HasBlake3Collision b F`: if a collision exists, the left disjunct holds immediately; otherwise every pair of sections in `emittedSections F` with equal BLAKE3 hashes is byte-for-byte equal.

Under no collision, proceed by strong induction on `(k, i)` (well-founded by `W.acyclic`), carrying a certified product registry `CertReg` over all sites `< (k, i)` (`CertSection` with writer's `k_W`, `KM.Inv k_W`, `SectionOf`, `Encodes`; `CertSnapshot` with quiescent `k_W`, `KM.Inv k_W`, `Rep`; `CertFrozen` with `k_F`, `KM.Inv k_F`, `RepFrozen`) and per-input `Rep`/`RepFailed` + `KM.Inv`:

- **Commit (`W`):** Flushes, applies `commit_encodes` to get `σ` with `SectionOf k M σ`, `Encodes σ bytes`, `b.blake3 bytes = h`, records `CertSection ⟨k, i⟩ bytes` in `CertReg`, steps `KM.Inv`.
- **Import (`R` + Lemma D + Lemma D′ + M1–M3):** Look up `t = W.importSrc ⟨k, i⟩ < ⟨k, i⟩` in `CertReg` to get writer `k_W`, `KM.Inv k_W`, and writer-shaped `σ` with `SectionOf k_W M_W σ` and `Encodes σ bytes`. Apply `import_realizes` (`R`) to get `RefsInstalled k M σ` and `Realized k M σ ν new` with injective, fresh `ν` fixing `fixedNames` and keeping each recursor row's last component.
  - **Lemma D (`deps_correspond`):** For each section `σ` references, the receiver's and writer's installed artifacts have equal BLAKE3 hashes (`RefsInstalled` + `manifest_written`), hence equal bytes (by `¬ HasBlake3Collision b F`), hence equal `ASection` (by `Encodes`). By induction on the reference graph depth, their rows correspond under a single injective finite partial map `φ_part` (consistent across overlapping closures because each mapping is determined by the two inputs' namings of the same abstract rows), extended on `M`'s own rows by `ν ∘ ν_W⁻¹`, fixing every name in `dom(φ_part) ∩ fixedNames`, and mapping no non-fixed name into `fixedNames` (since `FixedNamesUnrelocated` holds on both sides and relocated copies carry the `_leap_copy` component, which no name in `fixedNames` has).
  - **Lemma D′ (`renaming_of_partial`):** Because `Name \ fixedNames` is countably infinite and `dom(φ_part) \ fixedNames` and `ran(φ_part) \ fixedNames` are finite of equal cardinality, `φ_part` extends to a total injective `φ : Renaming` fixing `fixedNames`, with `RecStable φ e.rows` for every entry `e` of `M`: each recursor row of `M` and the type it is named from are rows of `M`, so both are in `dom(φ_part)`, and the reader keeps the recursor's last component under the relocated type (`decls.rs:338`). No condition is put on names of the shape `T.rec_k` that are not rows.
  - Set `importRen ⟨k, i⟩ := φ` and set `new` to the writer's entries of `M` renamed by `φ` (preserving theorem proof terms, with `spelled := e.spelled` unchanged since `e.spelled ⊆ fixedNames`, `owner := some M.index`, `checked := true`, `imported := true`). By `SectionOf` and `Realized` at the same `σ`, their rows equal the rows `R` installed. By M1 (`cone_in_closure`), each entry's `cone e.spelled` lies in `M`'s closure, so the cone condition of M2 (`checks_rename`) and M3 (`rowsOf_rename`) holds; `RowsOf` and `Checks` follow from the writer's `KM.Inv k_W`. Step `importModule` preserves `KM.Inv` and `Rep`.
- **Snapshot write / load (`I`) and `freeze` / `thaw` (`F`):** `writeBootstrap` records `CertSnapshot`; `loadBootstrapMapped{,Root}` looks up `W.snapshotSrc ⟨k, i⟩` and establishes `Rep s' k_W'` directly (carrying `KM.Inv k_W'`); `freeze`/`thaw` do the same in-process via `CertFrozen`.
- **Projection to §1.6:** Identical to milestone 5 ([stateful-layer-end.md](stateful-layer-end.md) §§2.2–2.5), using `extendPred` at every settled entry (live or imported) and instantiating 1a's host-parametric `Checks` at `ν = Renaming.id` for clause 4 (note `e.spelled ⊆ spelledNames`, covered by `DepClosed`).

---

## 5. Rust simulation lemmas and `RepViews` / `RepPacked` / `RepFrozen`

### 5.1 Relation extensions

- **`RepViews s k` (replaces `ViewsIdle`):** Ties all 23 fields of `ModuleViews` + `OwnerMap` + `MappedArtifactRows` to `k : KM`: module registry (`modules`, `ordinals_by_name`, `names`, `parents`, `closures`, `identities`, `native_modules`, `native_indices`), `owners = k.owner`, `artifacts = k.artifacts`, active view (`current`, `direct_imports`, `installed_blocks`), `partial_definitions = k.masked`, display routing (`copies`, `copy_of`, `repeated`, `local`, `minted`), plus the **`Eq`-route immutability invariant** (once `visible_constant("Eq")` resolves to an installed visible declaration `eq₀` inside `views.current`, `views.local["Eq"]` cannot change while `views.current` stays open — proved from `views.rs:451, 712, 717, 888`). Flagged rows of `s.env` match `k.effectiveRows`; safe rows match `logical k.entries` identically (`effectiveRows_safe_eq`).
- **`RepPacked s k` (generalizes `InputUnpacked`):** Covers flat-backed `storage::Map`, `Base`, `OwnerMap`, `MappedArtifactRows`, and `HintIndex` alongside local overlays, discharging `PagesTrimLaw` and mapped-base read laws from the extracted `storage/page_cache.rs` and `flat.rs`.
- **`RepFrozen fr k`:** Ties `Arc<Frozen>`'s sealed 9 tables, views, and recorded `verdicts` (`HolderOK`) to quiescent `k : KM`.

### 5.2 Named simulation lemmas (uniform 3.4 shape)

- **W (`commit_encodes`):** `encoder_tables` (first-use table order; `writer_tables_self_only`), `writer_decl_ref_exact`, `write_decl_records`, `block_order`, `manifest_written` → `SectionOf k M σ ∧ Encodes σ bytes ∧ blake3 bytes = h`. (Proves the trunk's unproved `WriterDecodes`, `L/Check/WriterDecodes.lean:42`.)
- **R (`import_realizes`):** `manifest_read`, `tables_read`, `directory_read` (fresh, duplicate-free, `rec`/`rec_k` suffix, `check_relocation` fixing `fixedNames`), `terms_read`, `blocks_read`, `links_valid`, `check_replayed_sim`, `partial_recheck_sim`, `replay_rollback` → `RefsInstalled k M σ ∧ Realized k M σ ν new` (stated for writer-shaped `σ` only).
- **I (`image_round_trip`):** `snapshot_encode_fresh_all` (all 9 tables + `FREE_NAMES` + `HINTS`), `snapshot_encode_extending_all` (`shared_base_image` prefix-copy + suffix-merge), `encode_bootstrap_registry_spec`, `decode_bootstrap_registry_spec`, `ownerMap_mapped_spec`, `mappedArtifactRows_spec`, `check_quotient_members_spec`, `staged_write_spec` → `Rep s' k'`.
- **F (`thaw_of_freeze`):** `freeze_sim` (`ensure_quiescent`, `native::record` `HolderOK` + `native_authorized_phys_frame`, sealing + `renew_pages`) and `thaw_sim` → `Rep s' k'`.
- **V (views & naming):** `new_root_sim`, `name_native_module_sim`, `enter_root_view_sim`, `begin_module_artifact_sim`, `rollback_module_artifact_sim`, and the six naming/view queries (`visible_constant`, `declaration_name`, `declared`, `display_name`, `repeated`, `view_generation`), plus lifting existing M3–M4 calls from `ViewsIdle`/`InputUnpacked` to `RepViews`/`RepPacked`.

---

## 6. Resolution of W2's findings A–C

All three findings from [stateful-layer-plan.md](stateful-layer-plan.md) §1.4 (audit of batch-2b `84f9fc8adc`) dissolve cleanly:

| Finding | Old batch-2b failure | Resolution in Milestone 6 |
|---|---|---|
| **A:** Imported `.name`/`.level`/`.term` wire refs (`slot ≠ SELF_SLOT`) unconstrained | Arbitrary external section could swap imported name/level/term slots. | Closed by writer theorem `writer_tables_self_only`: `Encoder::{name,level,term}` (`arena.rs:136-257`) emit only `SELF_SLOT`. R is stated only for writer-shaped sections. *(Optional cleanup: refuse `slot ≠ SELF_SLOT` on non-decl tables in `arena::resolve`.)* |
| **B:** External leaf premises omitted intermediate-prefix `Inv`, `CutWF`, `qualifiedReplay`, `RecursorCtorInj`, `OrgInj` | Hand-written leaf premises missed invariants of `ModuleTheory.Inv`. | Dissolved by zero-external-root DAG induction: every dependency comes from an earlier run whose full `KM.Inv` holds at every prefix; no physical cuts or virtual epochs exist. |
| **C:** `S.slot` not required injective on used wire addresses | Cell-level `Reloc` failed if two wire refs aliased one source slot. | Closed by `Encodes` + `OwnersBijective` + R's duplicate check (`decls.rs:350`): local tables decode directly to trees (`SELF_SLOT`), and Lemma D builds one injective `φ : Renaming` from the writer's and receiver's distinct row namings. |

---

## 7. Measured reuse inventory (`origin/kernel-module-theorem`, `b886f5659c`, 0 `sorry`)

| Component on `b886f5659c` | Measured size | Disposition in Milestone 6 |
|---|---|---|
| `EndStatement/ModuleWire.lean` | 1 file, 384 lines | **Direct reuse** (move out of retired `EndStatement/`): defines `Encodes`. |
| `Layered/Check/Module*` + `M4Views.lean` + `WriterDecodes.lean` | 68 files, 44,961 lines | **Heavy quarry (~30k lines reusable codec & view-ops lemmas; ~15k lines retired):** reuse low-level Aeneas simulation of `encode`, `manifest`, `arena`, `decls`, `M4Views.lean` (2,481 lines); retire physical-cut/world-family glue (`ModuleImportChain`, `ModuleReplayEngine`, `ModuleTranslationBridge`). |
| `src/LeapRefinement/Image/*` + `KernelModel/FlatCast.lean` | 39 files, 13,183 lines | **Direct reuse + extend:** reuse `FlatCast.lean` (106), `LoaderAgrees.lean` (2,406+), `FreshProof.lean` (415, `DECLS` fresh only), `FreezeThaw.lean` (595, `decls` only), `Bootstrap.lean` (360), `PageCache.lean`. Extend to remaining 8 tables, `shared_base_image` extending branch, full `bootstrap.rs`, `Staged`, and extracted `page_cache.rs`. |
| `theory/ModuleTheory/` (all 53 files, incl. `HeadTransport`/`QuotTransport`/`ReadingTransport`) | 53 files, 15,475 lines | **Retired** under Route (a) (host-parametric `Checks` replaces `EnvMap` transport and cut/origin machinery). |
| `theory/ImageTheory/` | 23 files, 3,898 lines | **Retired** (`writeBootstrap`/`loadBootstrap`/`freeze`/`thaw` preserve `KM` identically). |
| `EndStatement/Module*` (other 13 files) | 13 files, 3,391 lines | **Retired** with `EndStatement/` (superseded by §1.6 `kernel_sound_dag`). |

---

## 8. Sub-milestones and grounded size estimate

Counts **new or re-cut Lean lines** on top of the direct reuse and quarried codec lemmas in §7:

| Sub-milestone | Scope | New / re-cut Lean lines | Basis |
|---|---|---|---|
| **M6a. Model `KM` & tree-level module theory** | `KM`, `MaskedDef`, steps, `KM.Inv`, `effectiveRows_safe_eq`, M1 (`cone_in_closure`), M2 (`checks_rename`), M3 (`rowsOf_rename`), `ASection`/`Encodes`/`SectionOf`/`Realized`, Lemma D (`deps_correspond`) | **1,700–2,900** | §§2–3; no `EnvMap`/`HeadTransport`/`entry_setSupported_mapHead` needed under Route (a); M3 is per declaration kind including `BlockLayout` |
| **M6b. Artifact & snapshot codecs + `Pages` boundary closure** | Artifact W & R (3,000–5,500 over quarried `Module*`); flat-image fresh 9-table (2,500–4,500) + `shared_base_image` extending (2,000–3,500) + full `bootstrap.rs`/`OwnerMap`/`MappedArtifactRows` (1,500–2,500) + `Staged` (300–500); extracted `page_cache.rs` (`Cache<T, D: Decoder<T>>`) + `flat::Image`/`HashSlots` boundary proofs (1,500–2,500) | **10,800–19,000** | §3, §5.2; grounded in `Image/*` (13,183 lines for `DECLS` fresh only) and ~2,200 lines of `artifact/*` Rust |
| **M6c. Simulation of active views, module calls, snapshots, `freeze`/`thaw`** | `RepViews` (incl. `Eq`-route immutability), `RepPacked`, `RepFrozen`; lifting M3–M4 calls from `ViewsIdle`/`InputUnpacked` (2,500–4,500); naming & root calls (1,200–2,000 over `M4Views.lean`); artifact calls (1,500–2,500); snapshot & `freeze`/`thaw` calls (1,500–2,500) | **6,700–11,500** | §5; `views.rs` is 1,047 lines with 23 fields; `thaw.rs` 216 lines |
| **M6d. Multi-process DAG assembly (`kernel_sound_dag`)** | `Site`, `DagWiring`, `HasBlake3Collision`, `ReadableDag`, `acceptedDag`, `DepClosedM6`, `InventoryModeledM6`, `CertReg`, `dag_readable`, `dag_trace_sim`, `kernel_sound_dag` | **1,000–1,800** | §4; on top of Milestone 5's `trace_sim` and projections ([stateful-layer-end.md](stateful-layer-end.md)) |
| **Total M6** | Full Milestone 6 (zero external-root premises, zero opaque in-house code) | **20,200–35,200** | *(Route (a)'s host-parametric store invariant in M3–M4 is already part of M3–M4 for clause 4)* |

*Parallelism:* **M6a** depends only on M1a–M1c and can run in parallel with M0 and M2–M4. The tiny `Cache<T, D: Decoder<T>>` refactor in `storage/page_cache.rs` can land during M0 (with an A/B); **M6b–M6d** run after the kernel rework settles and re-pins.
