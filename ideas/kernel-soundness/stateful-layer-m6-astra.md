# Milestone 6: Modules, Artifacts, Snapshots, Freeze/Thaw, and the Multi-Process DAG Theorem

*Independent derivation by Astra. Rust references are to `origin/main` at `a80e85b8a3` (all files under `kernel/src/artifact/*`, `kernel/src/snapshot.rs`, `kernel/src/snapshot/*`, `kernel/src/parse/views.rs`, `kernel/src/parse/views/bootstrap.rs`, `kernel/src/flat.rs`, `kernel/src/flat/writer.rs`, `kernel/src/storage/{packed,page_cache}.rs`, `kernel/src/quotient.rs`, `kernel/src/synthetic.rs`, `elab/src/kernel.rs`, `elab/src/kernel/worker.rs` — **read**). Existing Lean reuse counts are **measured** on `origin/kernel-module-theorem` (`b886f5659c`). All definitions and proof architectures in §§1–6 are **derived line-by-line** from the Rust and Metalean; the Lean signatures in §§2, 4, 7 are **uncompiled specification text**.*

This plan covers Milestone 6 of [stateful-layer-plan.md](stateful-layer-plan.md) §4: extending the tree-level model `Model.K`, simulation relations `Rep`/`RepFailed`, and single-process theorem `kernel_sound` ([kernel-end-statement-leap.md](kernel-end-statement-leap.md) §1.4) to module views, copy relocation, partial-axiom masks, committed module artifacts (`begin_module_artifact`/`commit_module_artifact`/`rollback_module_artifact`/`import_module_artifact`), import roots (`new_root`/`enter_root_view`), bootstrap flat images (`write_bootstrap`/`load_bootstrap_mapped`/`load_bootstrap_mapped_root`), and in-process `freeze`/`thaw`, culminating in the zero-external-root multi-process DAG companion theorem `kernel_sound_dag` ([kernel-end-statement-leap.md](kernel-end-statement-leap.md) §1.6).

---

## 0. Open Mathematics, Statement Refinements, and Boundary Items

Listed first so nothing is hidden inside the plan.

1. **§1.6 requires `HashInjectiveOn (EmittedSections F)` — concrete counterexample without it.**
   The current prose of [kernel-end-statement-leap.md](kernel-end-statement-leap.md) §1.6 requires only that each imported section's bytes equal exact bytes emitted by an earlier `commit_module_artifact` in some `tr_j` (`j < k`). That alone is **insufficient** when a section has transitive/direct imports: `import_module_artifact` verifies a section's dependencies by their 32-byte BLAKE3 digest (`artifact/manifest.rs:84, 116`), not by their full bytes.
   - *Counterexample:* Suppose two distinct sections emitted in the DAG collide under BLAKE3: `tr₁` commits module `A` declaring `axiom x : Nat` (`bytes₁`, digest `H`), `tr₂` commits `A` declaring `axiom x : Bool` (`bytes₂ ≠ bytes₁`, same digest `H`), `tr₃` imports `bytes₁` and commits `B` declaring `def y : Nat := x` (`bytes_B`, manifest referencing `(A, H)` slot 0 row 0), and `tr₄` imports `bytes₂` then `bytes_B`. Every imported byte vector equals an earlier emitted section, every reader hash check passes, and `tr₄` accepts ill-typed `def y : Nat := x` with `x : Bool`.
   - *Fix:* Add the explicit finite-set hypothesis `HashInjectiveOn (EmittedSections F)` (`∀ b₁ b₂ ∈ EmittedSections F, blake3 b₁ = blake3 b₂ → b₁ = b₂`) to §1.6, together with determinism of `blake3::hash` as a §0 library external (`artifact/io.rs:17-19`). This is a decidable property of the finite build's emitted bytes (not an unproved premise about kernel behavior) and holds with standard cryptographic probability `1 - n²/2²⁵⁶`.

2. **Erased theorem proof terms and per-part clause 4 (`DepClosed`).**
   `artifact/decls.rs:211-214` erases `Declaration::Theorem`'s proof term to a 128-bit `Identity::Theorem { fingerprint }` on the wire.
   - *Counterexample if `accepted` drops proof terms on import:* Writer `tr₁` accepts `axiom bad : False` and `theorem F : False := bad`, and emits `bytes`. Receiver `tr₂` imports `bytes`. In `tr₂`, `F`'s type `False` does not mention `bad`. If `DepClosed` in `tr₂` inspected only `bytes` (without `F`'s proof term), `{F}` would look `DepClosed` and `StandardAxioms`, making clause 4 falsely claim `Consistent {F}`! Moreover, Metalean's `EntryWF.opaque` requires an inhabiting term `E[.nil] ⊢ w : A` to add `Entry.opaque A` to `E_R`.
   - *Fix:* In `kernel_sound_dag`, each import event has a causal DAG edge to the earlier `commit_module_artifact` event that emitted `bytes` (deterministic even under a hypothetical 128-bit fingerprint collision!), and `acceptedDag` inserts the producer's full `Decl` list renamed by the receiver's structural renaming `σ` — retaining theorem proof terms `renameTerm σ v_W`. Thus `DepClosed` sees `bad`, `Realizes` holds verbatim with the §1.8 definition, and transporting `w_W` along `EnvMap` supplies `EntryWF.opaque` in `E_R`.

3. **Import-root copied `Quot` (`type`) and `DepClosed`.**
   In non-root native modules, `Eq` is in `fixed_artifact_name` (`builtins.rs:55-60`, `synthetic.rs:150-165`), so `Eq` can never be relocated and is always forced into any `DepClosed` sublist by `spelledNames` (`kernel-end-statement-leap.md:830-845`). In an **import root** (`enter_root_view`, `root = true`), however, `root_declaration` forces protected names onto copies (`Eq._leap_copy.1`, `Quot._leap_copy.1`). If a root declares `Eq._leap_copy.1` and `Quot._leap_copy.1` (without `Quot.lift`), `Quot._leap_copy.1`'s type `∀ α r, Sort u` does not syntactically mention `Eq._leap_copy.1`, and `Eq._leap_copy.1 ∉ spelledNames`.
   - *Fix:* Extend `DepClosed` in M6 with one conjunct: for every `.quotient s .type` in `ds'`, the unique `Eq` declaration that `quotient::declare` resolved in `s`'s view is also in `ds'` (trivial for non-root modules where it is `` `Eq `` ∈ `spelledNames`; exact for import roots without dragging in unrelated root axioms).

4. **Opaque in-house boundary for `storage::page_cache::Pages`, `flat::Image`, `storage::packed::HashSlots` ([stateful-layer-premises.md](stateful-layer-premises.md) row F2).**
   At `4a07cef17c`/`b886f5659c`, `ReleaseAudit/Boundary.lean:46-47, 74-80` leaves `flat.Image`, `flat.Image.u32s`, `storage.packed.HashSlots{,.as_slice}`, and `storage.packed.Pages{,.bytes,.get,.is_shared,.trim}` opaque. Under Gregor's zero-unproved-premises rule, no in-house kernel code may stay opaque:
   - `flat.rs` (`Image`, `read_directory`, `from_mapped`, `u32s`, `u64s`) and `storage/packed.rs` (`HashSlots`, `DenseIndex`, `OwnerMap`, `MappedArtifactRows`) are already pure Rust over `bytemuck::cast_slice` (`KernelModel/FlatCast.lean`, 106 lines) and `Arc<dyn AsRef<[u8]> + Send + Sync>`; `Image/LoaderAgrees.lean` (2,406+ lines) already proves `load_spec`/`u32s_spec`/`denseIndex_spec` once extracted.
   - `storage/page_cache.rs` (`Pages`, 200 lines non-test) was opaque because `Cache<T>` stores function pointers `decode: fn(&Image, usize) -> T` and `decoded_bytes: fn(&[T]) -> usize` alongside `Mutex`/`OnceLock`. **Required tiny speed-neutral/faster Rust refactor:** replace the two `fn` pointer fields in `Cache<T>` with a generic type parameter `D: Decoder<T>` (or a 9-variant decoder enum), eliminating indirect calls and allowing Charon/Aeneas to extract `page_cache.rs` cleanly over §0 library laws for `OnceLock`, `Mutex`, `Arc::get_mut`, and `Arc::strong_count`. Then `PagesFamilyReturn`, `PagesFamilyHostReads`, and `PagesTrimLaw` are **proved theorems**, not axioms.

5. **`shared_base_image` extending branch of `snapshot/encode.rs` (missing from `Image/FreshProof.lean`).**
   `LeapRefinement/Image/FreshProof.lean` (415 lines on `b886f5659c`) proves only the fresh branch (`base_img = None`) and only for `DECLS`. Production `elab/src/kernel/worker.rs:2402-2445` checkpoints bootstrap image replay every 224 MiB (`BOOTSTRAP_REPLAY_BYTES`) by writing a prefix image, remapping it, and extending it via `shared_base_image` (`snapshot/encode.rs:40-64`, `246-268`, `468-493`, `506-625`). Milestone 6b must cover **both** the fresh branch (all 9 tables) and the `shared_base_image` extending branch.

6. **OS file I/O boundary (`Staged`) for `write_bootstrap` and `load_bootstrap_mapped`.**
   Since `f7b82d7bdb`, `origin/main` (`a80e85b8a3`) refactored `snapshot.rs` (+94 lines) to replace the `write_image` closure with `struct Staged` (`create`/`rename`/`rename_unchanged`/`Drop`, `snapshot.rs:109-160`). `snapshot::encode` (`snapshot/encode.rs:231`) is pure over `W: Write + Seek`; only `Staged` touches `std::fs::{File, OpenOptions, rename, remove_file}` and `BufWriter`. The host external for `Staged` (re-targeted from `Image/WriterHost.lean`) relates the bytes written to `BufWriter<File>` to the file published at `destination` on `Ok ()`.

7. **Model-support transport along `EnvMap` (`entry_setSupported_mapHead`).**
   `ModuleTheory/HeadTransport.lean` and `Layered/Check/FootprintRestrict.lean` already transport `Defeq`, `Typing`, `EntryWF`, and all reading/projection/recursor/quotient judgments along arbitrary non-contiguous signature embeddings `EnvMap E₁ E₂ r`. Milestone 6a adds the ~150–250 line lemma `entry_setSupported_mapHead` transporting `Entry.SetSupported` (`Inductive.SetSmall` and `Inductive.NestedSupported₀`) along `EnvMap` (contingent only on M1c's finalized level-zero nested definition, which is pure typing/level/rank data over `Head ζ` and transports identically).

8. **Changes from trusted-reader deletion and kernel speed rework (S1–S5).**
   Detailed in §1.3 below: deleting `parse/trusted.rs` deletes the export-base snapshot path (`snapshot::{create,write,load_mapped}`, `from_export_image`, `prune_bases`, `Staged::rename_unchanged`, `flat::identity`) and renders `Group::BootstrapInductive` and `Provenance::StockBootstrap` dead outside unit tests; S1–S5 simplify `RepViews`, `ensure_quiescent`, `clear_checking_stores_for_mask`, and `freeze`/`thaw`.

---

## 1. Call Alphabet at `origin/main` (`a80e85b8a3`) and Impact of Rework

### 1.1 Exact Milestone 6 `Call` Alphabet

Audited against every `pub fn` in `kernel/src/` and every call site in `elab/src/kernel.rs` and `elab/src/kernel/worker.rs` at `origin/main` (`a80e85b8a3`, *read*):

| Category | Rust entry point (`origin/main` `a80e85b8a3`) | Signature / Return | Caller (`elab/`) |
|---|---|---|---|
| **M1–M5 Session (17 calls)** | `Input::new`, `str_name`, `num_name`, `level`, `node`, `declare`, `flush`, `checkpoint`, `commit_checkpoint`, `rollback`, `whnf_under`, `infer_under`, `is_def_eq_under`, `get_decl`, `name_key`, `name_text`, `name_count`, `get_level`, `get_node`, `term_counts`, `count`, `release_checking_memory`, `take_large_checking_release` | Unchanged from `EndStatement/Calls.lean:100-118` | `elab/src/kernel.rs`, `worker.rs` |
| **Root creation** | `Input::new_root(threads)` (`parse.rs:334`) | `InputId` (`root = true`) | `worker.rs:177` (`Request::NewRoot`) |
| **Module identity & root view** | `Input::name_native_module(&mut self, index, name)` (`views.rs:531`) | `Result<()>` | `worker.rs:731, 2415` |
| | `Input::enter_root_view(&mut self, index, name, imports, partial_axioms)` (`views.rs:627`) | `Result<()>` | `worker.rs:180` (`Request::EnterRoot`) |
| **View naming & inspection** *(active in M6; previously `ViewsIdle`)* | `Input::visible_constant(&self, n)` (`views.rs:684`) | `Name` (pure) | `elab/src/kernel.rs:177` |
| | `Input::declaration_name(&mut self, n)` (`views.rs:698`) | `Name` (may mint copy, bumps `generation`) | `elab/src/kernel.rs:265` |
| | `Input::declared(&self, n)` (`views.rs:822`) | `bool` (pure) | `worker.rs:198` (`Request::Declared`) |
| | `Input::display_name(&mut self, n)` (`views.rs:827`) | `Name` (may intern display name) | `elab/src/kernel.rs:516` |
| | `Input::repeated(&self, n)` (`views.rs:850`) | `bool` (pure) | `elab/src/kernel.rs:177` |
| | `Input::view_generation(&self)` (`views.rs:862`) | `u64` (pure) | `elab/src/kernel.rs:182` |
| **Module artifacts** | `Input::begin_module_artifact(&mut self, module: &Module)` (`artifact/mod.rs:192`) | `Result<ModuleCheckpoint>` | `worker.rs:182` (`Request::BeginModule`) |
| | `Input::commit_module_artifact(&mut self, cp, module, prov)` (`artifact/io.rs:23`) | `Result<Section>` (`bytes`, `hash`) | `worker.rs:184` (`Request::CommitModule`) |
| | `Input::rollback_module_artifact(&mut self, cp)` (`artifact/mod.rs:234`) | `Result<()>` | `worker.rs:185, 2371` (`Request::RollbackModule`) |
| | `Input::import_module_artifact(&mut self, module, bytes, expected_hash)` (`artifact/io.rs:34`) | `Result<Provenance>` | `worker.rs:746, 2452` (`Request::ImportSection`) |
| **Bootstrap snapshots** | `snapshot::write_bootstrap(input, path, sections, toolchain)` (`snapshot.rs:194`) | `io::Result<()>` (writes `ImageBytes` to `path`) | `worker.rs:2078, 2406` |
| | `snapshot::load_bootstrap_mapped(backing, sections, toolchain, threads)` (`snapshot.rs:208`) | `io::Result<InputId>` (`root = false`) | `worker.rs:2509` |
| | `snapshot::load_bootstrap_mapped_root(backing, sections, toolchain, threads)` (`snapshot.rs:225`) | `io::Result<InputId>` (`root = true`) | `worker.rs:2517` |
| **In-process freeze/thaw** | `snapshot::freeze(input)` (`snapshot/thaw.rs:43`) | `Result<Arc<Frozen>, (io::Error, Input)>` | `worker.rs:1772` (`open_session`) |
| | `snapshot::thaw(base, threads)` (`snapshot/thaw.rs:140`) | `InputId` (`root = false`) | `worker.rs:1774, 1857` |

**Note on `enter_module` / `base_modules` / `base_owner`:** At `origin/main` (`a80e85b8a3`), `Input::base_modules` (`views.rs:570`), `Input::base_owner` (`views.rs:594`), `Input::enter_module` (`views.rs:616`), and `Input::plan_bootstrap_recursor` (`views/bootstrap.rs:11`) are all `#[cfg(test)] pub(crate)` — **not** public API. Every production module entry goes through `begin_module_artifact`, `import_module_artifact`, or `enter_root_view`.

### 1.2 Explicitly Outside `Call`

- **Benchmark/CLI trusted export base:** `snapshot::create` (`snapshot.rs:84`, calls `read_trusted`), `snapshot::load_mapped` (`snapshot.rs:176`), `snapshot::path` (`snapshot.rs:44`). Called only by `Kernel::load` (`elab/src/kernel.rs:893-920`, used by the benchmark gate) and `kernel/src/main.rs:12` (`leap-kernel snapshot`). (`elab/src/build/driver.rs:1414` calls `snapshot::path(Path::new(""))` solely to extract `env!("KERNEL_BASE_ABI")`.) Explicitly outside `kernel_sound_dag` per [kernel-end-statement-leap.md](kernel-end-statement-leap.md) §1.6.

### 1.3 What Trusted-Reader Deletion and Kernel Speed Rework Change

1. **Changes already landed between `f7b82d7bdb` and `origin/main` (`a80e85b8a3`):**
   - `snapshot.rs` (+94 lines): replaced closure-based `write_image` with `struct Staged` (`create`/`rename`/`rename_unchanged`/`Drop`) — `Image/WriterHost.lean` must re-target `Staged`.
   - `parse/query.rs` (+35 lines): landed E2′ (`free != 0` and duplicate `params` refusals in `Input::query`).
   - `env.rs`, `parse/views.rs`: checked overflow on `synthetic_installs` and `views.generation`.
   - Zero changes to `kernel/src/artifact/*`, `kernel/src/snapshot/{encode,decode,pages,thaw}.rs`, `kernel/src/storage/*`.
2. **Trusted-reader deletion (`parse/trusted.rs`):**
   - Deletes `parse/trusted.rs`, `parse/trusted/plan.rs`, `snapshot::{create,write,load_mapped}`, `from_export_image`, `prune_bases`, `Staged::rename_unchanged`, `flat::identity` (leaving a small `abi()` accessor if `driver.rs:1414` still reads `KERNEL_BASE_ABI`).
   - Renders `Group::BootstrapInductive` (`artifact/decls.rs:18, 37, 52-55, 561-564, 724-728` — ONLY ever produced by `parse/trusted.rs:253`) and `Provenance::StockBootstrap` (`manifest.rs:22`, `bootstrap.rs:38, 158`) unreachable outside unit tests! Even before deletion, no run in `kernel_sound_dag` calls `read_trusted`, so no emitted section ever contains `Group::BootstrapInductive`.
   - If the NDJSON reader (`parse/ingest`) is also removed or moved behind a feature, the three `IndexMap` fields (`names`, `levels`, `exprs`) leave `Input`, eliminating `IndexIdle` from `Rep`/`RepFailed`.
3. **Kernel speed rework & S1–S5:**
   - **S1** (no cross-call `pending_batch`): `ensure_quiescent` (`parse.rs:377-386`) and `rollback` no longer deal with cross-call in-flight batches when entering `freeze`/`write_bootstrap`/`begin_module_artifact`.
   - **S2** (eager `Input::context`, accepted at `dc7abcc1f5`): `views.rs` updates `self.context` eagerly at `clear_view`, `select_all`, `register`, `declaration_name`, `clear_checking_stores{,_for_mask}`, and `thaw_views` — eliminating conditional `CachedContextOK` across every view transition, mask swap, and thaw.
   - **S3** (`package_verdicts`, accepted at `a92dfab9fd`): `clear_checking_stores_for_mask` becomes a no-op on verdicts (no `checks: Store` to reset on mask entry/exit).
   - **S4** (single-branch `Store::for_context`): simplifies `StorePoolEntryOK` when restoring partial-axiom masks.
   - **S5** (synchronous `builtins::validate`, accepted at `6cf6e53eb0`): simplifies deferred-job invariants inside an open module.
   - **Speed-rework watch list for M6:** any change to `storage::Map`, `OwnerMap`, `MappedArtifactRows`, `flat::Image`, `snapshot/encode.rs`, or `page_cache.rs` directly hits M6b/M6c and should be tracked when re-pinning.

---

## 2. Extending `Model.K` for Modules, Views, Copies, Masks, Imports, Snapshots, and `freeze`/`thaw`

### 2.1 Abstract State

`Model.K` keeps its tree-level design (`Name`, `ULevel`, `Term`, `Decl`, `Row` — no handles, arenas, caches, journals, or workers) and adds the minimal abstract module/view state `ViewsK` determined purely by the calls and their outcomes:

```lean
namespace Model

/-- One entered module in ordinal order (`0, 1, …`). -/
structure ModuleRec where
  index      : UInt32
  name       : String
  ordinal    : Nat
  direct     : List Nat          -- direct import ordinals
  closure    : List Nat          -- transitive import closure (ordinals, incl. self)
  nativeName : Option String     -- `some name` for native modules, `none` for root view

/-- One committed/imported native module artifact recorded in `K`. -/
structure ArtifactRec where
  index      : UInt32
  name       : String
  hash       : Digest
  toolchain  : Digest
  provenance : Provenance
  direct     : List UInt32
  /-- The module's declarations (full `Decl`, including theorem proof terms) and installed rows
      in block order, using this input's actual internal `Name`s. -/
  blocks     : List (Decl × List Row)
  displayOf  : Name → Name       -- display name of every row in `blocks`

/-- One partial definition temporarily masked to an unsafe axiom while a module view is open. -/
structure MaskedDef where
  actualName : Name
  original   : Row               -- `original.partialFlag = true`, `original.unsafeFlag = false`

/-- Abstract module-view state on `K` (replaces `ViewsIdle`). -/
structure ViewsK where
  root          : Bool                              -- `Input.root` (`newRoot` / `loadBootstrapMappedRoot`)
  rootView      : Option UInt32                     -- `Input.root_view`
  nativeModules : List (UInt32 × String)            -- registered `(index, name)` pairs
  modules       : List ModuleRec                    -- entered modules in ordinal order
  owners        : Name → Option (Nat × Option Nat)  -- `name ↦ (ordinal, sectionRow?)`
  artifacts     : List (UInt32 × ArtifactRec)       -- committed/imported artifacts by caller index
  copies        : List (Name × List Name)           -- display name ↦ installed actual names in install order
  copyOf        : Name → Option Name                -- actual copy name ↦ display name
  current       : Option Nat                        -- open module's ordinal (`none` outside module)
  directImports : List UInt32                       -- open native module's direct import indices
  openBlocks    : List (Decl × List Row)            -- fresh blocks installed in open native module
  localRoute    : Name → Option Name                -- `views.local` (display ↦ chosen/minted actual)
  minted        : List (Name × Name)                -- `views.minted` (minted copy ↦ display)
  masked        : List MaskedDef                    -- active partial-axiom masks

/-- Saved state at an open checkpoint (ordinary or module). -/
structure MarkK where
  entriesLen    : Nat
  modulesLen    : Nat
  current       : Option Nat
  openBlocksLen : Nat
  ownersSnap    : Name → Option (Nat × Option Nat)
  artifactsLen  : Nat
  copiesSnap    : List (Name × List Name)
  copyOfSnap    : Name → Option Name
  isModule      : Bool                              -- distinguishes `ModuleCheckpoint` pair

structure K where
  entries : List (Decl × List Row × Bool)
  marks   : List MarkK
  failed  : Bool
  views   : ViewsK

/-- Frozen snapshot in the model: a quiescent, module-closed, non-root `K`. -/
abbrev FrozenK := K
```

Key derived views of `k : K`:

1. **Visibility (`ViewsK.visible`):** `none` (no open module) sees everything; `some cur` sees `n` iff `owners n = none` or `owners n = some (o, _)` with `o ∈ modules[cur].closure`.
2. **Effective rows (`k.effectiveRows`):** replaces each row `r` with `r.name ∈ k.views.masked` by `{ r with kind := .axiom, unsafeFlag := true, partialFlag := false }`.
3. **Spelling resolution (`k.spelling s`):** returns `some n` iff `n` is the unique structural name with display string `s`, `visibleConstant k.views n = n` (not routed to a copy!), `n` is declared in `k`, and `k.views.visible n = true`.
4. **Quotient family (`Row.quotFamily`):** for a row `r` with `r.kind = .quotient .type`, its family is `r.name`; for `.ctor`/`.lift`/`.ind`, the unique `q` with `Kind.quotient .type` mentioned in `r.type`.

### 2.2 Why Copies, Diamond `subsumes`, Partial-Axiom Masks, and Multi-`Quot` Do Not Complicate `Sound`

Four structural simplifications make `Model.K`'s soundness proof dramatically simpler than W2's cell-level `ModuleTheory`:

1. **Copies and diamond `subsumes`/`canonical_ranks` (`views.rs:288-418, 476-511`) never alter `E`.**
   Every copy `c` is installed at its own distinct structural `Name` (e.g. `Foo._leap_copy.1` or relocated under a copied inductive prefix), so `k.entries` and `E` hold **all** copies under distinct names. `select`/`subsumes`/`canonical_ranks` ONLY populate `views.local` (affecting `visibleConstant`, `declarationName`, `declared`, and `spelling`). A future declaration that calls `visibleConstant d` simply submits a `Term` containing the already-declared name `chosen`, whose role already lives in `E`. No calculus equivalence between subsuming copies is needed for soundness!
2. **Partial-axiom masking leaves safe rows and `E` invariant (`effectiveRows_safe_eq`).**
   `select_partial_axioms` (`views.rs:222-257`) only accepts `d.partial = true` (`safe = false`) and temporarily replaces it with `unsafe_ = true, Kind::Axiom` (`safe = false`). On commit or rollback, `restore_partial_definitions` restores the original `partial = true` row. Therefore:
   ```lean
   theorem effectiveRows_safe_eq (k : K) :
       k.effectiveRows.filter Row.safe = k.allRows.filter Row.safe
   ```
   Neither `E`, `Roles E`, `RowsDenote`, `Pred`, nor any safe judgment changes across mask entry or exit! (And `builtins::validate`, `native::verify`, `quotient::check_primitive`, and safe dependency checking all refuse `unsafe_ || partial`.)
3. **Multiple `Quot` families are already native to Metalean.**
   Metalean's `Entry.quot (η_eq : Head ζ (.inductive Eq.sig)) : Entry ζ .quot` (`Metalean/Syntax/Env.lean:24`) allows arbitrarily many independent `Quot` entries in one environment `E`, each with its own `Head ζ .quot` and `eqHead`. In non-root modules, `fixed_artifact_name` (`builtins.rs:55-60`) forbids relocating `Quot*` and `Eq`, so there is at most one native `Quot` family at exact names; in an import root, root-copied `Quot` families (`Quot._leap_copy.k`, etc.) each get their own `Entry.quot η_eq` keyed by their actual `Name`. `check_quotient_member` (`views.rs:953-961`) and `check_quotient_members` (`views.rs:964-973`) enforce `QuotUnique` (at most one `ctor`, `lift`, `ind` per `Quot`, all owned by `Quot`'s module), and `nbe.rs:3939-3940` checks `same_package` so distinct families never cross-reduce.
4. **Module visibility is strictly stronger than `k.entries` membership (`ModuleClosureClosed`).**
   When a declaration `d` is checked inside an open module `cur`, `check_dependency_visibility` ensures every constant/projection (and every literal/quotient prerequisite) lies in `cur`'s import closure `closure(cur)`. Because `E` holds all safe rows of `k` and `cur`'s closure is `DepClosed` (`ModuleClosureClosed`), any typing/conversion judgment established by `nbe.rs` holds **both** in `E` and in the restricted sub-environment `E|_{closure(cur)}` (by `rowsOf_restrict` from Milestone 5, [stateful-layer-end.md](stateful-layer-end.md) §2.5!).

### 2.3 Operations (`Step` Extensions)

| Call | Preconditions (`Ok` step) | Effect on `k : K` |
|---|---|---|
| `newRoot` | None | Fresh `K.empty` with `views.root := true`. |
| `nameNativeModule idx name` | `!k.failed`, `k.marks = []`, `name ≠ ""`, `idx` & `name` unregistered | Append `(idx, name)` to `views.nativeModules`. |
| `enterRootView idx name imps mask` | `!k.failed`, `k.views.root = true`, `k.marks ≠ []`, `k.views.current = none`, `idx ∉ nativeModules`, `imps` entered, `mask` valid partial defs in `imps`, no import clash under `select_all` | Push `ModuleRec` (`nativeName := none`), set `current := some ord`, `rootView := some idx`, set `masked` and `localRoute`. |
| `beginModuleArtifact arg` | `!k.failed`, `!k.views.root`, `k.views.current = none`, `(arg.index, arg.name) ∈ nativeModules`, all installed decls owned, all `arg.imports` installed with matching `hash`/`toolchain`, `arg.partialAxioms` valid, no clash | Flush (`checked := true`), push two `MarkK` (`publication`, `module`), push `ModuleRec` (`nativeName := some arg.name`), set `current := some ord`, `directImports`, `masked`, `localRoute`. |
| `commitModuleArtifact cp arg prov` | Top two marks are `cp`, `arg` matches open module & `directImports` & `toolchain` | Flush (`checked := true`), restore `masked`, close module (`current := none`), record `ArtifactRec` with `blocks := openBlocks` & `hash`, pop both marks, emit `Section` bytes. |
| `rollbackModuleArtifact cp` | Top two marks are `cp` (allowed when `k.failed = true`!) | Restore `entries` and `views` to `publication` mark, pop both marks, clear `failed := false`, clear `masked`/`localRoute`/`minted`. |
| `importModuleArtifact arg bytes hash` | `!k.failed`, `k.views.current = none`, `(arg.index, arg.name) ∈ nativeModules`, all installed decls owned, `arg.imports` match installed hashes/toolchain, **plus certified producer `CertSection bytes` with renaming `σ`** | Rename producer's `blocks` by `σ` (`ds_R, rs_R`), append `(d_R, rs_R, true)` to `entries`, push `ModuleRec`, update `owners`/`copies`/`copyOf`, insert `ArtifactRec` with `hash`, leave `current := none`. |
| `writeBootstrap path secs tc` | `!k.failed`, `!k.views.root`, `k.marks = []`, all entries checked, `views.current = none`, `secs` = installed native modules in ordinal order with matching `hash`/`toolchain`, all decls owned | `k` unchanged; records `SnapshotK` for emitted flat-image bytes. |
| `loadBootstrapMapped{,Root} bytes secs tc` | `bytes` = emitted bytes of earlier `writeBootstrap` with matching `secs`/`tc` | New `InputId` initialized to writer's `K` with `nativeModules` narrowed to `secs` and `root := false` (or `true` for `Root`). |
| `freeze iid` | `!k.failed`, `!k.views.root`, `k.marks = []`, all entries checked, `views.current = none` | Consumes `iid`; creates `FrozenId` holding `k` unchanged. (On `Err`: `iid` returned unchanged.) |
| `thaw fid` | Valid `fid` | New `InputId` initialized to `FrozenK` of `fid` (`root := false`). |
| `declarationName n` | Always (even if `failed`, restored by rollback) | Outside module: `n`. Inside module: returns `localRoute n`, or `n` if visible/taken or exact non-protected, else mints fresh copy `c`, updates `minted` and `localRoute`. |
| `visibleConstant`, `declared`, `displayName`, `repeated`, `viewGeneration` | Always | Pure projection of `k.views` (`k` unchanged). |
| `declare d` (in M6) | Same as M1a, plus: if `views.root`, requires `current.isSome` and fresh `d` declares no `is_protected` name; all referenced constants/projections satisfy `views.visible`; `screen_copy_names`; `check_quotient_member` | Same as M1a, plus if fresh and `current = some cur`, registers `owners`, `copies`/`copyOf`, and appends `(d, rs)` to `openBlocks` (when native). |

### 2.4 Model Soundness (`Inv` and `rename_sound_transport`)

`K.Inv k` extends Milestone 1a's `Inv` with five structural view clauses:
1. **`ModuleClosureClosed k`:** Every declaration `(d, rs)` owned by module `o` mentions (in `d`'s types, values — including theorem proofs! — and literal/quotient prerequisites) only declarations owned by modules in `modules[o].closure` (and before it in installation order).
2. **`OwnersBijective k`:** When all declarations are owned (`!has_unowned`), `owners` is a bijection from `k.allRowNames` onto `{(o, r) | o < modules.length, r < totalRows(modules[o])}`, agreeing with `artifacts[idx].blocks` in block order.
3. **`FixedNamesUnrelocated k`:** For every native-module declaration row `r` with display name `d`, if `fixedArtifactName d` then `r.name = d`.
4. **`QuotUnique k`:** Every `Kind.quotient k'` (`k' ≠ .type`) has a unique `Kind.quotient .type` `q` in its type, shares `q`'s module owner, and is the unique member of kind `k'` for `q`; and `q`'s resolved `Eq` precedes `q` in `q`'s module closure.
5. **`EntriesValid k`:** Every checked entry `(d, rs, true)` in `k.entries` satisfies `RowsOf` and `Checks` on the prefix before it (preserving Milestone 5's route (a) for per-part clause 4!).

**Core M6a Theorem — Transport of Certified Sections via Renaming + `EnvMap`:**

```lean
/-- Structural renaming of constant/projection/declaration names (leaving universe parameter names fixed). -/
def renameTerm (σ : Name → Name) : Term → Term
def renameDecl (σ : Name → Name) : Decl → Decl
def renameRow  (σ : Name → Name) : Row → Row

/-- Well-behaved renaming from writer closure `closure(M)` into receiver `k_R`. -/
structure ValidRenaming (k_W k_R : K) (M_ord : Nat) (σ : Name → Name) : Prop where
  injOn    : Set.InjOn σ (closureNames k_W M_ord)
  fixed    : ∀ n, fixedArtifactName n → σ n = n
  recName  : ∀ T, T ∈ closureNames k_W M_ord →
               σ (.str T "rec") = .str (σ T) "rec" ∧
               ∀ k ≥ 1, σ (.str T s!"rec_{k}") = .str (σ T) s!"rec_{k}"
  freshNew : ∀ n ∈ ownNames k_W M_ord, σ n ∉ k_R.allRowNames
  agreesOn : ∀ n ∈ strictClosureNames k_W M_ord,
               ∀ r_W, k_W.rowOf n = some r_W → k_R.rowOf (σ n) = some (renameRow σ r_W)

/-- Model support transports along any non-contiguous `EnvMap`. -/
theorem entry_setSupported_mapHead {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r) {sig : Sig} {e : Entry ζ₁ sig} :
    e.SetSupported E₁ → (entryMapHead r e).SetSupported E₂

/-- Importing a certified writer module's renamed blocks preserves `K.Inv` (including `Sound`,
    `Pred` with model support, and `EntriesValid` for per-part clause 4). -/
theorem rename_sound_transport
    (hW : K.Inv k_W) (hR : K.Inv k_R) (hσ : ValidRenaming k_W k_R M_ord σ)
    (hQuot : QuotUniqueAfterImport k_R (renamedBlocks σ M_blocks)) :
    K.Inv (k_R.appendImportedModule M_R (renamedBlocks σ M_blocks))
```

*Proof sketch (derived):* By `ModuleClosureClosed k_W`, the entries of `closure(M) \ {M}` form a `DepClosed` sublist of `k_W.entries`; by `EntriesValid k_W` + `rowsOf_restrict`, they denote a well-formed Metalean environment `E_{W,pre}` with `Roles` and `Pred`. By induction along `closure(M) \ {M}`, `hσ.agreesOn` builds an injective `HeadRen r : ζ_{W,pre} ⟶ ζ_R` with `EnvMap E_{W,pre} E_R r` matching `σ` on every safe name of `closure(M) \ {M}` (and fixing the `punitEnv` seed head). Now step block-by-block through `M`'s blocks `(d_W, rs_W)`:
- For a flagged block (`unsafe`/`partial`/`mutualDefs`): adds no entry to `E_R`, preserves `Pred_R` trivially;
- For a safe constant (`axiom`/`definition`/`theorem`/`opaque`): `EntryWF` (including the theorem's proof witness `w_W`!) and `RowsOf`/`Checks` transport along `EnvMap` (`defeq_mapHead`, `typing_mapHead`, `entryWF_mapHead`, `reads_mapHead`), extending `E_R` by one `.snoc` and lifting `r` via `r.liftSelf`;
- For a quotient member: `quotHeadSpec_mapHead` transports `Entry.quot η_eq` (with `σ Eq = Eq` so `r.apply η_eq` is `E_R`'s `Eq` head!) and the four primitive typing/reading equations;
- For an inductive block: `BlockLayout` and `BlockEv` transport via `rowsOf_rename` + `HeadTransport.lean` (`ctorHeadSpec_type_mapHead`, `recrHeadSpecWithPerm_type_mapHead`, `canonicalProjTerm_mapHead`), `EntryWF.inductive` transports via `entryWF_mapHead`, and model support transports via `entry_setSupported_mapHead`!
- Finally, `EntriesValid` holds at every imported block `(renameDecl σ d_W, rs_W.map (renameRow σ))` because any `DepClosed` sublist `ds'` of `k_R'` pulls back along `σ` to a `DepClosed` sublist of `k_W` on `closure(M)`, giving an `EnvMap` into `ds'`'s prefix!

---

## 3. Writer and Reader of Artifacts and Snapshots (Zero-Premise Accounting)

Every single fact the importing/loading run relies on about read bytes is closed **either** by a concrete check the reader makes on the bytes **or** by the writer's theorem + exact bytes equality (and `HashInjectiveOn` for transitive manifest digests). Zero unproved premises remain.

### 3.1 Module Artifacts (`kernel/src/artifact/{mod,manifest,wire,arena,decls,io}.rs`)

| Fact needed on `import_module_artifact` | Closed by | Exact Rust site (`a80e85b8a3`) / Lean lemma |
|---|---|---|
| Byte integrity (`blake3(bytes) = expected_hash`) | **Reader check** | `artifact/mod.rs:316` |
| Wire envelope (`MAGIC`, `VERSION = 2`, toolchain, provenance, module name, direct imports names+hashes+order, no trailing bytes) | **Reader check** | `manifest.rs:58-90`, `mod.rs:519`, `wire.rs:91-97` |
| Sparse referenced modules lie in `closure(M) \ {M}`, distinct, with matching name, toolchain, and installed hash | **Reader check** | `manifest.rs:94-123` |
| Transitive import closure's installed sections in receiver came from the **exact same** section bytes as in writer | **Writer theorem (`writer_manifest_exact`) + `HashInjectiveOn (EmittedSections F)`** | `manifest.rs:25-56, 82-88, 103-121` |
| Every `.name`, `.level`, `.term` wire ref has `w.slot = SELF_SLOT` (never indexes imported name/level/term tables) | **Writer theorem (`writer_tables_self_only`)** | `arena.rs:136-257` (`Encoder::{name,level,term}` emit only `local(...)`) |
| Every `.decl` wire ref with `slot ≠ SELF_SLOT` indexes a valid row of `sparse[slot]` matching `k_W`'s declaration | **Writer theorem (`writer_decl_ref_exact`)** | `arena.rs:100-134`, `mod.rs:157-176` |
| Decoded local `names`, `levels`, `terms` match `k_W`'s structural `Name`s, `ULevel`s, and `renameTerm σ` of `k_W`'s `Term`s | **Writer theorem (`writer_table_denotes`) + Reader simulation (`read_tables_sim`, `read_terms_sim`)** | `arena.rs:442-638` |
| Local declaration names are fresh, duplicate-free, non-copy-display, preserve `T.rec`/`T₀.rec_k` parent suffix, and never relocate any `fixed_artifact_name` | **Reader checks (`read_directory`, `check_relocation`) + Writer (`write_block`)** | `decls.rs:68-85, 323-375` |
| Block order, group tags, flags (`!(unsafe && partial)`), universe param `Nodup`/scoping, closedness (`free = 0, loose = 0`), acyclic forward-reference scoping (`need.block ≤ scope`), inductive family links | **Both Writer theorem + Reader checks** | `decls.rs:385-658, 718-882` |
| Every safe declaration's typing judgment, definitional unfolding, erased theorem proof term `v_W`, and inductive `BlockEv`/model support | **Writer theorem (`CertSection`) + `rename_sound_transport`** | `commit_module_artifact` flushes before `encode` (`mod.rs:268-273`) |
| `Quot` primitive family uniqueness and same-module ownership in receiver | **Reader check (`quotient::check_replayed`, `check_quotient_member`)** | `decls.rs:729-731`, `quotient.rs:90-115` |
| Partial block validity under receiver's partial-axiom mask | **Reader check (rechecks via `input.mutual_definitions` when `has_partial_axioms`)** | `decls.rs:702-717` |
| Literal support (`Nat`/`String`) present and visible at exact fixed names | **Reader check (`literal_dependencies`) + Writer `FixedNamesUnrelocated`** | `mod.rs:522-526`, `decls.rs:405-410` |

### 3.2 Bootstrap Flat Images (`kernel/src/flat*`, `snapshot/{encode,decode,pages,thaw}.rs`, `artifact/io/bootstrap.rs`, `storage/{packed,page_cache}.rs`)

| Fact needed on `load_bootstrap_mapped{,_root}` | Closed by | Exact Rust site (`a80e85b8a3`) / Lean lemma |
|---|---|---|
| Little-endian host, 8-byte aligned backing, magic/version/ABI/source `(0,0)`/section directory disjoint & aligned & in-bounds, count invariants, hash table capacities, hint directory bounds | **Reader check (`Image::load` / `read_directory`)** | `flat.rs:174-250, 301-317` (`Image/LoaderAgrees.lean`) |
| Every record `0..len` in all 9 lazy `Pages`-backed tables (`nodes`, `meta`, `levels`, `level_map`, `names`, `name_keys`, `name_map`, `name_intern`, `decls`) + `free_names` + `hints` decodes identically to the writer `Input`'s tables (both fresh AND `shared_base_image` extending paths!) | **Writer theorem (`snapshot_encode_fresh` + `snapshot_encode_extending`) + extracted `Pages` (`PagesFamilyReturn`/`PagesFamilyHostReads`)** | `snapshot/encode.rs:231-675`, `snapshot/decode.rs:51-226`, `snapshot/thaw.rs:166-216`, `storage/page_cache.rs` |
| `BOOTSTRAP` registry magic, toolchain, `sections` exact order/hashes/provenances, `DECLS`/`DECL_INDEX` 1-to-1 name-order match, total duplicate-free `(ordinal, row)` `OwnerMap`, `MappedArtifactRows` bounds & exact bytes, `copies`/`copy_of`/`repeated` restoration, `bootstrap_layout_matches` | **Writer theorem (`encode_bootstrap_registry_spec`) + Reader checks (`decode_bootstrap_registry`)** | `artifact/io/bootstrap.rs:13-260`, `views/bootstrap.rs:37-101`, `storage/packed.rs:46-350` |
| Quotient family uniqueness across loaded image | **Reader check (`check_quotient_members`)** | `snapshot.rs:217`, `views.rs:964-995` |
| Writer was quiescent, module-closed, non-root, and satisfied `K.Inv` + `Rep` | **Writer preflight (`ensure_quiescent`, `bootstrap_layout_writable`) + DAG induction hypothesis** | `snapshot.rs:200-203`, `views/bootstrap.rs:46-59` |
| `hints.packed` hash-cons lookup soundness | **Consumer check (`matches_hint` verifies full node equality on hit)** | `scope_backend.rs:403-408` ([stateful-layer-premises.md](stateful-layer-premises.md) F3) |

### 3.3 In-Process `freeze` / `thaw` (`kernel/src/snapshot/thaw.rs`)

- **Preflight (`freeze_within`, `thaw.rs:48-59`):** `ensure_quiescent` (non-root, no jobs/pending/transaction/clique/poison), `!in_module()`, and no leased arenas/interners or held env (`!leased()`, `!held()`). Refusal returns `input` completely unchanged (before any seal!).
- **Native verdict recording (`thaw.rs:62-66`):** `native::record` runs on `visible_operations()` in `input.context()`, adding only well-formed scratch nodes to `input.t` (`native_authorized_phys_frame`, preserving all pre-freeze handle denotations!) and populating `verdicts` with `HolderOK` (via M1b + M3).
- **Sealing, sharing, and `renew_pages` (`thaw.rs:67-98`):** Seals all 9 tables and `views`, drops `input`, and if `shared_page_bytes() > budget` calls `renew_pages()` (creating fresh empty `PageCache`s over the same immutable `Arc<Image>`, leaving every `Base::get` / `Map::get` value identical by `packed_get_okEq`!).
- **`thaw` (`thaw.rs:140-163`):** Builds an independent `Input` sharing `Frozen`'s sealed bases/views with `root = false`, `base_verdicts = base.verdicts.clone()`, empty `jobs`/`stores`/`transaction`/`package_verdicts`. Every handle and declaration lookup equals `Frozen`'s (`frozen_at_return` + `thaw_at_return` extended to all 9 tables + `views` + `HolderOK`).

---

## 4. Multi-Process DAG Theorem (`kernel_sound_dag`, §1.6)

### 4.1 Statement Definitions (Lean specification text)

```lean
namespace Leap.Statement

/-- A single event location `(runIdx, eventIdx)` inside a family of transcripts. -/
structure Site where
  run : Nat
  ev  : Nat
  deriving DecidableEq

/-- Causal wiring of a finite acyclic family of runs `tr₀, …, tr_{n-1}`:
    - every `Ok` `importModuleArtifact` points to an earlier `Ok` `commitModuleArtifact` emitting the exact same `bytes`;
    - every `Ok` `loadBootstrapMapped{,Root}` points to an earlier `Ok` `writeBootstrap` emitting the exact same image bytes;
    - every `thaw` in run `k` points to an earlier `Ok` `freeze` in the same run `k` returning that `FrozenId`. -/
structure DagWiring (F : List Transcript) where
  importSrc   : Site → Option Site
  snapshotSrc : Site → Option Site
  /-- Acyclicity: every cross-process edge goes strictly backward (`j < k`, or earlier in same run). -/
  acyclic : ∀ s t, (importSrc s = some t ∨ snapshotSrc s = some t) →
    t.run < s.run ∨ (t.run = s.run ∧ t.ev < s.ev)
  /-- Exact-bytes agreement on every `Ok` artifact import. -/
  importMatch : ∀ k i ev arg bytes hash prov,
    F[k]? = some tr_k → tr_k[i]? = some ev →
    ev.call = .importModuleArtifact iid arg bytes hash → ev.ret = .Ok prov →
    ∃ t tr_j ev_j iid_j cp_j arg_j prov_j,
      importSrc ⟨k, i⟩ = some t ∧ F[t.run]? = some tr_j ∧ tr_j[t.ev]? = some ev_j ∧
      ev_j.call = .commitModuleArtifact iid_j cp_j arg_j prov_j ∧
      ev_j.ret = .Ok (bytes, hash)
  /-- Exact-bytes agreement on every `Ok` bootstrap image load. -/
  snapshotMatch : ∀ k i ev bytes secs tc threads iid',
    F[k]? = some tr_k → tr_k[i]? = some ev →
    (ev.call = .loadBootstrapMapped bytes secs tc threads ∨
     ev.call = .loadBootstrapMappedRoot bytes secs tc threads) → ev.ret = .Ok iid' →
    ∃ t tr_j ev_j iid_j path_j,
      snapshotSrc ⟨k, i⟩ = some t ∧ F[t.run]? = some tr_j ∧ tr_j[t.ev]? = some ev_j ∧
      ev_j.call = .writeBootstrap iid_j path_j secs tc ∧ ev_j.ret = .Ok () ∧
      emittedImageBytes tr_j t.ev = some bytes
  /-- Every `thaw` borrows a `FrozenId` returned by an earlier `Ok` `freeze` in the same run. -/
  thawInRun : ∀ k i ev fid threads iid',
    F[k]? = some tr_k → tr_k[i]? = some ev →
    ev.call = .thaw fid threads → ev.ret = .Ok iid' →
    ∃ j < i, ∃ ev_j iid_j, tr_k[j]? = some ev_j ∧
      ev_j.call = .freeze iid_j ∧ ev_j.ret = .Ok fid

/-- No BLAKE3 collision among the finitely many module sections emitted in `F`. -/
def HashInjectiveOn (b : BuildIdentity) (F : List Transcript) : Prop :=
  ∀ s₁ s₂ ∈ emittedSections F, b.blake3 s₁ = b.blake3 s₂ → s₁ = s₂

/-- Handle meanings across a family: `Readable` within each run, plus:
    - `thaw` inherits its `freeze`'s handle meanings;
    - `loadBootstrapMapped{,Root}` inherits its `writeBootstrap`'s handle meanings;
    - `rollbackModuleArtifact` restores handle meanings to its `beginModuleArtifact`. -/
structure ReadableDag (F : List Transcript) (W : DagWiring F)
    (ms : Nat → Nat → InputId → Meaning) : Prop

/-- Settled declarations of `(k, i, iid)` in the DAG family:
    live declarations as in §1.9; `importModuleArtifact` appends the producer's committed `Decl`s
    (including theorem proof terms!) renamed by the receiver's installed names `σ`;
    `loadBootstrapMapped{,Root}` and `thaw` inherit the producer's settled `Decl` list verbatim. -/
def acceptedDag (F : List Transcript) (W : DagWiring F)
    (ms : Nat → Nat → InputId → Meaning) (k i : Nat) (iid : InputId) : List Decl

/-- M6 `DepClosed`: §1.11's `DepClosed` plus closing any `.quotient s .type` over the `Eq`
    declaration resolved in its view (trivial for non-root modules where `Eq ∈ spelledNames`). -/
def DepClosedM6 (ds ds' : List Decl) : Prop

/-- Companion multi-process DAG soundness theorem (§1.6, zero external-root premises). -/
theorem kernel_sound_dag (b : BuildIdentity) :
    NonVacuous b ∧
    InventoryModeledM6 b ∧
    ∀ (F : List Transcript) (W : DagWiring F),
      (∀ k tr, F[k]? = some tr → Runs b tr) →
      HashInjectiveOn b F →
      ∃ ms, ReadableDag F W ms ∧
      ∀ k tr, F[k]? = some tr →
        ∃ (envAt : (i : Nat) → i ≤ tr.length → InputId → Σ ζ : Sigs, Σ E : Env ζ, Roles E),
          (∀ i (hi : i ≤ tr.length) iid,
            EnvWF (E i hi iid) ∧
            Realizes (E i hi iid) (ρ i hi iid) (acceptedDag F W ms k i iid) ∧
            (∀ j ev, j < i → tr[j]? = some ev → ev.input = iid → ev.SinceLastRollback tr j i →
              AnswerHolds (E i hi iid) (ρ i hi iid) (acceptedDag F W ms k i iid) (ms k (j + 1) iid) ev) ∧
            (∀ ds', ds'.Sublist (acceptedDag F W ms k i iid) →
              DepClosedM6 (acceptedDag F W ms k i iid) ds' → StandardAxioms ds' →
              ∃ (ζ' : Sigs) (E' : Env ζ') (ρ' : Roles E'),
                EnvWF E' ∧ Realizes E' ρ' ds' ∧ Consistent E')) ∧
          (∀ i₀ i (hi₀ : i₀ ≤ tr.length) (hi : i ≤ tr.length) iid,
            i₀ ≤ i → NoRollbackBetween tr iid i₀ i →
            EnvExtends (E i₀ hi₀ iid) (ρ i₀ hi₀ iid) (E i hi iid) (ρ i hi iid))
```

### 4.2 Proof Architecture (`dag_trace_sim`)

By strong induction on the lexical order `(k, i)` (guaranteed well-founded by `W.acyclic`):
- Maintain a global certified product registry `CertReg` over all sites `< (k, i)`:
  - For every `Ok` `commitModuleArtifact` at `t < (k, i)` emitting `bytes`: `CertSection t bytes` (the writer's `k_W` with `K.Inv k_W`, `writer_encodes_section` linking `bytes` to `k_W`'s `openBlocks` and `closure(M)`).
  - For every `Ok` `writeBootstrap` at `t < (k, i)` emitting `imgBytes`: `CertSnapshot t imgBytes` (the writer's quiescent `k_W` with `K.Inv k_W`, `Rep s_W k_W`, and `snapshot_encode_spec` linking `imgBytes` to `s_W`'s tables and registry).
  - For every `Ok` `freeze` at `(k, j)` (`j < i`) returning `fid`: `CertFrozen fid` (the frozen `k_F` with `K.Inv k_F` and `RepFrozen fr k_F`).
- At step `(k, i)`:
  - Ordinary session/view calls: M3–M4 + M6c simulation theorems step `Rep`/`RepFailed` and `K.Inv` directly.
  - `commitModuleArtifact`: flushes, runs `writer_encodes_section`, registers `CertSection ⟨k, i⟩ bytes` in `CertReg`, steps `K.Inv`.
  - `importModuleArtifact`: looks up `t = W.importSrc ⟨k, i⟩ < ⟨k, i⟩` in `CertReg` → `CertSection t bytes`; uses `HashInjectiveOn b F` + manifest checks to match every transitive import `D ∈ closure(M) \ {M}` to the same section bytes; runs `reader_decodes_renamed` to produce `ValidRenaming k_W k_R M_ord σ`; applies `rename_sound_transport` to step `K.Inv` and `Rep`!
  - `writeBootstrap`: runs `snapshot_encode_fresh` or `snapshot_encode_extending` + `encode_bootstrap_registry_spec`, registers `CertSnapshot ⟨k, i⟩ imgBytes` in `CertReg`.
  - `loadBootstrapMapped{,Root}`: looks up `t = W.snapshotSrc ⟨k, i⟩ < ⟨k, i⟩` in `CertReg` → `CertSnapshot t imgBytes`; runs `from_image_spec` + `decode_bootstrap_registry_spec` + `check_quotient_members` to establish `Rep s' k_W'` directly from `CertSnapshot` (carrying `K.Inv k_W'` with identity renaming!).
  - `freeze` / `thaw`: `freeze_sim` registers `CertFrozen fid`; `thaw_sim` looks up `CertFrozen fid` and establishes `Rep s' k_F` directly!
- From the completed `dag_trace_sim`, projection to `EnvWF`, `Realizes`, `AnswerHolds`, per-part `Consistent`, and `EnvExtends` is identical to Milestone 5 ([stateful-layer-end.md](stateful-layer-end.md) §§2.2–2.5).

---

## 5. Resolution of W2's Findings A–C in the New Terms

All three findings from [stateful-layer-plan.md](stateful-layer-plan.md) §1.4 (audit of batch-2b `84f9fc8adc`) are completely eliminated or closed by named lemmas:

| Finding | Old batch-2b failure | Exact resolution in Milestone 6 |
|---|---|---|
| **Finding A:** Imported `.name`/`.level`/`.term` wire refs (`w.slot ≠ SELF_SLOT`) unconstrained by `EncodesSection` / `RootPremises` | External untrusted section could put `slot ≠ SELF_SLOT` on name/level/term refs and swap imported rows while satisfying `RootPremises`. | **Closed by writer theorem `writer_tables_self_only`:** `Encoder::{name,level,term}` (`artifact/arena.rs:136-257`) ONLY ever emit `slot = SELF_SLOT`. Because every imported section in `kernel_sound_dag` was emitted by our own writer, the non-`SELF_SLOT` branches of `arena::resolve`/`read_level` for `Table::{Names,Levels,Terms}` are never executed on any run in the DAG. *(Optional kernel cleanup: refuse `slot ≠ SELF_SLOT` on `Names`/`Levels`/`Terms` in `arena::resolve` and drop unused `names`/`levels`/`terms` tables from `MappedArtifactRows` and `BOOTSTRAP`, shrinking bootstrap images.)* |
| **Finding B:** `DependencyRealization` & `LeafPrefixesOK` omitted intermediate-prefix `Inv`, `CutWF`, `qualifiedReplay`, `RecursorCtorInj`, and virtual-epoch disjointness `OrgInj` | Hand-written external-leaf premise forgot half of `ModuleTheory.Inv`. | **Dissolved by zero-external-root DAG induction + tree-level `Model.K`:** there are NO external leaves, NO `LeafPrefixesOK`, NO virtual epochs/`OrgInj`, and NO physical cuts (`CutWF`/`CatOKM`/`qualifiedReplay`). Every dependency module comes from an earlier run `tr_j` (`j < k`) whose full `K.Inv` holds inductively at every prefix. The two real mathematical invariants (`QuotUnique` and `RecursorCtorInj`) are explicit clauses of `K.Inv` / `RowsOf`, preserved by `check_quotient_member` and `rowsOf_rename`. |
| **Finding C:** `S.slot` not required injective on used wire addresses, so `resolveWire` need not factor through one `Reloc` | Cell-level `Reloc` failed if two wire refs aliased one source slot. | **Closed by `writer_table_denotes` + `OwnersBijective` + `ValidRenaming`:** there is no cell-level `Reloc`. Local names/levels/terms decode directly to abstract trees (`w.slot = SELF_SLOT`, indexed 1-to-1 with `Encoder.rows`); declaration refs `(slot, idx)` resolve through the single structural renaming `σ : Name → Name`, whose injectivity follows directly from `OwnersBijective` on `k_W` and `k_R` plus `read_directory`'s duplicate check (`decls.rs:350`). |

---

## 6. Verified Reuse Inventory from W2's `b886f5659c` (`origin/kernel-module-theorem`)

All file counts, line counts, and sorry counts (`0` sorries across all listed directories) are **measured** on `b886f5659c`:

| Component on `b886f5659c` | Measured size | Disposition in Milestone 6 |
|---|---|---|
| `EndStatement/ModuleWire.lean` | 1 file, 384 lines | **Direct reuse** (move out of retired `EndStatement/`): exact pure wire decoder `decodeSection` matching `kernel/src/artifact/*` at `a80e85b8a3` (zero artifact Rust changes since `f7b82d7bdb`). |
| `theory/ModuleTheory/{HeadTransport,QuotTransport,ReadingTransport}.lean` | 3 files, 1,808 lines | **Direct reuse / light re-cut:** `HeadRen`/`EnvMap` transport of `RoleCoord`, `IndBlockDecor`, `LocalTele`, `canonicalProjTerm`, `TelescopeProjOK`, `ctorHeadSpec`, `recrHeadSpecWithPerm`, `quotHeadSpec`, `litN`/`litS`. |
| `Layered/Check/FootprintRestrict.lean` | 1 file, ~2,600 lines | **Direct reuse / quarry:** `EnvMap`, `defeq_mapHead`, `typing_mapHead`, `entryWF_mapHead`, `exprProjTeleOK_mapHead`, `recrHeadSpecWithPerm_term_mapHead`. |
| `Layered/Check/Module*` + `M4Views.lean` + `WriterDecodes.lean` | 68 files, 44,961 lines | **Heavy quarry (~30k lines reusable codec & view-ops lemmas; ~15k lines retired):** reuse low-level Aeneas simulation of `encode`, `block_address`, `manifest::{write,read,read_references}`, `arena::{read_tables,read_terms}`, `decls::{write_block,read_directory,read_blocks,validate_inductive_links}`, `views::{select_partial_axioms,restore_partial_definitions,select,select_all,enter_module_view,enter_root_view}` (`M4Views.lean`, 2,481 lines). **Retire** the physical-cut/world-family glue (`ModuleImportChain`, `ModuleReplayEngine`, `ModuleTranslationBridge`, `ModuleBlockCaptures`). |
| `src/LeapRefinement/Image/*` + `KernelModel/FlatCast.lean` | 39 files, 13,183 lines | **Direct reuse + extend:** reuse `FlatCast.lean` (106 lines), `LoaderAgrees.lean` (2,406+ lines: `read_directory_spec`, `load_spec`, `u32s_spec`, `u64s_spec`, `denseIndex_spec`, `from_image_decls`), `FreshProof.lean` (415 lines: `fresh_writer` for `DECLS`), `FreezeThaw.lean` (595 lines: `frozen_at_return`/`thaw_at_return` for `decls`), `Bootstrap.lean` (360 lines: `RegistryProjection`), `PageCache.lean` (spec defs). **Extend** to remaining 8 tables, `shared_base_image` extending branch, full `bootstrap.rs` + `OwnerMap` + `MappedArtifactRows`, `Staged` in `WriterHost`, and extracted `page_cache.rs`. |
| `theory/ModuleTheory/` (remaining 50 files) | 50 files, 13,667 lines | **Retired:** `Capture`, `Origins`, `TDiagramM`, `PlacedCells`, `CutOKM`, `StagedReading`, `ModuleTheorem` are replaced by ~2,000–3,500 lines of tree-level `Model.K` + `rename_sound_transport`. |
| `theory/ImageTheory/` | 23 files, 3,898 lines | **Retired:** virtual items and `Companion` over `ModuleCut`/`Origins` are unnecessary when `write_bootstrap`/`load_bootstrap_mapped` and `freeze`/`thaw` preserve `Model.K` identically. |
| `EndStatement/Module*` (other 13 files) | 13 files, 3,391 lines | **Retired** with `EndStatement/` (superseded by §1.6 `kernel_sound_dag`; only `ModuleCalls.lean`'s `ModuleArg` / `ArtifactWrapperBinding` pattern carries over). |

---

## 7. Named Lemmas, Sub-Milestones, and Grounded Size Estimate

Broken into four independently reviewable sub-milestones (M6a–M6d). Estimates count **new or re-cut Lean lines** on top of the direct reuse and quarried codec lemmas in §6.

### M6a. Model `K` Extension & Tree-Level Module/View Theory (**2,000–3,500 lines**)
- **Definitions:** `ViewsK`, `ModuleRec`, `ArtifactRec`, `MaskedDef`, `MarkK`, extended `K`, `FrozenK`, `K.effectiveRows`, `K.spelling`, `ViewsK.visible`, `Step` rules for all 13 new calls + active view-naming/declare/commit/rollback, extended `K.Inv` (`ModuleClosureClosed`, `OwnersBijective`, `FixedNamesUnrelocated`, `QuotUnique`, `EntriesValid`), `ValidRenaming`.
- **Named lemmas:**
  - `effectiveRows_safe_eq` (partial-axiom masking invisible to `E`, `Roles`, `Pred`);
  - `entry_setSupported_mapHead` (`SetSmall` and `NestedSupported₀` transport along `EnvMap`);
  - `reads_mapHead`, `rowsOf_rename`, `checks_rename` (reusing `HeadTransport.lean` / `FootprintRestrict.lean`);
  - `rename_sound_transport` (importing a certified section preserves `K.Inv`, `Sound`, `Pred`, and `EntriesValid`);
  - `m6_inv_step` (every M6 `Step` preserves `K.Inv`, including multi-`Quot` in import roots, `freeze`/`thaw`, and `writeBootstrap`/`loadBootstrapMapped{,Root}`).
- **Basis:** Replaces 17,565 lines of `ModuleTheory` + `ImageTheory` by working directly on trees + `EnvMap` (comparable to M1a's 3,500–6,000 lines, smaller because M1a already proves all single-step declaration soundness).

### M6b. Artifact & Snapshot Codecs + `Pages`/`flat::Image` Boundary Closure (**10,800–19,000 lines**)
- **Part 1 — Module artifact codec (3,000–5,500 lines new/re-cut over quarried `Layered/Check/Module*`):**
  - `writer_tables_self_only` (Finding A closure), `writer_decl_ref_exact`, `writer_manifest_exact`, `writer_table_denotes` (Finding C closure), `writer_encodes_section`;
  - `read_tables_sim`, `read_directory_sim`, `read_terms_sim`, `read_blocks_sim`, `check_replayed_sim`, `partial_recheck_sim`, `reader_decodes_renamed`.
- **Part 2 — Flat-image & bootstrap snapshot codec (6,300–11,000 lines over `LeapRefinement/Image/*`):**
  - `snapshot_encode_fresh_all` (extend `FreshProof.lean` from `DECLS` to all 9 tables + `FREE_NAMES` + `HINTS`/`HINT_TABLE`, **2,500–4,500 lines**);
  - `snapshot_encode_extending_all` (`shared_base_image` prefix-copy + suffix-merge path of `snapshot/encode.rs`, **2,000–3,500 lines**);
  - `encode_bootstrap_registry_spec`, `decode_bootstrap_registry_spec`, `ownerMap_mapped_spec`, `mappedArtifactRows_spec`, `check_quotient_members_spec` (**1,500–2,500 lines**);
  - `staged_write_spec` (re-targeting `Image/WriterHost.lean` to `origin/main`'s `Staged`, **300–500 lines**).
- **Part 3 — Closing the opaque `Pages`/`flat::Image`/`HashSlots` boundary (1,500–2,500 lines):**
  - Tiny Rust refactor (`Cache<T, D: Decoder<T>>` removing `fn` pointers in `storage/page_cache.rs`), Charon/Aeneas extraction, and proofs of `pages_family_return`, `pages_family_host_reads`, `pages_trim_law`, `hashSlots_as_slice_spec` over §0 library externals for `OnceLock`/`Mutex`/`Arc`.

### M6c. Simulation of Active Views, Module Calls, Snapshots, and `freeze`/`thaw` (**6,700–11,500 lines**)
- **Relation extensions:** replace `ViewsIdle` with `RepViews` (tying all 23 fields of `ModuleViews` + `OwnerMap` + `MappedArtifactRows` to `ViewsK`), generalize `InputUnpacked` to `RepPacked` (flat-backed `Base`/`Map`/`OwnerMap`/`HintIndex` alongside local overlays), add `RepFrozen` for `Arc<Frozen>`.
- **Named simulation theorems (uniform 3.4 shape):**
  - Existing M3–M4 calls (`declare`, `flush`, `checkpoint`, `commit`, `rollback`, `query`, builders, inspections) lifted from `ViewsIdle`/`InputUnpacked` to `RepViews`/`RepPacked` (**2,500–4,500 lines**);
  - `new_root_sim`, `name_native_module_sim`, `enter_root_view_sim`, `declaration_name_sim`, `display_name_sim`, `visible_constant_sim`, `declared_sim`, `repeated_sim`, `view_generation_sim` (quarrying `M4Views.lean`, **1,200–2,000 lines**);
  - `begin_module_artifact_sim`, `commit_module_artifact_sim`, `rollback_module_artifact_sim`, `import_module_artifact_sim` (**1,500–2,500 lines**);
  - `write_bootstrap_sim`, `load_bootstrap_mapped_sim`, `load_bootstrap_mapped_root_sim`, `freeze_sim`, `thaw_sim` (extending `Image/FreezeThaw.lean` to all 9 tables + `views` + `native::record` `HolderOK` + `renew_pages`, **1,500–2,500 lines**).

### M6d. Multi-Process DAG Assembly to `kernel_sound_dag` (**1,000–1,800 lines**)
- **Definitions:** `Site`, `DagWiring`, `HashInjectiveOn`, `ReadableDag`, `acceptedDag`, `DepClosedM6`, `InventoryModeledM6`, `CertReg` (`CertSection`, `CertSnapshot`, `CertFrozen`).
- **Named theorems:**
  - `dag_readable` (constructs global `ms` across runs, preserving handle meanings across `thaw` and `loadBootstrapMapped{,Root}` and restoring on `rollbackModuleArtifact`);
  - `dag_trace_sim` (strong induction on `(k, i)` via `W.acyclic`, maintaining `CertReg`, `Rep`/`RepFailed`, `K.Inv`, and lockstep with `acceptedDag`);
  - `inventory_modeled_m6` (every `leap-kernel` ABI call in `elab/src/kernel/worker.rs` and non-benchmark `elab/src/kernel.rs` belongs to M6 `Call`);
  - **`kernel_sound_dag`** (main §1.6 theorem, reusing Milestone 5's `Realizes`, `AnswerHolds`, `EnvExtends`, and per-part `Consistent` projections).

### Summary Table

| Sub-milestone | Scope | New / re-cut Lean lines |
|---|---|---|
| **M6a** | Extended `Model.K` (`ViewsK`) + `rename_sound_transport` + `entry_setSupported_mapHead` | 2,000–3,500 |
| **M6b** | Artifact codec + flat-image (fresh & extending) + bootstrap registry + `Pages` boundary closure | 10,800–19,000 |
| **M6c** | `RepViews`/`RepPacked`/`RepFrozen` + simulation of all module, view, snapshot, `freeze`/`thaw` calls | 6,700–11,500 |
| **M6d** | `dag_trace_sim` + `InventoryModeledM6` + `kernel_sound_dag` (§1.6) | 1,000–1,800 |
| **Total M6** | Full Milestone 6 (zero external-root premises, zero opaque in-house code) | **20,500–35,800** |

*Parallelism:* **M6a** depends only on M1a–M1c (and `HeadTransport`/`FootprintRestrict`) and can proceed in parallel with M0 and M2–M4. **M6b** (Part 3's tiny `page_cache.rs` refactor can land during M0!) and **M6c–M6d** run after the kernel speed rework settles and re-pins.
