# M4 Entry Points and the Dependency-Closure Footprint Theorem

This blueprint specifies two components of the `leap-kernel` soundness proof:

1. **M4 entry points** — the module-view, root-input, native-artifact, snapshot/freeze, inspection, limit, and memory-release operations that extend `KernelSound (Allowed 3)` to `KernelSound FullAlphabet` (`ideas/kernel-soundness/kernel-end-statement.md` §§1, 4, 6).
2. **The footprint / dependency-closure theorem** — the construction that extracts a well-formed, dependency-closed, `sorryAx`-free sub-environment `E'` from an unfiltered operational execution of a real library (such as `Init.Prelude` and downstream packages containing `sorryAx`), connects `E'` to `Metalean`'s set-theoretic relative soundness, consistency, and arithmetic transfer (`Metalean/SetSemantics/Consistency/RelativeSoundness.lean`, `Builtin/False.lean`, `Arithmetic.lean`), and ties every retained declaration and target theorem back to its exact installed entry in the full library `E`.

All Rust paths are relative to `kernel/src/`, Lean refinement paths to `kernel/verification/refinement/`, and Metalean paths to `kernel/verification/metalean/Metalean/`.

---

## Part I. M4 Entry Points

### 1. Call alphabet, state extensions, and current extraction boundary

#### 1.1 M4 call alphabet

M4 adds the `tier = 4` constructors to `Leap.EndStatement.Call` (`ideas/kernel-soundness/kernel-end-statement.md` §§1.1, 6):

| Group | Rust entry points | Role in `Call` / `HostState` |
| --- | --- | --- |
| **Root creation** | `Input::new_root` (`parse.rs`) | Creates a fresh settled input with `isRoot = true` for its entire lifetime. |
| **Module views & routing** | `Input::{name_native_module, base_modules, base_owner, enter_module, enter_root_view, declaration_name, visible_constant, declared, display_name, repeated, view_generation, declaration_identity}` (`parse/views.rs`) | Registers native module names and base ownership, opens/closes view scopes and partial-axiom masks, routes display names to structural keys (including copy minting and prefix relocation), and queries view metadata. |
| **Native module artifacts** | `Input::{begin_module_artifact, rollback_module_artifact}` (`artifact/mod.rs`); `Input::{commit_module_artifact, import_module_artifact}` (`artifact/io.rs`) | Opens a two-checkpoint module scope, hashes/serializes and registers a committed module section, rolls back an open module, or replays an immutable section into a receiver. |
| **Snapshots & freeze/thaw** | `snapshot::{path, create, write, load, load_mapped, write_bootstrap, load_bootstrap_mapped, load_bootstrap_mapped_root, freeze, thaw, thaw_root}` (`snapshot.rs`) | Computes ABI-qualified paths, ingests trusted flat exports, writes/loads flat and bootstrap images, and seals/restores immutable in-memory `Arc<Frozen>` bases. |
| **Inspections** | `Input::{get_decl, name_key, name_text, name_count, get_level, get_node, term_counts, count}` (`parse.rs`); `declaration::identical::fingerprint_of` (`declaration/identical.rs`) | Physical queries over arenas, rows, counts, and 128-bit structural fingerprints (note `fingerprint_of` takes `&mut Input` to populate memoization caches and returns `Result<u128>`). |
| **Limits** | `limits::with_limits` (`limits.rs`) | Sets thread-local `DECLARING` for enclosed calls and restores previous limits via an RAII drop guard. |
| **Memory release** | `Input::{release_checking_memory, take_large_checking_release}` (`parse.rs`) | Drops pooled checking stores (`self.stores`) and trims decoded image pages when ready and idle; reports and clears `self.large_checking_release`. |

`HostState` carries, per live input `i`, its permanent `isRoot : Bool` flag, its view/ownership/mask state (`views`), its checkpoint stack, its published/acquired immutable byte buffers and `Arc<Frozen>` values, and its file/rename I/O effects (`hostObs`).

#### 1.2 Current extraction and specification boundary

The current whole-crate Aeneas extraction (`kernel/verification/aeneas/translate.sh` `--mode=whole`, `generated/Kernel/Funs.lean`, `generated/Kernel/FunsExternal.lean`) and end-statement syntax (`src/LeapRefinement/EndStatement/Calls.lean`) partition M4 into three concrete layers:

1. **Already extracted transparently in `generated/Kernel/Funs.lean`:**
   - Root creation and queries: `parse.Input.{new_root, into_root, is_root}`.
   - Module views and routing: `parse.views.Input.{name_native_module, base_modules, base_owner, enter_module, enter_root_view, enter_module_view, declaration_name, visible_constant, declared, display_name, repeated, view_generation, declaration_identity}` and `parse.views.{subsumes, ModuleViews.select_all}`.
   - Artifact lifecycle and codec core: `parse.artifact.Input.{begin_module_artifact, rollback_module_artifact, commit_hashed_artifact, import_hashed_artifact}` and `parse.artifact.{encode, replay, arena.*, decls.*, manifest.*}`.
   - Inspections and memory release: `parse.Input.{get_decl, name_key, name_text, name_count, get_level, get_node, term_counts, impl.count, release_checking_memory, take_large_checking_release, freeze_views, thaw_views}` and `declaration.identical.fingerprint_of`.
2. **Currently excluded or opaque in `translate.sh` / `FunsExternal.lean` (extraction prerequisites for full M4):**
   - Charon-excluded modules: `parse::artifact::io` (`commit_module_artifact`, `import_module_artifact` Blake3 wrappers over `commit_hashed_artifact`/`import_hashed_artifact`, and the bootstrap registry codec), `parse::views::bootstrap`, and `parse::trusted`.
   - Opaque external axioms in `FunsExternal.lean`: `snapshot::*` (`path`, `create`, `write`, `load`, `load_mapped`, `write_bootstrap`, `load_bootstrap_mapped`, `load_bootstrap_mapped_root`, `freeze`, `thaw`, `thaw_root`), `flat::*`, `storage::producer::*`, `storage::packed::*` (`Pages::{get, trim, bytes, is_shared, share, renewed}`, `HashSlots`, `MappedArtifactRows`), `parse::Input::ensure_quiescent`, and `limits::{with_limits, DECLARING, NEVER, CancelToken, Limits::declaring}`.
3. **End-statement Lean syntax:** `Leap.EndStatement.Call` (`src/LeapRefinement/EndStatement/Calls.lean`) currently defines only M1–M3 constructors (`tier ≤ 3`). Extending `Calls.lean`, `HostState`, `StepPinnedSlice`, and `Statement.lean` with the M4 constructors (including `freeze`/`thaw`/`thaw_root`) is the first M4 specification step alongside un-opaquing the pure M4 codecs (`ensure_quiescent`, `parse::artifact::io`, `parse::views::bootstrap`, `parse::trusted`, `snapshot::*`, `flat::*`, and packed-page/base storage).

---

### 2. View-parameterized coupling (`M4InputCoupled`), views, and copy routing

#### 2.1 Why `M1InputCoupled` cannot carry M4

`M1InputCoupled` (`Layered/Check/EntryPointsSoundness.lean:8216-8245`) hard-codes `inp.views.current = none` and empty `inp.views.local`. Consequently, `enter_module`, `enter_root_view`, and copy-minting calls to `declaration_name` cannot preserve `M1InputCoupled`.

M4 replaces `M1InputCoupled` with a **view-parameterized coupling `M4InputCoupled inp T`** (recovering `M1InputCoupled` at `inp.views.current = none ∧ inp.views.local = ∅ ∧ inp.root = false`) consisting of:

1. **Core physical invariants:** `StoreOK`, `LevelArenaWF`, `InstOK`, `NameTablesOK`, `EnvOK inp.t inp.env inp.context rows`, `KnownOK`, `StorePoolEntryOK` on `inp.stores`, fresh `StoreInv` on `inp.checks`, queued-job generation uniqueness, and settled safe-declaration coverage.
2. **Active view scope (`BindingTableAt`):** at the active `ReadScope s` determined by `inp.views`:
   - `B.resolve n = some o` iff structural key `n` denotes physical row `o`, which is installed and structurally in scope at `s` (for submitted syntax: visibility of `slot(o)` in `s`'s import closure; for previously bound bodies: preservation of the introducing occurrence through the placement map). `resolve` never consults the current display-name winner.
   - `B.support k = some o` iff `k ∈ fixedSpellings` (`synthetic::SPELLINGS`), `o` is an installed visible member of `s` with exact key `k`, the captured view route fixes `slot(o)` (`route(s, slot(o)) = slot(o)` — never a copy), and `stageAllowsBinding(s, o)` holds.
3. **Effective partial-axiom mask coherence:** every entry in `inp.views.partial_definitions` corresponds to a masked partial definition whose current row in `env.decls` is its unsafe-axiom presentation (retaining `unsafe_ = true`) while its saved original row had `partial = true`. Neither presentation has a safe logical coordinate in `B.coord`, so masking and restoring (`restore_partial_definitions` on checkpoint commit/rollback) preserve `B.coord`, `E`, and `WorldAgreesC` (with `clear_checking_stores` and `clear_dependencies` invalidating stale checking/dependency caches).
4. **Copy and `subsumes` routing coherence:** every route in `views.local` maps a display name to either a visible existing key or a fresh uninstalled copy key (relocated under the longest proper prefix copied in the current view when it contains no `_leap_copy`, so constructors of a copied inductive stay inside its namespace), and `ModuleViews::select_all` / `subsumes` guarantees that no two distinct unsubsumed visible copies collide on the same display name.
5. **Re-proved `declare` / `flush` / root-quotient steps over `M4InputCoupled`:** `declare`, `flush`, and `quotient::declare` are proved directly against `M4InputCoupled` (including `eqHead = ηEq` coherence on root inputs — §3 item 4 below — and visibility-checked dependency lookup via `get_dependency`).

#### 2.2 Per-operation view contracts

1. **`name_native_module(module, name)` (`parse/views.rs:533-548`):** requires `transaction_ready`, `transaction.is_none()`, `name ≠ ""`, and fresh `module`/`name` in `views.{modules, native_modules, native_indices}`. Records the bidirectional index/name mapping and frames `t`, `env`, `jobs`, `pending`, `H`, `Q`, and `M4InputCoupled`.
2. **`base_modules(modules)` (`parse/views.rs:572-592`):** requires `transaction_ready` and `views.closures.len() = 0`. Inserts the base module DAG in topological order (rolling back all inserted base modules on any error), sets `views.base = modules.len()`, and clears `fingerprints`. Frames `t`, `env`, `H`, `Q`, and `M4InputCoupled`.
3. **`base_owner(n, module)` (`parse/views.rs:595-611`):** requires `transaction_ready` and a valid base module ordinal `o < views.base`. Idempotent if `owner[n] = some o`; if `n` is an unowned declared row, records `owner[n] = o`, clears `dependencies`, and sets `context_reset = true`. Frames `t`, `env`, `H`, `Q`.
   - **Ownership closure premise (base ownership and bootstrap registries):** reassigning ownership does not alter `E` or already-settled judgments at `H`. When a subsequent check runs inside a restricting view, `WorldAgreesC` over that view's visible rows requires the ownership assignment in force at that cut — whether supplied by caller `base_owner` calls or restored from a bootstrap image's section registry — to preserve dependency closure of every retained visible row's references (all constants, projection owners, literal support, and public package siblings, including after owner reassignment). This is proved automatically for kernel-installed rows and replayed sections, and is an explicit premise on caller-supplied base ownership and external bootstrap registries (`ideas/kernel-soundness/kernel-end-statement.md` §4.1).
4. **`enter_module(module, name, imports)` (`parse/views.rs:616-621`):** refuses when `self.root = true`, then forwards to `enter_module_view(module, name, imports, &[])`, which requires `transaction.is_some()`, `views.current = none`, agreement with any registered native module name, and valid direct imports without import clashes (`select_all`). On failure it restores `partial_definitions`, clears `views.current`, removes the module, and leaves `t`/`env`/`H`/`Q` unchanged. Does not flush.
   - **Poisoned-input handling for `enter_module`:** in `parse/views.rs:616-621`, `enter_module` does not call `self.transaction_ready()?` (unlike `enter_root_view` at `parse/views.rs:626`). Before M4 formalization of `enter_module`, either add `self.transaction_ready()?` to `enter_module` (after coordinator soundness sign-off, aligning it with `enter_root_view`), or model the poisoned branch directly in `M4InputCoupled` (on a poisoned input, `transaction_failed` remains `true`, blocking `declare`/`flush`/`commit` until `rollback` clears both `views.current` and `transaction_failed`, so no new judgment is emitted while poisoned).
5. **`enter_root_view(module, name, imports, partial_axioms)` (`parse/views.rs:625-636`):** requires `transaction_ready`, `self.root = true`, `native_module_name(module) = none`, and (when `partial_axioms` is non-empty) empty `jobs` and `pending`. Activates the module view and partial-axiom mask via `enter_module_view` and sets `self.root_view = Some(module)`. Does not flush; preserves `H`, `Q`, and `M4InputCoupled` under the masked view scope.
6. **`declaration_name(n)` (`parse/views.rs`):** returns a live name handle in `env.names`/`env.name_keys` without mutating `env.decls`, `H`, or `Q`, preserving `EnvOK`, `NameTablesOK`, `StoreOK`, `H`, `Q`, and `M4InputCoupled` (minting a fresh uninstalled copy name under `views.local` when required, discarded on rollback if unused).
7. **View inspections (`visible_constant`, `declared`, `display_name`, `repeated`, `view_generation`, `declaration_identity`):** pure observers (except `display_name`, which may intern the display counterpart name into `env.names`/`env.name_keys`, preserving `NameTablesOK` and all existing cells). None alters `env.decls`, `H`, or `Q`, and none certifies a pending job.

---

### 3. Root inputs

An input has `isRoot = true` iff it was created by `Input::new_root`, `snapshot::load_bootstrap_mapped_root`, or `snapshot::thaw_root`; no operation flips `isRoot`. Four invariants govern root inputs:

1. **No publication:** `begin_module_artifact`, `commit_module_artifact`, `snapshot::write`, `snapshot::write_bootstrap`, and `snapshot::freeze` check `!self.root` (`ensure_publishes` / `ensure_quiescent`) before flushing, mutating state, or performing file I/O, returning `Err` with the input and host unchanged.
2. **View discipline:** `enter_module` is refused on a root input; `enter_root_view` is refused on a non-root input. `commit_checkpoint` refuses to close the checkpoint owning `self.root_view` before any flush (behaving like a wrong-token refusal).
3. **Protected spellings on `declare`:** on a root input, `declare` outside an active view (`views.current = none`), or a fresh `declare` whose submitted member key is the exact key of one of the 141 protected spellings (`synthetic::SPELLINGS` plus artifact-fixed names), returns `Err` before any installation or poisoning, leaving `H`, `Q`, and `transaction_failed` unchanged.
4. **Root-input `Quot` prerequisites (`quotient.rs:16-124`):** on a non-root input, `quotient::declare` resolves `Eq`, `Quot`, and `Quot.mk` through `B.support` (exact uncopied keys). On a root input, `quotient::declare` reads the primitive's display name via `input.display_name(d.name)` and resolves each prerequisite via `input.visible_constant(n)` (which may select a copy declared by the root). Because `Metalean`'s `EntryWF.quot` depends only on `(E₀.get ηEq).block = Eq.block` and permits multiple quotient entries over distinct `ηEq` heads, `quotient_declare_metalean_sound` generalizes over `M4InputCoupled` by parameterizing `ηEq` and `ηQuot` over the view-routed safe occurrences (maintaining `eqHead = ηEq` coherence with the captured view scope).

---

### 4. Native module artifacts

#### 4.1 Lifecycle and checkpoint framing

- **`begin_module_artifact(module)` (`artifact/mod.rs:163-203`):** requires `!self.root`, checks `opens(ev)` (direct imports installed with matching hash and toolchain, `transaction_ready`, `!in_module`, registered native module name match, `!has_unowned_declarations`), then opens two nested checkpoints (`publication`, then `module`) and calls `enter_module_view`. Any failure after `publication` rolls back the opened checkpoint(s), leaving `H` at the first retained opening settlement (`drained(post)`).
- **`rollback_module_artifact(checkpoint)` (`artifact/mod.rs:205-215`):** rolls back `checkpoint.module` then `checkpoint.publication`, restoring the exact pre-`begin_module_artifact` cut and clearing post-mark copy reservations, without publishing any section.
- **`commit_module_artifact(checkpoint, module, provenance)` (`artifact/io.rs:23-31`, `artifact/mod.rs`):** checks **`self.ensure_publishes()?` first** (refusing root inputs without touching the checkpoint stack), then delegates to `commit_hashed_artifact`, which checks `owns_checkpoint(&checkpoint.module)` (refusing without touching the stack on mismatch), then checks `module.toolchain == checkpoint.toolchain` and `artifact_commit_imports(module)` (rolling back both checkpoints on error). Next it takes `views.installed_blocks`, commits `checkpoint.module` (settling the module suffix and restoring any masked partial definitions), encodes and Blake3-hashes the section `(section, rows, addresses) = encode(...)`, registers the section in `views.artifacts`/`bases`, and commits `checkpoint.publication`. On any error after `owns_checkpoint`, cleanup rolls back `checkpoint.publication`. Once returned, `section` is an immutable `PublishedProduct` whose producing cut is the settled module cut and outlives any later ancestor rollback.

#### 4.2 Writer reconstruction and receiver replay across differing import orders

Every native artifact section `b` has a fixed binary format (`artifact/manifest.rs`, `artifact/arena.rs`, `artifact/decls.rs`): manifest (magic, version, `toolchain`, `Provenance`, module name, ordered direct import `(name, hash)` pairs, content digest), local name/level/node/meta arenas, sparse dependency references qualified by owning module identity and row address, display-name directory, and ordered declaration blocks grouped by `Group` (`Ordinary`, `Partial`, `Inductive`, `BootstrapInductive`, `Quotient`). The writer rejects retained theorem-body identities, preserving erased `Opaque` rows with fingerprints.

**Import-order counterexample to order-preserving replay embeddings.** Suppose a writer installs two independent modules `A; B` and commits module `C` importing `[A, B]`, while a receiver installs the same independent modules in the opposite order `B; A` before calling `import_module_artifact` on `C`. Because `A` precedes `B` in the writer's dependency slice `S` and `B` precedes `A` in the receiver's environment `V.E`, **no order-preserving `SigsEmb` from `S.ζ` to `V.ζ` exists!**

Therefore the M4 writer/replay theorems cleanly separate two morphisms (see Part II §3 for the exact Lean definitions):

1. **Writer fidelity (`commit_module_artifact_sound`, order-preserving thinning `SigsEmb`):**
   For a healthy `commit_module_artifact` at settled cut `h_w` with world `W_w = D[h_w]`, the writer's dependency-closed slice `writerSlice W_w` (consisting of the module's declared dependency closure plus the ordered delta `views.installed_blocks`) is a **subsequence** of `W_w` in the writer's own order, so it embeds into `W_w.E` via an **order-preserving `EnvSub (writerSlice W_w).E W_w.E ι`** (constructed by Part II's footprint restriction theorem!). The emitted bytes `b` satisfy `decode(.section, b) = some r`, `ExternalBytesEq b (writerSlice W_w)`, realization of every safe delta row at its source predecessor in `writerSlice W_w`, and closure of every explicit and implicit dependency of the delta inside the declared closure.
2. **Receiver replay (`import_module_artifact_sound`, arbitrary signature-preserving `EnvMap`):**
   Given a receiver input at settled world `V = D[h]` and acquired section `b` whose `EvidencePlan` selects either an earlier writer node (supplying `writerSlice W_w`) or an external leaf (`S = roots[b]` via `RootPremises`), a successful `import_module_artifact` satisfies `ReplayEq D h b hh`:
   - `import_module_artifact` validates `opens(ev)`, sparse references in the import closure, fresh destination keys respecting fixed-name relocation restrictions, closedness, universe arity/scope, row kinds/flags, literal support, `validate_inductive_links` for `Group::Inductive`, and re-checks `Group::Partial` blocks via `mutual_definitions` under any active partial-axiom mask.
   - Define the injective receiver placement map `φ = receiverPlacementMap(b, replay V)` on `S.dependencyAddresses ∪ S.localAddresses` (coalescing repeated references to the same qualified source address).
   - On `S`'s dependency slice `S.depE : Env ζ_dep`, `φ` induces an **arbitrary signature-preserving head renaming `ρ : HeadRen ζ_dep V.ζ`** (NOT required to preserve order!) satisfying **`EnvMap S.depE V.E ρ`**:
     - exact `Env.get` lookup naturality (`V.E.get (ρ η) = (S.depE.get η).mapHead ρ`) covering constants, definitions, opaques, axioms, quotients, inductive blocks, constructors, recursors, and nested auxiliaries, and
     - preservation of `RecAllowed` and `HeadRuleSet` permissions (`K_dep.MapsToHeadRen ρ K_V`).
   - Block-by-block across `S`'s ordered delta, `DefeqR.mapHead` along `EnvMap` transports each safe source `EntryWF` / `InductiveBlockWF` / `Quot` derivation from `S` into `V.E`, extending `ρ` step-by-step (`.here ↦ .here`, `.there η ↦ .there (ρ η)`) and building the genuine `Env.Prefix V.E W.E` (`actualDeltaExtension`). Flagged rows (`unsafe_` or `partial`, including re-checked `Group::Partial` blocks) add no logical entry to `E`, preserving `EnvOK` via `InstallUninterpreted` and matching the effective receiver mask.

*(Note: `ideas/kernel-soundness/kernel-end-statement.md` §4.1 is updated in tandem to replace the order-preserving embedding requirement on receiver replay with this signature-preserving `EnvMap`.)*

---

### 5. Snapshots, bootstrap images, and in-memory `Frozen` bases

#### 5.1 Flat snapshots and bootstrap images

- **`snapshot::path(export)`:** pure path computation; frames all kernel state.
- **`snapshot::create(export)`:** reads a trusted flat export, ingests rows via `parse/trusted.rs` (`trusted_dependencies` walking safe rows with `check_dependencies` and uninterpreted rows with `check_uninterpreted_expr`, followed by `trusted_entry`), and writes the flat image via `write_image`. Under `RootPremises` on the external export leaf, `snapshot::create` publishes an image satisfying `ExternalBytesEq` at the exact serialized projection.
- **`snapshot::write(input, export)` / `snapshot::write_bootstrap(input, dest, sections, toolchain)`:** require `input.ensure_quiescent()` (`parse.rs:380-389`: `ensure_publishes()`, `jobs.is_empty()`, `pending.is_empty()`, **`transaction.is_none()`**, `clique.is_none()`, and `!transaction_failed`). `write_bootstrap` additionally requires `encode_bootstrap_registry(input, sections, toolchain)` (exact ordered section registry and complete declaration ownership). Both borrow `input` immutably (leaving the caller's journal unchanged) and publish the serialized projection of `H ++ Q` at quiescence.
- **`snapshot::{load, load_mapped, load_bootstrap_mapped, load_bootstrap_mapped_root}`:** start a fresh epoch (`HistoryCut.loaded b`) with `BaseEq D b hh`. `load_bootstrap_mapped[_root]` verifies the bootstrap registry against `(sections, toolchain)` and restores `views` ownership/artifact metadata; `load_bootstrap_mapped_root` sets `isRoot = true`. When `EvidencePlan` links a load to an earlier writer in the same prefix, `BaseEq` needs no external typing premise; otherwise `RootPremises` supplies `roots[b]`.

#### 5.2 In-memory `freeze`, `thaw`, and `thaw_root`

`snapshot::{freeze, thaw, thaw_root}` (`snapshot.rs:213-345`) seal and restore a quiescent `Input` in memory without binary encoding/decoding:

- **Distinction from `write_bootstrap`:** unlike `write_bootstrap` (which requires a complete ordered section registry and records only its sections' module identities), `freeze` accepts inputs with **unowned declarations and caller-supplied `base_modules`** and preserves **every** named native module identity (`freeze_views`), matching an in-memory fork of the quiescent input's tables and views while dropping export indices, value stores, and traversal caches.
- **`freeze(input)`:** checks `ensure_quiescent()` (which enforces `!self.root`, idle `jobs`/`pending`, `transaction.is_none()`, `clique.is_none()`, `!transaction_failed`), `!input.in_module()`, and that no arena/table is leased or held (`leased()`, `held()`, `seal_shared()`, `frozen_map()`, `freeze_tables()`). Every refusal occurs before sealing, returning `(err, input)` unchanged. On success it consumes `input`, seals `nodes`/`meta`/`levels`/`names`/`name_keys`, clones `level_map`/`name_map`/`name_intern`/`decls` and `views`, optionally calls `renew_pages()` if `shared_page_bytes() > budget`, and returns an immutable `Arc<Frozen>`.
- **`thaw(base, threads)` / `thaw_root(base, threads)`:** constructs a fresh `Input` sharing read-only `Base` handles to `base`'s sealed arenas, cloned maps, `count`, and thawed `views` (`thaw_root` sets `isRoot = true`). Because `Arc<Frozen>` is immutable and each thawed input writes only into its own delta layers above the sealed base, inputs thawed from one `Arc<Frozen>` are mutually independent and satisfy `BaseEq` with the producing cut of `freeze` (identity placement map `φ = id`, zero codec obligation, no external leaf in `EvidencePlan`).
- **Proved storage laws (not host-trusted):** per `ideas/kernel-soundness/kernel-end-statement.md` §5, cell-value preservation across `Base::share`, `renew_pages`, `seal_shared`, `frozen_map`, `freeze_tables`, and `Pages::trim` is an **in-house proof obligation** over the extracted/modeled storage implementation, NOT a host axiom in `ExtractionAndHostPremises`.

---

### 6. Inspections, `with_limits`, and memory release

- **Pure physical inspections (`get_decl`, `name_key`, `name_text`, `name_count`, `get_level`, `get_node`, `term_counts`, `count`):** take `&self`, leave `HostState`, `H`, `Q`, and all arenas unchanged, return the exact captured arena/map cell, length, or group count, and emit no semantic claim about pending jobs.
- **`fingerprint_of(input: &mut Input, e: Expr) -> Result<u128>` (`declaration/identical.rs:114-119`):** takes **`&mut Input`**, populates `input.fingerprints` memoization caches (`exprs`, `levels`, `names`, `constants`), and can return `Err` (e.g., if a referenced constant lacks a `declaration_identity`). Because `fingerprints` is purely a memoization cache unread by `t`, `env`, `views`, checking, or `M4InputCoupled`, `fingerprint_of` frames `t`, `env`, `views`, `H`, `Q`, and `M4InputCoupled` identically on both `Ok` and `Err`.
- **`with_limits(heartbeats, max_rec_depth, cancel, f)` (`limits.rs:13-32`):** updates thread-local **`DECLARING`**, runs `f`, and restores prior limits via an RAII `Drop` guard. Inside `check_declaration`, each check runs with `Budget::from(Limits::declaring())` and returns `en.budget.finish(r)`. On `.Ok`, `Budget::finish` guarantees `self.reached = None`, so the successful execution itself directly yields a valid checking `Derives` certificate (we do not assert observational equality with a separate unbounded rerun, because limits are captured at submission time and only force rejection if spent or cancelled — already captured by `Budget::beat` / `Budget::finish` framing in `Layered/Check/CheckTyped.lean`).
- **`take_large_checking_release` (`parse.rs:2061-2063`):** reads and clears `self.large_checking_release`, framing every field of `M4InputCoupled`.
- **`release_checking_memory` (`parse.rs:2066-2074`):** requires `transaction_ready` and empty `jobs`/`pending`; it clears **`self.stores` only** (`self.stores = Vec::new()`) and trims decoded image page caches (`pages::trim_decoded_pages(self)`), leaving **`self.checks` untouched** as well as `t.scope.nodes`, `t.u.levels`, `env.*`, `views`, `H`, `Q`, and `M4InputCoupled` (an empty `stores` pool trivially satisfies `StorePoolEntryOK`, and `pages::trim_decoded_pages` preserves decoded cell values by the proved packed-page invariant).

---

### 7. Premises and proof order for M4

#### Explicit premises

1. **`RootPremises (unionLeaves J plans) roots`:** for each external leaf `b` not produced by an earlier writer in the prefix: `ExternalBytesEq b (roots b)`, `EnvWF (roots b).E`, `CatalogueAndLedgerAtRoot b (roots b)`, and `SharedDependenciesAgree roots`. Vacuous (`True`) whenever every acquisition has an earlier writer in the prefix.
2. **Host / FFI laws in `ExtractionAndHostPremises`:**
   - immutable mapped `Backing` lifetime (bytes behind a live `flat::Image` do not mutate while any `Input` or `Arc<Frozen>` references them);
   - `Arc` immutability / reference-count semantics and atomic/mutex/cancellation/thread-local `DECLARING` operational laws;
   - atomic rename / file-I/O observation coupling in `hostObs` for `snapshot::{create, write, write_bootstrap, load, load_mapped, load_bootstrap_mapped, load_bootstrap_mapped_root}`.
   *(Cell-value correctness of `Base::share`, `renew_pages`, `seal_shared`, `frozen_map`, `freeze_tables`, and `Pages::trim` is proved in-house, not placed in `ExtractionAndHostPremises`.)*
3. **Ownership closure premise:** any caller-supplied `base_owner` assignment or external bootstrap image section registry used to restrict visibility of a base preserves dependency closure of every retained visible row's references and package siblings (automatic for kernel-installed rows and replayed sections).

#### M4 proof order

1. **Extraction & `Call` extension:** extend `EndStatement/Calls.lean` and `Statement.lean` with M4 constructors (including `freeze`/`thaw`/`thaw_root`); un-opaque `ensure_quiescent`, `parse::artifact::io`, `parse::views::bootstrap`, `parse::trusted`, `snapshot::*`, `flat::*`, and packed-page/base operations.
2. **View-parameterized coupling (`M4InputCoupled`) & pure framing:** define `M4InputCoupled`, re-prove `declare`/`flush`/root-quotient over it, prove framing for inspections (including `fingerprint_of`'s cache mutation), `release_checking_memory` (`stores` only), `take_large_checking_release`, `Input::new_root`, publication refusal, and `declaration_name` / `name_native_module` / `base_modules` / `base_owner`.
3. **Views & partial-axiom masks:** `BindingTableAt` transport under `enter_module` / `enter_root_view` (including poisoned-input handling for `enter_module`), partial-axiom masking and restoration on commit/rollback, copy/`subsumes` routing, and `WorldAgreesC` under view visibility.
4. **`freeze` / `thaw` / `thaw_root`:** in-house proofs of `seal_shared`, `frozen_map`, `freeze_tables`, `Base::share`, and `renew_pages` cell-value preservation, and `BaseEq` with identity placement.
5. **Native artifact writer & replay:** `begin_module_artifact` / `rollback_module_artifact` checkpoint framing, `commit_module_artifact` (`ensure_publishes` before `owns_checkpoint`) writer fidelity via `SigsEmb`, and `import_module_artifact` injective placement map `φ` + non-order-preserving `EnvMap` / `DefeqR.mapHead` replay.
6. **Flat & bootstrap codecs:** `decode`/`encRows` round-trip for `snapshot::{write, write_bootstrap, load, load_mapped, load_bootstrap_mapped, load_bootstrap_mapped_root}`, and `snapshot::create` trusted ingestion under `RootPremises`.
7. **Assembly:** extend `EvidencePlan` (`defaultPlan`), prove `Coherent` and `FamilyOK` across the full M4 alphabet, and deduce `KernelSound FullAlphabet`.

---

## Part II. The Footprint / Dependency-Closure Theorem

### 1. Motivation and exact target

Real Lean libraries contain `sorryAx` (`Init.Prelude` declares the safe axiom `sorryAx : (α : Sort u) → Bool → α` alongside `Bool.false : Bool`). In any realized environment `E` containing both, the closed term `sorryAx.{0} Expr.falseTy Bool.false` has type `Expr.falseTy` in `E[.nil]`. Consequently:

- `E.Con` is **false**;
- `¬ ∃ e, E[.nil] ⊢ e : Expr.falseTy` is **false**;
- `Env.Model.{0} E` and `ModeledPrefix` at `E` are **uninhabited**.

Yet an individual theorem `th` (or an entire `sorry`-free module or project built atop `Init.Prelude` and `Mathlib`) does not depend on `sorryAx`. The footprint theorem starts from an **unfiltered operational execution** producing full environment `E : Env ζ` (which may contain `sorryAx`, arbitrary unmodeled axioms, unsafe/partial rows, mutual blocks, and nested inductives) and a pre-erasure dependency-closed set `Keep` of safe blocks containing a target declaration `th` (or a set `Target ⊆ Keep`), and constructs:

- a smaller well-formed environment `E' : Env ζ'` with `EnvWF E'`,
- an order-preserving signature embedding `ι : SigsEmb ζ' ζ` with `EnvSub E' E ι`,
- a restricted binding table `B'` whose image under `ι.toHeadRen` covers **every** safe logical occurrence and role of `Keep` in `B` (and nothing outside `Keep` above the seed),
- for the target declaration `th ∈ Keep`, its exact retained entry in `E'`, its transported type `T'` (`T'.mapHead ι.toHeadRen = T`), and its typing `E'[.nil] ⊢ e' : T'` (plus `E'[.nil] ⊢ v' : T'` with `v'.mapHead ι.toHeadRen = v` for a pre-erasure theorem/definition value), and
- a set-theoretic model `m' : Env.Model.{0} E'` (using `Metalean`'s classical model construction, whose ambient trust base is Lean's three standard axioms plus `Cardinal.exists_inaccessibles` at `Metalean/SetTheory/Cardinal/Inaccessible.lean:40`), yielding:
  1. `E'.Con` and `¬ ∃ e : Expr ζ' 0 0, E'[.nil] ⊢ e : Expr.falseTy`;
  2. for every public `False` head `ηF : Head ζ' (.inductive False.sig)` in `E'`, `¬ ∃ e : Expr ζ' 0 0, E'[.nil] ⊢ e : Expr.false ηF` (via `Metalean.False.not_inhabited`, `Metalean/SetSemantics/Consistency/Builtin/False.lean:35`);
  3. semantic validity of `th` and every closed typing `E'[.nil] ⊢ e' : T'` in `m'`: `∀ ls, m'.atoms[![]]⟦e'{ls}⟧ ∈ m'.atoms[![]]⟦T'{ls}⟧`; and
  4. first-order arithmetic transfer (`Metalean.arithmetic_transfer`, `Metalean/SetSemantics/Consistency/Arithmetic.lean:357`) whenever `Keep` retains valid `ArithHeads` (`H.Valid E'`) and `th` proves a closed arithmetic formula `φ : ArithFormula H 0` with `φ.Sound m'.atoms`.

---

### 2. Why operational `Derives`-strengthening is the right mechanism (and comparison with replay)

#### 2.1 Two obstacles to naive `DefeqR`-level strengthening

Attempting to restrict `E` to `E'` purely by induction on `Metalean`'s declarative `DefeqR E` judgments hits two fundamental obstacles:

1. **Post-erasure closure breaks `EntryWF.opaque`:** in `Metalean`, a checked theorem `th : A := v` is stored as `Entry.opaque A` with its proof term `v` erased. If `v` used `sorryAx` (for example `th : False := sorryAx.{0} False Bool.false`), then `Entry.opaque Expr.falseTy` mentions zero occurrences of `sorryAx`. Any syntactic dependency closure computed *after* proof erasure retains `th` while dropping `sorryAx`, yielding an inconsistent `E'`. Dependency closure must therefore be computed **before proof erasure** (or backed by explicit producer/root evidence for externally erased opaques — §4.1).
2. **Unconstrained `DefeqR.trans` intermediates defeat naive endpoint induction:** even for pre-erasure closed terms, direct induction on an arbitrary `DefeqR E` derivation breaks at `DefeqR.trans` (and `app`/`beta`/`rec`), because intermediate terms in an unconstrained derivation may mention dropped constants (`sorryAx`, dropped definitions) that do not appear in the endpoints. Eliminating arbitrary intermediates from `DefeqR` would require proving full standardization/confluence metatheory for `DefeqR`.

#### 2.2 Operational `Derives`-strengthening vs. replaying the closed fragment

Both obstacles vanish when strengthening acts on the kernel's own syntax-directed NBE checking derivations (`Derives W Δ f`, `Layered/Nbe/Judgments.lean`) via the already-proved Stage-1 strengthening theorem **`Layered.Check.derives_strengthen_stage1`** (`Layered/Check/Strengthen.lean:1148`):

- Every constant, definition unfolding, projection owner, literal head, and recursor rule consulted by `Derives` is tracked by `CRowEdge` (`Layered/Nbe/CTermNames.lean:35`) and `CFootprint`.
- Given `WorldSubClosed W₀ W S_drop` and `KnownClean W₀ S_drop`, `derives_strengthen_stage1` mechanically strengthens `Derives W Δ f` on clean inputs to `Derives W₀ Δ₀ (maskForm W₀ S_drop F_ok f)` directly over the restricted world `W₀` — never inverting `DefeqR E`.

`ideas/kernel-soundness/kernel-end-statement.md` §7 mentions two possible routes for arbitrary dependency-closed fragments: (A) operational `Derives`-strengthening (chosen here), or (B) replaying only the kept submissions through a fresh `parse.Input` execution. Route A is strictly cleaner:
- Route B would require constructing a brand-new `ExecPinned` run over the filtered submission list, simulating arena interning, hash maps, worker scheduling, cache budgets, and `HostObs` across two separate Rust `Input`s, **and** still proving that every filtered check succeeds (which already amounts to proving `Derives` strengthening!).
- Route A operates directly on the single actual execution's `Derives` certificates, needs zero Rust-state re-simulation, and applies uniformly to typed-API streams, pre-erasure NDJSON streams, and M4 section writer slices.

---

### 3. General `EnvMap` (for replay) and order-preserving `EnvSub` (for footprint thinning)

We separate arbitrary signature-preserving head renamings (needed by M4 artifact replay when writer and receiver install independent imports in different orders — Part I §4.2) from order-preserving signature embeddings (used for footprint thinning and section writer slices).

#### 3.1 Arbitrary signature-preserving `EnvMap` and `DefeqR.mapHead`

```lean
/-- Arbitrary signature-preserving environment homomorphism along `ρ : HeadRen ζ₁ ζ₂`:
every head in `E₁` maps to a head in `E₂` with the exact transported entry (preserving
constants, definitions, opaques, axioms, quotients, inductive blocks, constructors,
recursors, and nested auxiliaries). -/
def EnvMap {ζ₁ ζ₂ : Sigs} (E₁ : Env ζ₁) (E₂ : Env ζ₂) (ρ : HeadRen ζ₁ ζ₂) : Prop :=
  ∀ {sig : Sig} (η : Head ζ₁ sig), E₂.get (ρ η) = (E₁.get η).mapHead ρ
```

Because `DefeqR.map` (`Metalean/Typing/Map.lean`) uses `pre : E₁.as ⟶ E₂.as` exclusively through `Env.get_map`, `Expr.mapHead` functoriality, `RecAllowed` preservation on heads, and rule-set transport — never through order preservation — the exact same induction proves forward transport for **any** `EnvMap`:

```lean
/-- `K₁` maps into `K₂` under `ρ` (preserving allowed unfolding / recursor / quotient rules). -/
def HeadRuleSet.MapsToHeadRen {ζ₁ ζ₂ : Sigs}
    (K₁ : HeadRuleSet ζ₁) (ρ : HeadRen ζ₁ ζ₂) (K₂ : HeadRuleSet ζ₂) : Prop := ...

theorem DefeqR.mapHead {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {ρ : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ ρ)
    {K₁ : HeadRuleSet ζ₁} {K₂ : HeadRuleSet ζ₂} (hK : K₁.MapsToHeadRen ρ K₂) :
    E₁[Γ] ⊢[K₁] e₁ ≡ e₂ : t →
    E₂[Γ.mapHead ρ] ⊢[K₂] e₁.mapHead ρ ≡ e₂.mapHead ρ : t.mapHead ρ
```

Transport of `EntryWF` and `InductiveBlockWF` along `EnvMap` follows immediately, and extending `(E₁, E₂, ρ)` with a newly admitted block `e₁` in `E₁` and `e₂ := e₁.mapHead ρ` in `E₂` extends `ρ` by `.here ↦ .here`, `.there η ↦ .there (ρ η)` to `EnvMap (E₁.snoc e₁) (E₂.snoc e₂)`. This directly handles M4 artifact replay even when independent imports `A; B` and `B; A` appear in opposite orders.

#### 3.2 Order-preserving `SigsEmb` and `EnvSub`

For thinning a writer history or full library execution (removing `sorryAx` and unkept declarations from the middle of `E` while preserving declaration order):

```lean
/-- Order-preserving signature embedding `ζ' ↪ ζ` (subsequence preserving `Sig`). -/
inductive SigsEmb : Sigs → Sigs → Type where
  | nil  : SigsEmb .nil .nil
  | skip {ζ' ζ : Sigs} {sig : Sig} : SigsEmb ζ' ζ → SigsEmb ζ' (ζ.snoc sig)
  | keep {ζ' ζ : Sigs} {sig : Sig} : SigsEmb ζ' ζ → SigsEmb (ζ'.snoc sig) (ζ.snoc sig)

/-- `E'` is the order-preserving sub-environment of `E` selected by `ι : SigsEmb ζ' ζ`. -/
inductive EnvSub : {ζ' ζ : Sigs} → Env ζ' → Env ζ → SigsEmb ζ' ζ → Prop where
  | nil : EnvSub .nil .nil .nil
  | skip {ζ' ζ sig} {E' : Env ζ'} {E : Env ζ} {e : Entry ζ sig} {ι : SigsEmb ζ' ζ} :
      EnvSub E' E ι → EnvSub E' (E.snoc e) (.skip ι)
  | keep {ζ' ζ sig} {E' : Env ζ'} {E : Env ζ} {e' : Entry ζ' sig} {e : Entry ζ sig}
      {ι : SigsEmb ζ' ζ} :
      EnvSub E' E ι → e = e'.mapHead ι.toHeadRen →
      EnvSub (E'.snoc e') (E.snoc e) (.keep ι)
```

Every `ι : SigsEmb ζ' ζ` induces an injective `ι.toHeadRen : HeadRen ζ' ζ`, and every `EnvSub E' E ι` satisfies `EnvMap E' E ι.toHeadRen` (`EnvSub.toEnvMap`).

---

### 4. Unfiltered operational source trace, pre-erasure closure, and `WorldSubClosed` replay

#### 4.1 Unfiltered operational trace (`OpTrace`) and erased proofs

`M1EntryTrace` / `FlushBatchAdmit.snocAxiom` (`Layered/Check/EntryPointsSoundness.lean:8767-8777`) requires `ClassicalAxiomOK` on **every** admitted safe axiom, so it already models its entire endpoint and cannot represent a library containing `sorryAx`.

The footprint theorem therefore takes an **unfiltered operational trace `OpTrace`** of settled admission steps starting from a seed `(ζ₀, E₀, B₀)` (fresh `punitEnv`, or a modeled loaded base `E₀` with `m₀ : Env.Model.{0} E₀`):

- **Allowed steps in `OpTrace`:**
  1. **Arbitrary safe axioms** (including `sorryAx` and any unmodeled user axioms): checked by the kernel's `check_typed` (`Derives` certificate for type formation only — **NO `ClassicalAxiomOK` requirement on `OpTrace`**!).
  2. **Safe definitions and pre-erasure theorems / opaques:** carrying both the submitted type and the **pre-erasure submitted value `v`** together with the kernel's `check_typed` `Derives` certificates.
  3. **Safe quotients:** checked by `quotient::declare` (`Derives` + prerequisite certificates).
  4. **Safe ordinary and nested inductive blocks** (including mutual blocks): carrying the submitted/generated block data and the kernel's `inductive::check_block` `Derives` certificates (with **NO `SetSupported` / `NestedSupported₀` requirement outside `Keep`**!).
  5. **Flagged rows (`unsafe_` or `partial`) and physical-only steps:** installed via `InstallUninterpreted`, adding no logical entry to `E`.
- **Handling erased theorem proofs across serialized sections / snapshots:**
  - On a single typed-API prefix (or a pre-erasure NDJSON stream fed into `OpTrace`), every theorem/opaque retains its submitted value `v` and `Derives` certificate in `OpTrace`.
  - When an execution imports a serialized M4 section or loads a bootstrap snapshot whose theorem proofs were already erased to `Entry.opaque A`:
    - If `EvidencePlan` links the acquisition to an **earlier writer** in the same prefix, pre-erasure dependencies and `Derives` certificates are pulled from the writer's producing `OpTrace`.
    - If the acquisition is an **external leaf** (`RootPremises`), a kept erased opaque can be admitted into `E'` only when the leaf supplies producer evidence for that fragment — specifically, a `SourceWorld` + `ModeledPrefix` on the leaf's kept sub-environment (or a producer-certified pre-erasure dependency ledger backed by `RootPremises` showing `sorryAx ∉ deps(th)`). Without producer evidence, an externally erased opaque is not certifiable as `sorryAx`-free and stays outside `Keep`.

#### 4.2 Pre-erasure dependency closure and proving `WorldSubClosed`

Let `Keep : U32 → Bool` select a set of safe declarations/blocks in `OpTrace`, and set `S_drop n := !Keep n`. We require `Keep` to satisfy **`PreErasureClosed OpTrace Keep`**:

1. **Pre-erasure syntactic & `CRowEdge` closure:** for every safe step `b ∈ Keep`:
   - every constant and projection owner occurring (`CTermNames`) in `b`'s submitted type, pre-erasure submitted value (including `Theorem` and `Opaque` proofs before erasure), inductive/constructor types, and recursor rule RHSes lies in `Keep` (and is closed: `CTermFrees = False`);
   - every `CRowEdge W n m` (`Layered/Nbe/CTermNames.lean:35`: `ty`, safe `defVal`, `recRuleCtor`, `recRuleRhs`, `ctorInduct`, `recInduct`, `indCtor`, `indAll`) from any `n ∈ Keep` has `m ∈ Keep` (atomic mutual/inductive block closure);
   - every quotient prerequisite (`Eq`, `Quot`, `Quot.mk`) and every nested-inductive auxiliary container block lies in `Keep`.
2. **Unconditional `KnownClean` closure (`Layered/Check/Strengthen.lean:101-106`):**
   - `derives_strengthen_stage1` requires `KnownClean W₀ S_drop` unconditionally at every step. Therefore `Keep` must retain `Nat`, `Nat.zero`, `Nat.succ`, `Bool.true`, `Bool.false` whenever those slots are populated in `W.known` at any step of `Keep` (if a kept step runs *before* `Nat`/`Bool` are declared, those `W.known.*` slots are `none` and `KnownClean` holds vacuously).
   - Whenever any kept term contains a `.Str` literal (`CTermHasStr`), `Keep` must additionally retain all `StringKnownClean` slots (`String`, `String.ofList`, `Char`, `Char.ofNat`, `List`, `List.nil`, `List.cons`, `Strengthen.lean:109-116`).
3. **Authorized native arithmetic closure:** whenever a kept check uses native reduction on an authorized `Nat` operation `cname`, `cname ∈ Keep` (note that `W'.authorized = W.authorized` can remain identical to `W.authorized` as required by `WorldSubClosed.authorized_eq`: for any dropped `cname ∉ Keep`, `W'.decl cname = none`, so `W'.ClassIs cname .Definition` is false and `nativeSound` holds vacuously!).

**New lemma (`preErasureClosed_worldSubClosed` in `Layered/Check/FootprintClosure.lean`):**
`NdjsonDeps.ClosedB.reach` (`Layered/Check/NdjsonDeps.lean:847`) proves only `Declared inp n` (that every reachable constant is declared in `inp`), NOT membership in `Keep` or `WorldSubClosed`. `FootprintClosure.lean` therefore proves directly from `PreErasureClosed OpTrace Keep` that at every kept step `k`, setting `W' := { W with decl := fun n => if S_drop n then none else W.decl n }` satisfies **all twelve fields of `WorldSubClosed W' W S_drop`** (`Layered/Check/Strengthen.lean:740-756`): `node_eq`, `srcLevel_eq`, `level_eq`, `known_eq`, `natOp_eq`, `authorized_eq`, `decl_clean`, `decl_new`, `row_closed` (`CRowEdge`), `decl_ty_clean`, `decl_def_clean`, and `decl_rec_clean`, together with `KnownClean W' S_drop` and `CleanInputs W' S_drop (fun _ => False) f` for step `k`'s checking form `f`.

#### 4.3 Abstract `(World, certificate)` bridge factoring and syntactic pullback

To avoid coupling footprint restriction to Rust `parse.Input` invariants (`Inv`, `EnvOK`, `inp.root = false`, `nnested = 0`), each soundness bridge is factored into:

1. **Physical-to-certificate extraction** (from Rust `Input` at the full execution to an abstract `(W, g, certs)` bundle of `Derives` derivations and structural facts);
2. **Pure abstract-world soundness** taking ONLY `(W', g', K', L', WorldAgreesC W' g' K' L', certs')` — with zero `parse.Input`, `EnvOK`, or `Inv` arguments, covering ordinary definitions/axioms/opaques, quotients, and both ordinary (`nnested = 0`) and nested (`nnested ≠ 0`) inductive blocks — and returning `(E'.snoc e', B', EntryWF E' e', WorldAgreesC ...)`.

Two delicate points in the inductive step over `OpTrace` are discharged explicitly:

1. **Step's actual `(g', K')` (never `emptyGen`) and `WorldAgreesC`'s `DefeqR` fields:**
   At each step `k`, `WorldAgreesC W' g' K' L'` uses the step's **actual** restricted `GenContextC` `g'` (satisfying `GenKnownMatch W' g'`, never `emptyGen` which contradicts `knownMatch` once `W'.known` is populated) and the step's actual `DeclInputNames` predicate `K'`. The three `DefeqR`-bearing fields of `WorldAgreesC` (`Layered/Nbe/Motives.lean:890-955`) are **re-established directly in `E'`** (never pulled back from `E`):
   - `reservedBuiltins`: proved directly in `E'` when `Nat`, `Bool`, and `String` are admitted into `E'`, and weakened along `Env.Prefix.step` at later kept steps;
   - `nativeSound`: vacuous for any `cname ∉ Keep` (since `W'.decl cname = none` falsifies `W'.ClassIs cname .Definition`), and proved directly in `E'` for kept authorized `Nat` ops from the retained `Nat`/`Bool` blocks and definitions in `E'`;
   - `propProjMotiveOK`: proved directly in `E'` for each kept `Prop`-level single-constructor unindexed inductive from its `InductiveBlockWF` in `E'`.
2. **Syntactic pullback along `ι` (not `ExprDenotes` uniqueness!):**
   `ExprDenotes` uniqueness holds only up to `DefeqR`, not syntactically (`e = e'.mapHead ι.toHeadRen`). Instead, we prove an explicit **syntactic pullback / canonical reading theorem** (`ExprDenotes.pullback_clean` + `ExprDenotes.mapHead`):
   - Given a clean raw physical term `r` (every constant and projection owner in `r` lies in `Keep`), any canonical reading `e' : Expr ζ' ℓ n` of `r` in `(E', B')` satisfies `ExprDenotes E B ... r (e'.mapHead ι.toHeadRen)` **syntactically** (by structural induction on `ExprDenotes`, using `EnvSub.toEnvMap`, `B'.resolve n = B.resolve n` on `Keep`, `B'.support = B.support` on `Keep`, `B'.coord occ' ↦ B.coord occ` via `ι.toHeadRen`, and `TelescopeProjOK` transport along `ι`).
   - Conversely, if `r` has a fixed canonical reading `e` in `(E, B)` whose heads all lie in `Keep`, injectivity of `ι.toHeadRen` yields a unique `e'` with `e'.mapHead ι.toHeadRen = e` **syntactically** (and `e' = e` up to the head renaming). Thus every kept step establishes exact syntactic `e = e'.mapHead ι.toHeadRen` for `EnvSub.keep`!

#### 4.4 Stream-restriction induction

Maintaining across `OpTrace`:
- `EnvSub E' E ι` and `EnvWF E'`;
- **exact `Keep` coverage:** `∀ n occ rc, Keep n = true → B.resolve n = some occ → B.coord occ = some rc → ∃ occ' rc', B'.resolve n = some occ' ∧ B'.coord occ' = some rc' ∧ rc'.mapHead ι.toHeadRen = rc`, and conversely every entry of `E'` above its seed comes from a kept safe block;
- `WorldAgreesC W' g' K' L'` for the restricted world `W'`:

At step `k` of `OpTrace`:
- **Dropped (`b ∉ Keep`, including `sorryAx`, unmodeled axioms, flagged rows, and any theorem whose pre-erasure proof uses `sorryAx`):** if step `k` added an entry to `E`, extend `ι` by `SigsEmb.skip ι` and `EnvSub.skip`; keep `E'`, `EnvWF E'`, `B'`, and `WorldAgreesC` unchanged. If physical-only, keep everything unchanged.
- **Kept (`b ∈ Keep`, safe ordinary / quotient / inductive block):**
  1. Apply `preErasureClosed_worldSubClosed` to get `WorldSubClosed W' W S_drop`, `KnownClean W' S_drop`, and `CleanInputs`.
  2. Apply `Layered.Check.derives_strengthen_stage1` to step `k`'s `Derives W emptyCtx f` certificate(s) to obtain `Derives W' emptyCtx (maskForm W' S_drop (fun _ => False) f)`, and rewrite `maskForm` to `f` via the closed-clean identity lemma (`maskForm_eq_self_of_clean`).
  3. Feed `Derives W' emptyCtx f` and `WorldAgreesC W' g' K' L'` into the abstract-world soundness bridge to obtain `e' : Entry ζ' sig` with `EntryWF E' e'` (`InductiveBlockWF E' I'` for inductives), `EnvWF (E'.snoc e')`, syntactic `e = e'.mapHead ι.toHeadRen`, `EnvSub (E'.snoc e') (E.snoc e) (.keep ι)`, exact `Keep` coverage, and updated `WorldAgreesC`.

---

### 5. Set-theoretic model, headline footprint theorem, and arithmetic transfer

#### 5.1 Discharging `ModeledPrefix` along `E'` (only inside `Keep`!)

Starting from `m₀ : Env.Model.{0} E₀'` (`punitModel` for fresh runs, or the seed model for a modeled loaded base), every entry of `E'` above `E₀'` is discharged into `ModeledPrefix Entry.SetSupported ext m₀ pre' m'`:

1. **Non-axiom entry in `Keep` (`.def`, `.opaque`, `.quot`, `.inductive I'`):**
   - `.def`, `.opaque`, and `.quot` satisfy `Entry.SetSupported E' e'` trivially (`True`).
   - Ordinary inductives (`nnested = 0`) satisfy `I'.SetSmall E'` (`setSmall_of_ordinary` in `Layered/Check/InductiveEndToEnd.lean`).
   - Nested inductives (`nnested ≠ 0`) satisfy `I'.NestedSupported₀ E'` (explicitly `NestedSupported₀`, covering both positive-level nested blocks via `NestedSupported.toNestedSupported₀` and zero-valuation nested blocks via `Metalean/SetSemantics/Consistency/NestedZero.lean`).
2. **Retained safe axiom entry in `Keep` (`.axiom ty'`):**
   - Standard Lean prelude axioms (`Quot.sound`, `propext`, `Classical.choice`) and any provable axiom satisfy `ClassicalAxiomOK` at their declaring predecessor in `E'`, discharged by exact `TypeEq` matching against the retained `Eq`/`Quot`/`Iff`/`Nonempty` heads in `Keep` (`Metalean/SetSemantics/Consistency/Axioms.lean`).
   - Any additional user-chosen consistent axiom retained in `Keep` is discharged via the **predecessor-model fold** (`ModeledPrefix.ax`), supplying a validity witness `∀ ls, ∃ v, v ∈ m.atoms[![]]⟦ty'{ls}⟧` in the model `m` produced at that axiom's immediate predecessor in `E'`.

*(Trust base note: constructing `m'` via `Metalean.classical_model_exists_setSupported` / `ModeledPrefix` relies on Lean's three standard axioms `propext`, `Classical.choice`, `Quot.sound` plus Metalean's inaccessible-cardinal axiom **`Cardinal.exists_inaccessibles`** at `Metalean/SetTheory/Cardinal/Inaccessible.lean:40`.)*

#### 5.2 Non-vacuous headline footprint theorem

```lean
/-- **Dependency-Closure Footprint Relative Soundness, Consistency, and Transfer Theorem.**
Given an unfiltered operational execution `tr : OpTrace` from seed `(ζ₀, E₀, m₀)` producing
full world `(ζ, E, B)` (which may contain `sorryAx`, unmodeled axioms, unsafe/partial rows,
mutual blocks, and nested inductives outside `Keep`), let `Keep : U32 → Bool` be pre-erasure
dependency-closed (`PreErasureClosed tr Keep`), let `th` be a target safe declaration in `Keep`
with installed coordinate `rc_th` and type `T` (and pre-erasure body `v` if supplied), and assume
every retained non-axiom in `Keep` satisfies `Entry.SetSupported` (including `NestedSupported₀`
for nested inductives) and every retained safe axiom in `Keep` is discharged (by `ClassicalAxiomOK`
or a predecessor-model `ModeledPrefix.ax` witness).

Then there exist a restricted environment `E' : Env ζ'`, an order-preserving embedding
`ι : SigsEmb ζ' ζ`, a restricted binding table `B'`, and a set-theoretic model
`m' : Env.Model.{0} E'` such that:
1. `EnvSub E' E ι` and `EnvWF E'`;
2. **Exact `Keep` coverage (anti-vacuity):** every safe occurrence in `Keep` resolved in `B`
   lies in `B'` and maps under `ι.toHeadRen` to its exact role coordinate in `B` (and every
   entry of `E'` above `E₀` arises from `Keep`);
3. **Target retention & typing (anti-vacuity):** `th` has retained entry/head `rc_th'` in `B'`
   with `rc_th'.mapHead ι.toHeadRen = rc_th`, transported type `T'` with
   `T'.mapHead ι.toHeadRen = T`, closed typing `E'[.nil] ⊢ e_th' : T'` (and `E'[.nil] ⊢ v' : T'`
   with `v'.mapHead ι.toHeadRen = v` when pre-erasure body `v` was submitted), and semantic
   validity `∀ ls, m'.atoms[![]]⟦e_th'{ls}⟧ ∈ m'.atoms[![]]⟦T'{ls}⟧`;
4. **Consistency & public `False` exclusion:** `E'.Con`,
   `¬ ∃ e : Expr ζ' 0 0, E'[.nil] ⊢ e : Expr.falseTy`, and for every public `False` head
   `ηF : Head ζ' (.inductive False.sig)`, `¬ ∃ e : Expr ζ' 0 0, E'[.nil] ⊢ e : Expr.false ηF`;
5. **General semantic validity:** for every closed typing `E'[.nil] ⊢ e' : T'` and ground
   valuation `ls`, `m'.atoms[![]]⟦e'{ls}⟧ ∈ m'.atoms[![]]⟦T'{ls}⟧`;
6. **First-order arithmetic transfer:** for any `H : ArithHeads ζ'` with `H.Valid E'` and any
   closed `φ : ArithFormula H 0` with `φ.Sound m'.atoms`, if `E'[.nil] ⊢ e' : φ.toExpr` then
   `φ.holds ![]`. -/
theorem footprint_relative_soundness_and_consistency
    ... :
    ∃ (ζ' : Sigs) (E' : Env ζ') (ι : SigsEmb ζ' ζ)
      (B' : BindingTable E' pre') (m' : Env.Model.{0} E'),
      EnvSub E' E ι ∧
      EnvWF E' ∧
      -- (2) Exact Keep coverage in ι's image
      (∀ n occ rc, Keep n = true → B.resolve n = some occ → B.coord occ = some rc →
        ∃ occ' rc', B'.resolve n = some occ' ∧ B'.coord occ' = some rc' ∧
          rc'.mapHead ι.toHeadRen = rc) ∧
      -- (3) Target entry, transported type, typing, and semantic validity in E'
      (∃ (occ_th' : Occurrence) (rc_th' : RoleCoord ζ') (e_th' T' : Expr ζ' ℓ_th 0),
        B'.resolve th = some occ_th' ∧ B'.coord occ_th' = some rc_th' ∧
        rc_th'.mapHead ι.toHeadRen = rc_th ∧
        T'.mapHead ι.toHeadRen = T ∧
        (E'[.nil] ⊢ e_th' : T') ∧
        (∀ ls : Fin ℓ_th → Level 0, m'.atoms[![]]⟦e_th'{ls}⟧ ∈ m'.atoms[![]]⟦T'{ls}⟧)) ∧
      -- (4) Consistency and public False exclusion via False.not_inhabited
      E'.Con ∧
      (¬ ∃ e : Expr ζ' 0 0, E'[.nil] ⊢ e : Expr.falseTy) ∧
      (∀ ηF : Head ζ' (.inductive False.sig),
        ¬ ∃ e : Expr ζ' 0 0, E'[.nil] ⊢ e : Expr.false ηF) ∧
      -- (5) General closed semantic validity
      (∀ {ℓ : Nat} {e' T' : Expr ζ' ℓ 0}, E'[.nil] ⊢ e' : T' →
        ∀ ls : Fin ℓ → Level 0, m'.atoms[![]]⟦e'{ls}⟧ ∈ m'.atoms[![]]⟦T'{ls}⟧) ∧
      -- (6) Arithmetic transfer
      (∀ (H : ArithHeads ζ'), H.Valid E' →
        ∀ (φ : ArithFormula H 0), φ.Sound m'.atoms →
        (∃ e' : Expr ζ' 0 0, E'[.nil] ⊢ e' : φ.toExpr) → φ.holds ![])
```

**Proof structure:**
1. Construct `(ζ', E', ι, B', EnvSub E' E ι, EnvWF E')` with exact `Keep` coverage and target typing by induction on `OpTrace` using `preErasureClosed_worldSubClosed`, `Layered.Check.derives_strengthen_stage1`, abstract-world soundness bridges, and syntactic pullback along `ι` (§4.2–§4.4).
2. Thread `ModeledPrefix` along `E₀' ⟶ E'` using `Entry.SetSupported` (`SetSmall` / `NestedSupported₀`) on non-axioms and `ClassicalAxiomOK` or `ModeledPrefix.ax` on retained axioms (§5.1) to obtain `m' : Env.Model.{0} E'`.
3. Apply `Metalean.model_sound hE' m'` for `E'.Con`, `¬ ∃ e, E'[.nil] ⊢ e : Expr.falseTy`, and closed semantic validity (items 3, 4a, 5).
4. For every public `False` head `ηF : Head ζ' (.inductive False.sig)`, any closed `e : Expr.false ηF` yields `m'.atoms[![]]⟦e⟧ ∈ m'.atoms[![]]⟦Expr.false ηF⟧` by `Metalean.soundness`, directly contradicting `Metalean.False.not_inhabited m' ηF` (`Metalean/SetSemantics/Consistency/Builtin/False.lean:35`) — no eliminator motive construction is needed.
5. Apply `Metalean.arithmetic_transfer hE' m' hH φ hφ he` (`Metalean/SetSemantics/Consistency/Arithmetic.lean:357`) directly for item 6.

#### 5.3 Implementation decomposition for the footprint theorem

1. **General environment homomorphisms & thinning (`Layered/Check/SigsEmb.lean`):** `EnvMap`, `HeadRuleSet.MapsToHeadRen`, `DefeqR.mapHead` (for arbitrary signature-preserving `HeadRen`), plus order-preserving `SigsEmb`, `toHeadRen`, `toHeadRen_inj`, `EnvSub`, `EnvSub.toEnvMap`, and syntactic pullback `ExprDenotes.pullback_clean` / `ExprDenotes.mapHead`. (Shared with M4 artifact replay in Part I §4.2.)
2. **Pre-erasure closure (`Layered/Check/FootprintClosure.lean`):** unfiltered `OpTrace`, `PreErasureClosed tr Keep` (enforcing `CRowEdge`, pre-erasure values, unconditional `KnownClean`, conditional `StringKnownClean`, and atomic block/container closure), proving `preErasureClosed_worldSubClosed` (`WorldSubClosed W' W S_drop`) and `maskForm_eq_self_of_clean`.
3. **Abstract-world bridges & stream restriction (`Layered/Check/FootprintRestrict.lean`):** factor ordinary, quotient, and ordinary/nested inductive soundness bridges over abstract `(World, g, K, L, WorldAgreesC, Derives)` certificates; run the `OpTrace` induction applying `Layered.Check.derives_strengthen_stage1` at kept steps and `SigsEmb.skip` at dropped steps, re-establishing `WorldAgreesC`'s `reservedBuiltins`/`nativeSound`/`propProjMotiveOK` directly in `E'`, and proving exact `Keep` coverage and target typing.
4. **Footprint consistency & concrete `sorryAx` witness (`Layered/Check/FootprintConsistent.lean`):** assemble `ModeledPrefix` over `Keep` (`SetSmall`, `NestedSupported₀`, `ClassicalAxiomOK`, and custom `ModeledPrefix.ax`), prove `footprint_relative_soundness_and_consistency`, and exhibit a non-vacuous concrete witness over a trace containing `Bool`, `False`, `sorryAx : (α : Sort u) → Bool → α`, a poisoned theorem `bad : False := sorryAx.{0} False Bool.false`, and a `sorry`-free theorem `good : T := v`, proving `bad ∉ Keep`, `good ∈ Keep`, `E'[.nil] ⊢ good' : T'`, and `¬ ∃ e, E'[.nil] ⊢ e : Expr.false ηF`.
