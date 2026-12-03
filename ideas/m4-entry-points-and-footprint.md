# M4 Entry Points and the Dependency-Closure Footprint Theorem

This blueprint specifies two components of the `leap-kernel` soundness proof:

1. **M4 entry points** — the module-view, root-input, native-artifact, snapshot/freeze, inspection, limit, and memory-release operations that extend `KernelSound (Allowed 3)` to `KernelSound FullAlphabet` (`ideas/kernel-soundness/kernel-end-statement.md` §§1, 4, 6).
2. **The footprint / dependency-closure theorem** — the construction that connects a real library containing `sorryAx` (such as `Init.Prelude` and downstream packages) to `Metalean`'s set-theoretic relative soundness and consistency (`Metalean/SetSemantics/Consistency/RelativeSoundness.lean`) on any dependency-closed, axiom-restricted sub-environment `E'`.

All Rust paths are relative to `kernel/src/`, Lean refinement paths to `kernel/verification/refinement/`, and Metalean paths to `kernel/verification/metalean/Metalean/`.

---

## Part I. M4 Entry Points

### 1. Call alphabet and state extensions

M4 adds the `tier = 4` constructors of `Leap.EndStatement.Call` (`src/LeapRefinement/EndStatement/Syntax.lean`, `ideas/kernel-soundness/kernel-end-statement.md` §1.1):

| Group | Rust entry points | Role in `Call` / `HostState` |
| --- | --- | --- |
| **Root creation** | `Input::new_root` (`parse.rs`) | Creates a fresh settled input with `isRoot = true` for its entire lifetime. |
| **Module views & routing** | `Input::name_native_module`, `base_modules`, `base_owner`, `enter_module`, `enter_root_view`, `declaration_name`, `visible_constant`, `declared`, `display_name`, `repeated`, `view_generation`, `declaration_identity` (`parse/views.rs`) | Registers native module names and base ownership, opens/closes view scopes and partial-axiom masks, routes display names to structural keys (including copy minting and prefix relocation), and queries view metadata. |
| **Native module artifacts** | `Input::begin_module_artifact`, `rollback_module_artifact` (`artifact/mod.rs`); `commit_module_artifact`, `import_module_artifact` (`artifact/io.rs`) | Opens a two-checkpoint module scope, serializes and registers a committed module section, rolls back an open module, or replays an immutable section into a receiver. |
| **Snapshots & freeze/thaw** | `snapshot::{path, create, write, load, load_mapped, write_bootstrap, load_bootstrap_mapped, load_bootstrap_mapped_root, freeze, thaw, thaw_root}` (`snapshot.rs`) | Computes ABI-qualified paths, builds flat export bases via trusted ingestion, writes/loads flat and bootstrap images, and seals/restores immutable in-memory `Arc<Frozen>` bases. |
| **Inspections** | `Input::{get_decl, name_key, name_text, name_count, get_level, get_node, term_counts, count}` (`parse.rs`); `Input::fingerprint_of` (`declaration/identical.rs`) | Read-only physical queries over arenas, rows, counts, and 128-bit structural fingerprints. |
| **Limits** | `limits::with_limits` (`limits.rs`) | Projects enclosed calls with their actual thread-local heartbeat/depth/cancellation observations and restores the previous limits on exit. |
| **Memory release** | `Input::{release_checking_memory, take_large_checking_release}` (`parse.rs`) | Drops pooled checking stores and trims decoded image pages when ready and idle; reports and clears the large-release flag. |

`HostState` carries, per live input `i`, its permanent `isRoot : Bool` flag, its view/ownership/mask state (`views`), its checkpoint stack, its published/acquired immutable byte buffers and `Arc<Frozen>` values, and its file/rename I/O effects (`hostObs`). Every M1–M3 theorem lifts to the M4 state unchanged because `Allowed 3` produces no acquisitions, products, views, or `isRoot = true` inputs.

---

### 2. Module views, partial-axiom masks, and copy routing

#### 2.1 View-scoped `BindingTable` and `WorldAgreesC`

A logical cut `h` has a single logical environment `E : Env ζ`, role-coordinate map `B.coord`, and inductive-block decorations `B.indDecor`. Each captured `ReadScope s` at that cut determines a lookup scope `(B.resolve, B.support)` satisfying `BindingTableAt s B` (`ideas/kernel-soundness/kernel-end-statement.md` §2.1):

- **`B.resolve n = some o`** iff `n` denotes a structural key `k` whose physical row `o` is a member of `s` and structurally in scope at `s` (for submitted syntax: visibility of `slot(o)` in `s`'s import closure; for previously bound bodies: preservation of the introducing occurrence through the placement map). `resolve` never consults the current display-name winner.
- **`B.support k = some o`** iff `k ∈ fixedSpellings` (`synthetic::SPELLINGS`), `o` is an installed visible member of `s` with exact key `k`, the captured view route fixes `slot(o)` (`route(s, slot(o)) = slot(o)` — never a copy), and `stageAllowsBinding(s, o)` holds.
- **Partial-axiom mask.** Entering a view with `partial_axioms` replaces each masked partial definition in `env.decls` by its unsafe-axiom presentation (saving the original row in `views.partial_definitions`) and clears pooled checking stores (`clear_checking_stores`) and dependency caches (`clear_dependencies`). Because masked partial definitions have `unsafe_ = true` (and originally had `partial = true`), neither their unmasked nor masked presentation has a safe coordinate in `B.coord`. Closing the module checkpoint restores the saved partial definitions and clears checking stores again (`restore_partial_definitions`).

#### 2.2 Per-operation contracts

1. **`name_native_module(module, name)`:** requires `transaction_ready`, no active checkpoint (`transaction.is_none()`), `name ≠ ""`, and fresh `module`/`name` in `views.{modules, native_modules, native_indices}`. Records the bidirectional index/name mapping and frames `t`, `env`, `jobs`, `pending`, `H`, `Q`, and `M1InputCoupled`.
2. **`base_modules(modules)`:** requires `transaction_ready` and `views.closures.len() = 0`. Inserts the base module DAG in topological order (rolling back all inserted base modules on any error), sets `views.base = modules.len()`, and clears fingerprints. Frames `t`, `env`, `H`, `Q`, and `M1InputCoupled`.
3. **`base_owner(n, module)`:** requires `transaction_ready` and a valid base module ordinal `o < views.base`. Idempotent if `owner[n] = some o`; if `n` is an unowned declared row, records `owner[n] = o`, clears `dependencies`, and sets `context_reset = true`. Frames `t`, `env`, `H`, `Q`.
   - **Visibility closure premise for view restriction.** Reassigning base ownership does not alter `E` or the already-settled judgments at `H`. When a subsequent check runs inside a restricting view, `WorldAgreesC` over that view's visible rows requires the view's visibility closure to be closed under dependencies of any retained row used by the check — specifically, every constant, projection owner, literal head, and package sibling referenced by a visible row must remain visible in that view (this holds automatically for kernel-installed rows and replayed sections, and is an explicit premise on caller-supplied `base_owner` assignments).
4. **`enter_module(module, name, imports)`:** refuses when `self.root = true`. Otherwise forwards to `enter_module_view(module, name, imports, &[])`, which requires an active checkpoint, no currently entered module (`views.current = none`), agreement with any registered native module name, and valid direct imports without import clashes (`select_all`). On failure it restores `partial_definitions`, clears `views.current`, removes the module, and leaves `t`/`env`/`H`/`Q` unchanged. Does not flush; preserves `H`, `Q`, and `M1InputCoupled` with the new active `ReadScope`.
   - **Soundness note on failed inputs:** `enter_module` must guard on `transaction_ready` (as `enter_root_view` already does) so a poisoned input cannot open a module view before rollback.
5. **`enter_root_view(module, name, imports, partial_axioms)`:** requires `transaction_ready`, `self.root = true`, `native_module_name(module) = none`, and (when `partial_axioms` is non-empty) empty `jobs` and `pending`. Activates the module view and partial-axiom mask via `enter_module_view` and sets `self.root_view = Some(module)`. Does not flush; preserves `H`, `Q`, and `M1InputCoupled` under the masked view scope.
6. **`declaration_name(n)`:** returns a live name handle in `env.names`/`env.name_keys` without mutating `env.decls`, `H`, or `Q`:
   - returns an existing route in `views.local` if present;
   - else returns `n` itself when `n` is taken and visible, or is free with no proper prefix copied in the current view (and, on a root input, `n` is not one of the 141 protected spellings: `synthetic::SPELLINGS` plus artifact-fixed names);
   - else mints a fresh uninstalled copy name (relocating under the longest proper prefix copied in the current view so constructors of a copied inductive stay inside its namespace, appending `._leap_copy.k` when needed, while never prefix-relocating names already containing `_leap_copy`) and records the route in `views.local`.
   Because `declaration_name` only interns names and records scratch copy reservations (discarded on rollback if unused), it preserves `EnvOK`, `NameTablesOK`, `StoreOK`, `H`, `Q`, and `M1InputCoupled`.
7. **View inspections (`visible_constant`, `declared`, `display_name`, `repeated`, `view_generation`, `declaration_identity`):** pure observers (except `display_name`, which may intern the display counterpart name into `env.names`/`env.name_keys`, preserving `NameTablesOK` and all existing cells). None alters `env.decls`, `H`, or `Q`, and none certifies a pending job.

---

### 3. Root inputs

An input has `isRoot = true` iff it was created by `Input::new_root`, `snapshot::load_bootstrap_mapped_root`, or `snapshot::thaw_root`; no operation flips `isRoot`. The root-input contract comprises four invariants proved directly from the extracted guards:

1. **No publication.** `begin_module_artifact`, `commit_module_artifact`, `snapshot::write`, `snapshot::write_bootstrap`, and `snapshot::freeze` check `!self.root` (`ensure_publishes` / `ensure_quiescent`) before flushing, mutating state, or performing file I/O, returning `Err` with the input and host unchanged.
2. **View discipline.** `enter_module` is refused on a root input; `enter_root_view` is refused on a non-root input. `commit_checkpoint` refuses to close the checkpoint owning `self.root_view` before any flush (behaving like a wrong-token refusal).
3. **Protected spellings on `declare`.** On a root input, `declare` outside an active view (`views.current = none`), or a fresh `declare` whose submitted member key is the exact key of a protected spelling, returns `Err` before any installation or poisoning, leaving `H`, `Q`, and `transaction_failed` unchanged.
4. **Root-input `Quot` prerequisites.** On a non-root input, `quotient::declare` resolves `Eq`, `Quot`, and `Quot.mk` through `B.support` (exact uncopied keys). On a root input, the submitted key has the primitive's display name (possibly a copy) and each prerequisite resolves through the root's captured view routing (which may select a copy declared by the root). Because `Metalean`'s `EntryWF.quot` depends only on `(E₀.get ηEq).block = Eq.block` and permits multiple quotient entries over distinct `ηEq` heads, `quotient_declare_metalean_sound` generalizes directly by parameterizing `ηEq` and `ηQuot` over the view-routed safe occurrences rather than `B.support`.

---

### 4. Native module artifacts

#### 4.1 Lifecycle and checkpoint framing

- **`begin_module_artifact(module)`:** requires `!self.root`, checks `opens(ev)` (direct imports installed with matching hash and toolchain, `transaction_ready`, `!in_module`, registered native module name match, `!has_unowned_declarations`), then opens two nested checkpoints (`publication`, then `module`) and calls `enter_module_view`. Any failure after `publication` rolls back the opened checkpoint(s), leaving `H` at the first retained opening settlement (`drained(post)`).
- **`rollback_module_artifact(checkpoint)`:** rolls back `checkpoint.module` then `checkpoint.publication`, restoring the exact pre-`begin_module_artifact` cut and clearing post-mark copy reservations, without publishing any section.
- **`commit_module_artifact(checkpoint, module, provenance)`:** checks `owns_checkpoint(&checkpoint.module)` first (refusing without touching the stack on mismatch), then checks `module.toolchain == checkpoint.toolchain` and `artifact_commit_imports(module)` (rolling back both checkpoints on error). Next it takes `views.installed_blocks`, commits `checkpoint.module` (settling the module suffix and restoring any masked partial definitions), encodes the section `(section, rows, addresses) = encode(...)`, registers the section in `views.artifacts` / `bases`, and commits `checkpoint.publication`. On any error after `owns_checkpoint`, error cleanup rolls back `checkpoint.publication`. Once returned, `section` is an immutable `PublishedProduct` whose producing cut is the settled module cut and outlives any later ancestor rollback.

#### 4.2 Writer reconstruction and receiver replay (`ReplayEq`)

Every native artifact section `b` has a fixed binary format (`artifact/manifest.rs`, `artifact/arena.rs`, `artifact/decls.rs`):

- **Manifest:** magic, format version, `toolchain` digest, `Provenance` tag (`Source | StandIn | StockBootstrap`), module name, ordered direct import `(name, hash)` pairs, and section SHA/content digest.
- **Arenas & directory:** local name/level/node/meta tables, sparse dependency references into the import closure (qualified by owning module identity and row address), and display-name directory.
- **Ordered declaration blocks:** grouped by `Group` (`Ordinary`, `Partial`, `Inductive`, `BootstrapInductive`, `Quotient`), preserving block order, kinds, flags, signatures, transparent bodies, recursor rules, and retained identities (the writer rejects retained theorem-body identities, preserving erased `Opaque` rows with fingerprints).

The M4 proof splits cleanly into two theorems matching `ideas/kernel-soundness/kernel-end-statement.md` §4.1:

1. **Writer fidelity (`commit_module_artifact_sound`):** For a healthy `commit_module_artifact` at settled cut `h_w` with world `W_w = D[h_w]`, the emitted bytes `b` satisfy:
   - `decode(.section, b) = some r`,
   - `ExternalBytesEq b (writerSlice W_w)` where `writerSlice W_w` is the dependency-closed source slice consisting of the module's declared dependency closure plus the ordered delta `views.installed_blocks`,
   - every safe row in the delta realizes its encoded fields at its source predecessor in `writerSlice W_w`, and
   - every explicit and implicit dependency (constants, projection owners, literal support, quotient prerequisites, inductive family links) of the delta lies in the declared closure.
2. **Receiver replay (`import_module_artifact_sound`):** Given a receiver input at settled world `V = D[h]` and acquired section `b` whose `EvidencePlan` selects either an earlier writer node (supplying `writerSlice W_w` via writer fidelity) or an external leaf (supplying `S = roots[b]` via `RootPremises`), a successful `import_module_artifact` satisfies `ReplayEq D h b hh`:
   - `import_module_artifact` checks `opens(ev)` (digest, manifest prefix, toolchain, direct imports), checks sparse references lie in the import closure, checks destination keys are fresh and respect fixed-name relocation restrictions, checks closedness, universe arity/scope, row kinds/flags, literal support, and `validate_inductive_links` for `Group::Inductive`, and re-checks `Group::Partial` blocks via `mutual_definitions` under any active partial-axiom mask.
   - Define the receiver placement map `φ = receiverPlacementMap(b, replay V)` mapping each qualified source address in `S.dependencyAddresses ∪ S.localAddresses` to its installed receiver name handle (coalescing repeated references to the same qualified source address). Freshness of destination keys and injectivity of installed dependency bindings make `φ` injective.
   - Because `V` contains the installed direct and transitive imports with matching bindings (`SharedDependenciesAgree` on leaves; `Coherent` commuting dependency squares on earlier writers), `φ` induces an order-preserving `Sigs` embedding from `S`'s dependency slice into `V.E`, extending block-by-block to an `Env.Prefix V.E W.E` (`actualDeltaExtension`) by transporting each safe source `EntryWF` / `InductiveBlockWF` / `Quot` derivation along `φ` via `DefeqR.mapHead` (generalizing `DefeqR.map` from `Sigs.Prefix` to arbitrary order-preserving `HeadRen` embeddings — see Part II §3).
   - Flagged rows (`unsafe_` or `partial`, including rechecked `Group::Partial` blocks) add no logical entry to `E`, preserving `EnvOK` via `InstallUninterpreted` and matching the effective receiver mask.

---

### 5. Snapshots, bootstrap images, and in-memory `Frozen` bases

#### 5.1 Flat snapshots and bootstrap images

- **`snapshot::path(export)`:** pure path computation; frames all kernel state.
- **`snapshot::create(export)`:** reads a trusted flat export, ingests rows via `parse/trusted.rs` (`trusted_dependencies` walking safe rows with `check_dependencies` and uninterpreted rows with `check_uninterpreted_expr`, followed by `trusted_entry`), and writes the flat image via `write_image`. The trusted export file is an external acquisition leaf in `EvidencePlan`; under `RootPremises` (`ExternalBytesEq`, `EnvWF`, `CatalogueAndLedgerAtRoot`), `snapshot::create` produces an image satisfying `ExternalBytesEq` at the exact serialized projection.
- **`snapshot::write(input, export)` / `snapshot::write_bootstrap(input, dest, sections, toolchain)`:** require `!input.root` and `input.ensure_quiescent()` (unfailed, empty `jobs`, empty `pending`, no open clique; `write_bootstrap` additionally checks the ordered section registry and complete declaration ownership). Both borrow `input` immutably (leaving the caller's journal unchanged) and publish the serialized projection of `H ++ Q` at quiescence. Writer fidelity proves `decode(f, bytes) = some (encRows f W)` on the published destination rename.
- **`snapshot::load` / `load_mapped` / `load_bootstrap_mapped` / `load_bootstrap_mapped_root`:** start a fresh epoch (`HistoryCut.loaded b`) with `BaseEq D b hh` (`W.seedEnv = W.E`, `W.aboveSeed = .refl`, `exactPlacement(b, nodeSource(D, n), W, base)`).
  - `load` copies the image into heap storage; `load_mapped` and `load_bootstrap_mapped[_root]` retain an immutable `Backing` mapping whose decoded cells are governed by the immutable-backing host premise (`Live p`).
  - `load_bootstrap_mapped[_root]` additionally verifies the bootstrap registry against `(sections, toolchain)` and restores `views` ownership/artifact metadata; `load_bootstrap_mapped_root` sets `isRoot = true`.
  - When `EvidencePlan` links a load to an earlier `write` / `write_bootstrap` / `create` writer in the same prefix, `BaseEq` requires no external typing premise (only `ExternalBytesEq` of the writer's own leaves, if any); when the image comes from outside the prefix, `RootPremises` supplies the source world `roots[b]`.

#### 5.2 In-memory `freeze`, `thaw`, and `thaw_root`

`snapshot::{freeze, thaw, thaw_root}` (`snapshot.rs`) implement the same quiescent-projection transfer as `write_bootstrap` + `load_bootstrap_mapped[_root]` without binary encoding/decoding:

- **`freeze(input)`:** checks `ensure_quiescent()` (which refuses failed, non-idle, or root inputs), `!input.in_module()`, and that no arena/table is leased or held by a fork or checking family (`leased()`, `held()`, `seal_shared()`, `frozen_map()`, `freeze_tables()`). Every refusal occurs before sealing, returning `(err, input)` with the input's tables and rewind floor unchanged. On success it consumes `input`, seals its arenas (`nodes`, `meta`, `levels`, `names`, `name_keys`), clones its frozen maps (`level_map`, `name_map`, `name_intern`, `decls`) and `views` (`freeze_views`), optionally calls `renew_pages()` if `shared_page_bytes() > budget` (replacing page-cache buffers without changing any decoded cell value), and returns an immutable `Arc<Frozen>`.
- **`thaw(base, threads)` / `thaw_root(base, threads)`:** constructs a fresh `Input` sharing read-only `Base` handles to `base`'s sealed arenas, cloned maps, `count`, and thawed `views` (`thaw_root` sets `isRoot = true`). Because `Arc<Frozen>` is immutable and each thawed input writes only into its own delta layers above the sealed base, inputs thawed from the same `Arc<Frozen>` are mutually independent and satisfy `BaseEq` with the exact producing cut of `freeze` (identity placement map `φ = id`, zero codec obligation, no external leaf in `EvidencePlan`).

---

### 6. Inspections, `with_limits`, and memory release

- **Physical inspections (`get_decl`, `name_key`, `name_text`, `name_count`, `get_level`, `get_node`, `term_counts`, `count`, `fingerprint_of`):** take `&self`, leave `HostState`, `H`, `Q`, and all arenas unchanged, and return the exact captured arena/map cell, length, group count, or 128-bit structural fold (`declaration/identical.rs`). They emit no semantic claim about pending jobs.
- **`with_limits(heartbeats, max_rec_depth, cancel, f)`:** sets thread-local `LIMITS`, runs `f`, and restores prior limits via an RAII guard. In `ExecPinned`, enclosed kernel calls carry the active limit/cancellation observations; `check_declaration` runs `check_typed` with `Budget::beat` and returns `en.budget.finish(r)`. Heartbeat erasure is one-way: on `.Ok`, no heartbeat or cancellation fired, so the returned result is identical to the unbounded check's derivation and all `M1`–`M3` soundness proofs apply unchanged (already discharged by `Budget::beat` / `Budget::finish` framing in `Layered/Check/CheckTyped.lean`).
- **`release_checking_memory` / `take_large_checking_release`:**
  - `take_large_checking_release` reads and clears `self.large_checking_release`, framing every field used by `M1InputCoupled`.
  - `release_checking_memory` requires `transaction_ready`; when `jobs.isEmpty ∧ pending.isEmpty`, it clears pooled checking stores (`self.stores`, `self.checks`), trims decoded image page caches, and preserves `t.scope.nodes`, `t.u.levels`, `env.{names, name_keys, name_map, name_intern, decls}`, `views`, `H`, `Q`, and `M1InputCoupled` (an empty store pool trivially satisfies `StoreInv`).

---

### 7. Premises and proof order for M4

#### Explicit premises (zero hidden axioms)

1. **`RootPremises (unionLeaves J plans) roots`:** for each external leaf `b` not produced by an earlier writer in the prefix: `ExternalBytesEq b (roots b)`, `EnvWF (roots b).E`, `CatalogueAndLedgerAtRoot b (roots b)`, and `SharedDependenciesAgree roots`. Empty (`True`) whenever every acquisition has an earlier writer in the prefix.
2. **Host / storage laws in `ExtractionAndHostPremises`:**
   - immutable mapped `Backing` lifetime (bytes behind a live `flat::Image` do not mutate while any `Input` or `Arc<Frozen>` references them);
   - `Arc<Frozen>` immutability and `Base::share` / `renew_pages` cell-value preservation;
   - atomic rename / file-I/O observation coupling in `hostObs` for `snapshot::{create, write, write_bootstrap, load, load_mapped, load_bootstrap_mapped, load_bootstrap_mapped_root}`.
3. **Caller `base_owner` closure premise:** any caller-specified `base_owner` partition used to restrict visibility of a base snapshot preserves dependency closure of every retained visible row's references (not needed when base ownership comes from kernel-installed rows or a bootstrap image's section registry).

#### M4 proof order

1. **Pure framing & root guards:** inspections, `release_checking_memory`, `take_large_checking_release`, `Input::new_root`, publication refusal, and `declaration_name` / `name_native_module` / `base_modules` / `base_owner` framing over `M1InputCoupled`.
2. **Views & partial-axiom masks:** `BindingTableAt` transport under `enter_module` / `enter_root_view`, partial-axiom masking and restoration on commit/rollback, root-input `Quot` prerequisite routing, and `WorldAgreesC` under view visibility.
3. **`freeze` / `thaw` / `thaw_root`:** table-sealing preservation (`seal_shared`, `frozen_map`, `freeze_tables`, `renew_pages`) and `BaseEq` with identity placement.
4. **Native artifact writer & replay:** `begin_module_artifact` / `rollback_module_artifact` checkpoint framing, `commit_module_artifact` writer fidelity, `import_module_artifact` injective placement map `φ`, and `DefeqR.mapHead` transport across `ReplayEq`.
5. **Flat & bootstrap codecs:** `decode`/`encRows` round-trip for `snapshot::write` / `write_bootstrap` / `load` / `load_mapped` / `load_bootstrap_mapped[_root]`, and `snapshot::create` trusted ingestion under `RootPremises`.
6. **Assembly:** extend `EvidencePlan` (`defaultPlan` by least earlier matching writer index), prove `Coherent` and `FamilyOK` across the full M4 alphabet, and deduce `KernelSound FullAlphabet`.

---

## Part II. The Footprint / Dependency-Closure Theorem

### 1. Motivation and exact target

Real Lean libraries contain `sorryAx` (`Init.Prelude` declares the safe axiom `sorryAx : (α : Sort u) → Bool → α` alongside `Bool.false : Bool`). In any realized environment `E` containing both, the closed term `sorryAx.{0} Expr.falseTy Bool.false` has type `Expr.falseTy` in `E[.nil]`. Consequently:

- `E.Con` is **false**;
- `¬ ∃ e, E[.nil] ⊢ e : Expr.falseTy` is **false**;
- `Env.Model.{0} E` and `ModeledPrefix` at `E` are **uninhabited**.

Yet an individual theorem `th` (or an entire `sorry`-free module or project built atop `Init.Prelude` and `Mathlib`) does not depend on `sorryAx`. The goal of the footprint theorem is to extract a smaller, well-formed, dependency-closed sub-environment `E' : Env ζ'` embedded into `E : Env ζ` by an order-preserving signature embedding `ι : SigsEmb ζ' ζ` such that:

1. `E'` contains `th` and its entire pre-erasure transitive dependency closure;
2. `E'` omits `sorryAx` and every axiom outside the modeled classical set `{Quot.sound, propext, Classical.choice}` (plus any explicitly modeled axioms);
3. `EnvWF E'` holds genuinely in `Metalean` (without `sorryAx`);
4. Every entry of `E'` satisfies `StepOK Entry.SetSupported` (`Entry.SetSupported` on non-axioms, `ClassicalAxiomOK` on retained axioms);
5. Applying `Metalean.classical_model_exists_setSupported` and `Metalean.model_sound` (`Metalean/SetSemantics/Consistency/RelativeSoundness.lean`) yields:
   - `E'.Con`,
   - `¬ ∃ e : Expr ζ' 0 0, E'[.nil] ⊢ e : Expr.falseTy` (and non-inhabitability of any identified public `False` family in `E'`), and
   - for every retained closed declaration `e : T` in `E'` (including `th`), semantic validity `∀ ls, m'.atoms[![]]⟦e{ls}⟧ ∈ m'.atoms[![]]⟦T{ls}⟧` in `m' : Env.Model.{0} E'`, while the embedding `ι` identifies `E'.get η'` with the exact row installed at `E.get (ι η')` in the full library `E`.

---

### 2. Why naive `DefeqR` strengthening fails (and why checker-footprint strengthening succeeds)

It is tempting to try proving a purely syntactic metatheorem in `Metalean`: *"if `E[Γ] ⊢ e : T` and all constants occurring in `Γ, e, T` lie in a dependency-closed sub-environment `E' ⊆ E`, then `E'[Γ'] ⊢ e' : T'`."*

**That statement is FALSE when `E` is inconsistent.** Consider `E` containing `sorryAx` and `Bool.false`, and `E' = punitEnv` (which contains neither). The term `e := (fun _ : Expr.falseTy => PUnit.unit) (sorryAx.{0} Expr.falseTy Bool.false)` mentions `sorryAx`, so `e` itself is excluded; however, by β-reduction and `trans` inside `E`:

- Let `A := Expr.falseTy` and let `h : E[.nil] ⊢ sorryAx.{0} A Bool.false : A`.
- Using `A` (which mentions zero constants outside `E'`), any closed judgment whose proof in `E` uses `sorryAx` in an eliminated subterm (for example `Defeq.beta` on `(fun x : PUnit => ...) ((fun _ : False => PUnit.unit) h)`, or an `Opaque` theorem `th : False` whose erased proof used `sorryAx`, or a `Defeq.trans` passing through an intermediate term mentioning `sorryAx`) has a valid `DefeqR E` derivation whose *conclusion* contains zero occurrences of `sorryAx`, even though no derivation exists in `E'`!

Two consequences follow immediately:

1. **Pre-erasure closure is mandatory.** An `Entry.opaque A` in `Metalean` erases its proof term `v`. Reading dependencies only from `E` after erasure misses `sorryAx` whenever a theorem `th : False` was proved via `sorryAx` and installed as `Entry.opaque Expr.falseTy`. Dependency closure must therefore be computed **before proof erasure** — on the submitted/streamed declaration sequence (where every `Theorem` and `Opaque` carries its submitted value `v`) or on a section product whose erased external opaques carry explicit `RootPremises` evidence in a modeled root.
2. **Strengthening must act on the kernel's actual checking derivations (`Derives` / `WorldSubClosed`), not on arbitrary `DefeqR` derivations.** When `leap-kernel` checks a declaration `d` in `E`, every constant, definition unfolding, projection owner, literal constructor, quotient prerequisite, and inductive package consulted during the check lies in the check's dynamic `CFootprint` (`Layered/Nbe/Judgments.lean`, `Layered/Check/Strengthen.lean`). By `Strengthen.WorldSubClosed` (already mechanized for the entire NBE/checker judgment system!), if `S_drop : U32 → Bool` marks every dropped declaration (including `sorryAx` and all declarations depending on it) and no kept declaration's `CFootprint` touches `S_drop`, then **every single `Derives W Δ f` derivation produced by the kernel strengthens mechanically to `Derives W' Δ' f`** over the restricted world `W'` with `S_drop` removed!

---

### 3. Order-preserving signature embeddings and `EnvSub`

In `Metalean`, `Env.Prefix E₁ E₂` removes only a trailing suffix when read backwards, whereas omitting `sorryAx` (declared midway through `Init.Prelude`, before `Init.Core` and downstream libraries) removes entries from the *middle* of `E`. We therefore generalize `Sigs.Prefix` to an order-preserving signature embedding.

#### 3.1 Definitions

```lean
/-- Order-preserving signature embedding `ζ' ↪ ζ` (subset of entries preserving order and `Sig`). -/
inductive SigsEmb : Sigs → Sigs → Type where
  | nil  : SigsEmb .nil .nil
  | skip {ζ' ζ : Sigs} {sig : Sig} : SigsEmb ζ' ζ → SigsEmb ζ' (ζ.snoc sig)
  | keep {ζ' ζ : Sigs} {sig : Sig} : SigsEmb ζ' ζ → SigsEmb (ζ'.snoc sig) (ζ.snoc sig)
```

Every `ι : SigsEmb ζ' ζ` induces:
- a `HeadRen ζ' ζ` (`ι.toHeadRen : ∀ {sig}, Head ζ' sig → Head ζ sig`) mapping `.here ↦ .here` on `.keep` and shifting by `.there` on `.skip` and `.keep`;
- injectivity (`ι.toHeadRen_inj : ι.toHeadRen η₁ = ι.toHeadRen η₂ → η₁ = η₂`);
- functorial action on `Expr`, `Ctx`, `Inductive`, and `Entry` via existing `Expr.mapHead ι.toHeadRen` (with `Entry.mapHead` defined structurally over `Entry`).

```lean
/-- `E'` is the sub-environment of `E` selected by `ι : SigsEmb ζ' ζ`:
every kept entry of `E` is the exact `mapHead` image of the corresponding entry of `E'`. -/
inductive EnvSub : {ζ' ζ : Sigs} → Env ζ' → Env ζ → SigsEmb ζ' ζ → Prop where
  | nil : EnvSub .nil .nil .nil
  | skip {ζ' ζ sig} {E' : Env ζ'} {E : Env ζ} {e : Entry ζ sig} {ι : SigsEmb ζ' ζ} :
      EnvSub E' E ι → EnvSub E' (E.snoc e) (.skip ι)
  | keep {ζ' ζ sig} {E' : Env ζ'} {E : Env ζ} {e' : Entry ζ' sig} {e : Entry ζ sig}
      {ι : SigsEmb ζ' ζ} :
      EnvSub E' E ι → e = e'.mapHead ι.toHeadRen →
      EnvSub (E'.snoc e') (E.snoc e) (.keep ι)
```

#### 3.2 Forward transport (`DefeqR.mapHead`)

Every `EnvSub E' E ι` satisfies lookup naturality:
```lean
theorem EnvSub.get_mapHead (h : EnvSub E' E ι) (η : Head ζ' sig) :
    E.get (ι.toHeadRen η) = (E'.get η).mapHead ι.toHeadRen
```
Because `DefeqR.map` (`Metalean/Typing/Map.lean`) uses `pre : E₁.as ⟶ E₂.as` exclusively through `Env.get_map` and the functoriality of `Expr.map` (which equals `Expr.mapHead pre.sigs.toHeadRen`), the exact same induction proves forward transport along any `EnvSub E' E ι`:
```lean
theorem DefeqR.mapHead (h : EnvSub E' E ι) (hK : K'.MapsToHeadRen ι.toHeadRen K) :
    E'[Γ] ⊢[K'] e₁ ≡ e₂ : t →
    E[Γ.mapHead ι.toHeadRen] ⊢[K] e₁.mapHead ι.toHeadRen ≡ e₂.mapHead ι.toHeadRen : t.mapHead ι.toHeadRen
```
(This same `DefeqR.mapHead` lemma also powers M4 section replay in Part I §4.2 whenever writer and receiver dependency orders differ!)

---

### 4. Pre-erasure dependency closure and `WorldSubClosed` replay

Fix a finite settled declaration stream `T` (either an `M1EntryTrace` of typed API calls, an M5 `EntryTrace` including NDJSON `read`, or an M4 prefix whose leaves satisfy `RootPremises` with retained pre-erasure dependency sets) producing final physical state `(inp, rows)` and logical world `W = (ζ, E, B)`.

#### 4.1 Pre-erasure dependency graph

For each safe declaration block `b` introduced at step `k` of `T`, define its **direct pre-erasure dependency set** `DirectDeps(b) : Set U32` as the union of:

1. **Syntactic constants and projection owners** in all submitted signatures, submitted values (including `Theorem` and `Opaque` proofs *before* erasure), inductive family/constructor types, and supplied/generated recursor rules (`ConstIn` from `Layered/Check/ValidateAllDeps.lean` / `NdjsonDeps.lean`, covering both `.Const c _` and `.Proj owner _ _`);
2. **Implicit kernel support names** touched by the check:
   - `Nat`, `Nat.zero`, `Nat.succ` whenever a `.Nat` literal occurs;
   - `String`, `String.ofList`, `List`, `List.nil`, `List.cons`, `Char`, `Char.ofNat` whenever a `.Str` literal occurs;
   - `Bool`, `Bool.true`, `Bool.false` whenever native arithmetic reduction fires (or conservatively whenever any `Nat` literal / native-group head occurs);
   - `Eq`, `Quot`, `Quot.mk` for quotient steps;
   - all siblings of any inductive block whenever any former, constructor, or recursor of that block is referenced (atomic block closure);
   - all container inductive blocks referenced as nested auxiliary sorts (`auxSorts`);
3. **Evaluator unfolding footprint (`CFootprint`):** every name whose declaration or definition body is consulted by `Derives` during `check_typed`, `quotient::declare`, or `inductive::check_block` for block `b`.

**Key lemma (static syntactic closure bounds `CFootprint`):** By `NdjsonDeps.ClosedB.reach` (`Layered/Check/NdjsonDeps.lean`) and `ValidateAllDeps` (`Layered/Check/ValidateAllDeps.lean`), if a set of safe blocks `Keep` is closed under syntactic references (items 1–2) and contains the private `PUnit` seed, then every constant reachable through unfolding any transparent definition in `Keep`, every projection owner, and every literal/builtin support name consulted during `Derives` for any block `b ∈ Keep` already lies in `Keep`. Thus `S_drop := fun n => !Keep.contains n` satisfies `WorldSubClosed W_keep W_full S_drop` at every step `b ∈ Keep`!

*(For an external root/snapshot leaf containing already-erased `Entry.opaque` rows, `Keep` can include such a row only if the leaf's `RootPremises` supplies a `SourceWorld` on the kept fragment certifying that row's binding without unmodeled axioms — matching `ideas/kernel-soundness/kernel-end-statement.md` §7.)*

#### 4.2 Constructing `(ζ', E', ι, EnvSub E' E ι, EnvWF E')`

Let `Keep` be any pre-erasure dependency-closed set of safe blocks in `T` (containing all blocks reachable from a target set of declarations `Target`). We construct `(ζ', E', B', ι : SigsEmb ζ' ζ)` by induction on the stream `T`, maintaining the coupled invariant:

- `EnvSub E' E ι` and `EnvWF E'`;
- `B'` is the restriction of `B` to `Keep`, satisfying `B.resolve n = B'.resolve n` for all `n ∈ Keep` and `B.coord o = (B'.coord o).map (RoleCoord.mapHead ι.toHeadRen)`;
- `WorldAgreesC W' emptyGen (fun _ => False) L'` where `W'` is the restricted physical world obtained by dropping `S_drop` from `W.decl` (`W'.decl n = if S_drop n then none else W.decl n`).

At step `k` of `T`:

- **Case 1 (`b ∉ Keep`, including `sorryAx`, flagged rows, and any theorem whose proof uses `sorryAx`):**
  - If step `k` added a logical entry `e` to `E`, extend `ι` by `SigsEmb.skip ι` and `EnvSub.skip`; keep `E'`, `EnvWF E'`, `B'`, and `WorldAgreesC W' L'` unchanged!
  - If step `k` was physical-only (flagged row, duplicate, builder), keep `ι`, `E'`, and all invariants unchanged.
- **Case 2 (`b ∈ Keep`, safe ordinary / quotient / inductive block):**
  - Because `Keep` is pre-erasure dependency-closed, every input to step `k`'s Rust checking derivation is `Clean` with respect to `S_drop`, and `WorldSubClosed W' W S_drop` holds at step `k`'s predecessor.
  - Apply `Strengthen.derives_strengthen` (`Layered/Check/Strengthen.lean`) to step `k`'s `Derives W Δ f` certificate(s) to obtain the identical `Derives W' Δ' f` derivation directly over the restricted world `W'`.
  - Feed `Derives W' Δ' f` and `WorldAgreesC W' L'` into the existing soundness bridges (`check_typed_metalean_sound`, `quotient_declare_metalean_sound`, `inductive_generate_inner_to_metalean_rows`) to obtain:
    - the new entry `e' : Entry ζ' sig` with `EntryWF E' e'` (and `InductiveBlockWF E' I'` for inductives),
    - `EnvWF (E'.snoc e')`,
    - `e = e'.mapHead ι.toHeadRen` (by `ExprDenotes` uniqueness on `Clean` terms transported along `ι.toHeadRen`),
    - `EnvSub (E'.snoc e') (E.snoc e) (.keep ι)`, and
    - updated `WorldAgreesC` for the next step.

Notice what this achieves: **we never invert an arbitrary `DefeqR E` proof in the inconsistent environment `E`!** Instead, we replay the checker's own `Derives` witness inside the `sorryAx`-free restricted world `W'` via `Strengthen.lean`, which is strictly sound and already proved.

---

### 5. Realized-prelude `ModeledPrefix` and the Footprint Consistency Corollary

Let `E'` be the restricted sub-environment produced in §4.2 from a settled stream `T` (starting from `punitEnv`, or from a modeled seed `E₀'` with `m₀ : Env.Model.{0} E₀'`).

#### 5.1 Discharging `StepOK Entry.SetSupported` along `E'`

Every entry of `E'` above its seed falls into one of two cases:

1. **Non-axiom entry (`.def`, `.opaque`, `.quot`, `.inductive I'`):**
   - `.def`, `.opaque`, and `.quot` satisfy `Entry.SetSupported E' e` trivially (`True`).
   - An ordinary inductive block (`ι.nnested = 0`) satisfies `I'.SetSmall E'` (discharged by `setSmall_of_ordinary` in `Layered/Check/InductiveEndToEnd.lean`).
   - A nested inductive block (`ι.nnested ≠ 0`) satisfies `I'.NestedSupported₀ E'` (covering both positive-level and vanishing-level nested blocks via `Metalean/SetSemantics/Consistency/NestedModel.lean` and `NestedZero.lean`).
2. **Retained safe axiom entry (`.axiom ty'`):**
   - By `AxiomLedger`, every `.axiom` entry in `E'` corresponds bijectively to a retained safe `Declaration::Axiom` in `Keep` at its introducing cut.
   - For the standard Lean prelude axioms, identify each retained axiom by its exact type up to `TypeEq` at its declaring predecessor in `E'`:
     - `Quot.sound` → `ClassicalAxiomOK.quotSound ηeq ηquot heq hty` (using the `Eq` and `Quot` heads retained in `Keep` by dependency closure of `Quot.sound`'s type);
     - `propext` → `ClassicalAxiomOK.propext ηeq ηiff heq hiff hty` (using `Eq` and `Iff` retained in `Keep`);
     - `Classical.choice` → `ClassicalAxiomOK.choice ηne hne hty` (using `Nonempty` retained in `Keep`);
     - any provable axiom → `ClassicalAxiomOK.provable h`.
   - Any additional user-chosen consistent axiom outside `{Quot.sound, propext, Classical.choice}` may be discharged by a custom model validity witness `∀ ls, ∃ v, v ∈ m.atoms[![]]⟦ty'{ls}⟧` using `ModeledPrefix.ax` directly.

#### 5.2 Headline footprint theorem

```lean
/-- **Dependency-Closure Footprint Consistency and Relative Soundness Theorem.**
Given a settled execution producing world `(ζ, E, B)` (which may contain `sorryAx` or
unmodeled axioms outside `Keep`), let `Keep` be a pre-erasure dependency-closed subset
of its safe blocks whose retained non-axioms are `Entry.SetSupported` and whose retained
safe axioms satisfy `ClassicalAxiomOK` at their declaring predecessors.
Then there exist a restricted well-formed environment `E' : Env ζ'`, an order-preserving
embedding `ι : SigsEmb ζ' ζ`, and a set-theoretic model `m' : Env.Model.{0} E'` such that:
1. `EnvSub E' E ι` and `EnvWF E'` (every retained declaration in `E'` embeds identically
   into its installed entry in `E`);
2. `E'.Con` and `¬ ∃ e : Expr ζ' 0 0, E'[.nil] ⊢ e : Expr.falseTy`;
3. For every retained public `False` family `ηF` in `E'`,
   `¬ ∃ e : Expr ζ' 0 0, E'[.nil] ⊢ e : .ind ηF 0 ![] ![] ![]`;
4. For every retained closed declaration `e' : T'` in `E'` (including every retained
   theorem `th ∈ Keep`) and every ground level valuation `ls`,
   `m'.atoms[![]]⟦e'{ls}⟧ ∈ m'.atoms[![]]⟦T'{ls}⟧`. -/
theorem footprint_relative_soundness_and_consistency
    ... :
    ∃ (ζ' : Sigs) (E' : Env ζ') (ι : SigsEmb ζ' ζ) (m' : Env.Model.{0} E'),
      EnvSub E' E ι ∧
      EnvWF E' ∧
      E'.Con ∧
      (¬ ∃ e : Expr ζ' 0 0, E'[.nil] ⊢ e : Expr.falseTy) ∧
      (∀ (ηF : Head ζ' (.inductive False.sig)), (E'.get ηF).block = False.block →
        ¬ ∃ e : Expr ζ' 0 0, E'[.nil] ⊢ e : .ind ηF ⟨0, by decide⟩ ![] ![] ![]) ∧
      (∀ {ℓ : Nat} {e' T' : Expr ζ' ℓ 0}, E'[.nil] ⊢ e' : T' →
        ∀ ls : Fin ℓ → Level 0, m'.atoms[![]]⟦e'{ls}⟧ ∈ m'.atoms[![]]⟦T'{ls}⟧)
```

**Proof structure:**
1. Construct `(ζ', E', ι, EnvSub E' E ι, EnvWF E')` by stream induction using `Strengthen.derives_strengthen` (§4.2).
2. Assemble `Env.Prefix.ForallEnv (StepOK Entry.SetSupported) pre'` along `punitEnv ⟶ E'` (or `E₀' ⟶ E'` from a modeled seed) using `SetSupported` on non-axioms and `ClassicalAxiomOK` on retained axioms (§5.1).
3. Apply `Metalean.classical_model_exists_setSupported` to obtain `m' : Env.Model.{0} E'`.
4. Apply `Metalean.model_sound hE' m'` for `E'.Con`, `¬ ∃ e, E'[.nil] ⊢ e : Expr.falseTy`, and semantic validity of all closed typings in `E'`.
5. For any identified public `False` family `ηF` with `(E'.get ηF).block = False.block`, eliminate a hypothetical `e : .ind ηF 0 ![] ![] ![]` with constant motive `Expr.falseTy` at elimination level `0` and zero minors to derive `E'[.nil] ⊢ .recr ηF (.inl 0) ![] .zero ![] ![Expr.falseTy] ![] ![] e : Expr.falseTy`, contradicting (4).

#### 5.3 Implementation decomposition for the footprint theorem

1. **Signature embeddings (`Layered/Check/SigsEmb.lean`):** `SigsEmb`, `toHeadRen`, `toHeadRen_inj`, `Entry.mapHead`, `EnvSub`, `EnvSub.get_mapHead`, and `DefeqR.mapHead` (reusing `Metalean/Typing/Map.lean`'s induction without editing `Metalean`).
2. **Pre-erasure closure (`Layered/Check/FootprintClosure.lean`):** `PreErasureClosed Keep` on a declaration stream, proving `WorldSubClosed W' W (fun n => !Keep n)` from syntactic + implicit-support closure (reusing `ValidateAllDeps` / `NdjsonDeps.ClosedB.reach`).
3. **Stream restriction (`Layered/Check/FootprintRestrict.lean`):** induction over `M1EntryTrace` / `EntryTrace` applying `Strengthen.derives_strengthen` at kept steps and `SigsEmb.skip` at dropped steps to construct `(ζ', E', ι, EnvSub E' E ι, EnvWF E')`.
4. **Classical prelude witness & corollary (`Layered/Check/FootprintConsistent.lean`):** exact `TypeEq` matching of `Quot.sound`, `propext`, and `Classical.choice` to `ClassicalAxiomOK`, concluding `footprint_relative_soundness_and_consistency` and a concrete witness over an environment containing both `sorryAx` and a `sorry`-free theorem proving `¬ ∃ e, E'[.nil] ⊢ e : Expr.falseTy`.
