# Stateful layer: diagnosis, simplifications and route

Draft by the two standing reviewers. Rust references are to `kernel/src` at `f7b82d7bdb`, the commit the proof trunk is stamped at; Lean references are to the proof trunk at `4a07cef17c` (or `84f9fc8adc`, identical outside the `fixedSpellings` shrink) unless a branch is named. A claim is marked *read* (with file and line), *measured* (with the command) or *inferred*.

The stateful layer is the proof that every state reachable through the kernel's call sequences satisfies what the per-call results assume. The route is fixed: a new, clean Lean model of the kernel, written for this purpose, sits between the Rust and the theory. It covers the operations the kernel's callers use (declare, flush, query, checkpoint, rollback, and import later) and everything the Rust accepts. The Rust is shown to simulate it call by call, and the model is proved sound against the theory. The existing Lean value kernel is a quarry for pieces and constrains neither the model's shape nor its coverage. Speed-neutral or faster Rust simplifications are used where they make the simulation easier. Section 1 lists the obligations that appeared in the stateful layer during proof, each with the kernel state or behaviour that forces it, the three gaps found in the signed module statement, and the causes they share. Section 2 lists kernel simplifications at no cost in speed, each with the simulation clause it removes and what is measured. Section 3 designs the model, the simulation relation and the theorems, and gives the two candidate end-statement texts side by side. Section 4 is the plan per milestone.

## 0. Nothing found against the route

No reason was found that the route cannot work. Two findings shape the model and are stated where they apply: the model's checks are judgments and not an evaluator (3.2, with the evidence), and a call-level simulation still needs one clause for each Rust cache that survives a call (3.3).

## 1. Diagnosis

### 1.1 The state of an input

`parse::Input` has 46 fields (`parse.rs:219-292`, *read*). They fall into five classes.

| Class | Fields | What a later call assumes of them |
|---|---|---|
| Logical content | `t` (hash-consed terms and levels), `env` (rows, names, name keys, name map, intern table), `count`, `views`, `clique`, `string_package`, `root`, `root_view` | The rows are the accepted declarations, each closed over earlier rows; handles denote the same name, level or term for as long as they exist. |
| Reader index maps | `names`, `levels`, `exprs` | A file index denotes the handle it was given. |
| Job machinery | `threads`, `jobs`, `defer_submit`, `recording_deps`, `dep_graph`, `pending`, `pending_batch`, `large_checking_release`, `stores` | A queued job is checkable later against an environment that already holds later rows. |
| Caches of the logical content | `checks` (values, native verdicts, verdict key, generation), `base_verdicts`, `context`, `context_source`, `context_reset`, `generations`, `dependencies`, `dep_todo`, `level_param_ids`, `level_masks`, `param_mask_table`, `param_mask_ids`, `expr_param_ok`, `param_todo`, `param_marked`, `fingerprints` | Each entry is the value of a function of the logical content at the time it is read. |
| Transaction bookkeeping | `transaction`, `dependency_undo`, `transaction_failed` | A rollback restores the logical content of the checkpoint. |

Twenty of the 46 fields are caches or their scratch space. No cache is needed to say what the kernel accepts; each exists for speed.

Three facts about how these fields behave across calls decide most of what follows. All three are *read*.

- **A failed call poisons the input.** Every mutating entry point starts with `transaction_ready()` and wraps its result in `transaction_result` (`declaration.rs:224,244`; `parse.rs:542-544`, `675-677`, `1961-1963`; `parse/trusted.rs:17-19`; `parse/views.rs:532`, `572`, `596`, `618`, `628`; `artifact/mod.rs:203`). After any `Err` the flag is set (`parse/transaction.rs:486-491`) and every such entry point refuses (`:478-485`) until `rollback` clears it (`:594`). Only `rollback`, the arena builders (`str_name`, `num_name`, `level`, `node`, `parse.rs:465-485`), read-only inspections, view-naming queries and `take_large_checking_release` (`parse.rs:1873`) execute while poisoned; none of them runs a checker or reads a cache.
- **Rollback rebuilds the caches and keeps only prefixes and journals.** `rollback` (`parse/transaction.rs:565-596`) joins any pending workers (`:567`), clears `jobs`, drops `stores` and `checks` entirely and sets `context_reset` (`clear_checking_stores`, `:599-603`), freezes and rewinds `t` to the checkpoint's counts, forgets the fingerprints, rewinds names and name keys and rolls back the journaled maps (`env.rs:252-268`), rolls back the three index maps, undoes the dependency marks, clears `expr_param_ok` and `level_masks`, and restores `count`, `string_package` and the views. What it reads of the failed state is: any pending batch to join, the arenas up to the checkpoint's counts, the journals of the maps, the undo list, and `base_verdicts`.
- **The value store of an inductive or quotient check does not outlive its package.** `finish_package` resets `checks` to a store with no values and no generation, keeping the verdict map and its key, on both outcomes (`parse.rs:991-996`, `nbe.rs:664-666`). Between calls `checks` is therefore a verdict map and nothing else. Worker stores (`stores`) do keep values from batch to batch.

### 1.2 The inductive line and the block records

Sources: the handoff notes of the inductive worker and the native-arithmetic worker, and the reviews of the items as they came. "Kind" is one of: *intra-call* (state that exists only between the entry and return of one call), *cross-call* (state a later call reads), *statement* (forced by what the end statement asks, not by kernel state).

| Obligation or change | What forces it | Kind |
|---|---|---|
| The four checker frames restated with entry facts (`ComputationRulesFrame`, `OriginalCtorsFrame`, `OccurrencesFrame`, `RestoredFrame`; `Check/GenerateNested.lean:171-260` and `Check/GenerateInnerBasics.lean:108-123` on `checker-frames`) | Each of these runs selects its store with `package_store` (`parse.rs:1936-1944`), which keeps the input store's values unless its generation differs from the context's (`nbe.rs:708-715`). So "a well-formed store in, a well-formed store out" is false without facts about the store that came in. | intra-call |
| The two-branch store fact, the generation bound and the key equation in those frames | `for_context` keeps values on generation `None` as well as on an equal generation (`nbe.rs:709`); a capture can create a context of generation `generations + 1` (`parse/views.rs:813-814`); a kept verdict map is valid only under an equal key (`nbe.rs:678-683`). | intra-call |
| `CacheTracked` in place of the clean-cache facts, and the relaxed output equation | Inside a block, a row inserted at a spelling bumps `synthetic_installs` (`env.rs:667`, `:721`), so the cached context's source key is stale at the next checker run, and `Input::context` then writes `context`, `context_source`, `context_reset` and `generations` (`parse/views.rs:805-820`). | intra-call |
| `GenerateNestedOK`, `GenerateNestedLit`, `GenerateNestedFlags`, `NestedAddTypedPhys`, and the five frames named as antecedents | `check_block` inserts the block's rows in stages inside `generate_nested` (`inductive.rs:743-744`, `3069-3119`), with a checker run between stages, auxiliary declarations saved and restored on the nested route (`:3095`, `env.rs:717-721`), and validation last (`:762`). Every fact a later stage needs about an earlier stage's rows is an obligation about a half-built environment. | intra-call |
| `GenerateNestedFrame` on every outcome, and the checker frames on refused runs | The session invariant was required of a failed input in full, so a refused block had to leave a well-formed store, receipts and environment. | intra-call, and avoidable: see 1.5 |
| Finding C (a refused unsafe block with a reserved member breaks `EnvOK.reservedSafe` part-way) and the front refusal in the kernel | Same cause: the environment invariant was required at a point of a run that is going to be refused. | intra-call, and avoidable |
| `M1InputFacts` (cached context, closed declarations, unpacked name map, base receipts, dependency closure, literal admission, queued jobs) | Seven facts about caches and queues that every input step must keep and no invariant carried. | cross-call |
| `HolderOK` for `checks` and for `base_verdicts`; `NativeAt` and `hNatStep` | The verdict map survives across packages and, for the base, for the input's life (`parse.rs:247-250`). A verdict is used without re-checking the schema, so the invariant must give, for every positive entry, the fact the schema check established, and the theory needs the equation that fact implies in the world of the cut. | cross-call |
| `ready_live` | The physical world of a synchronous declare must be coupled to the theory world of the cut before it. Only the queued job's readiness had a producer. | cross-call |
| `BlockRecordFacts.rows` (`ExactFreshRows`), `.cut` (`CutWF`, `RowsClosed`), `.arm` (`BlockArm`) | The end statement describes what an accepted block installs row by row, in canonical order, with exact kinds, identities and flags (`EndStatement/Realizes.lean:260-385`). | statement |
| `TermNamesIn` | `ExactFreshRows` compares a submitted type read in the pre-call name keys with the installed type read in the post-call keys. That needs every name handle in a stored term to be interned, which the public builders assert (`parse.rs:473-485`) and no invariant recorded. | cross-call |
| `nameKeyDenotes_inj`, reflexivity of `ExprTreeEq`, `installed_absent` | Consequences of describing rows through captured arenas before and after the call. | statement |
| The three `ordered_ctors` conjuncts, `IndFromBlock` and `CtorFromBlock` carried into the nested premise | `add_typed` builds `inds` and `ctors` from the block and passes them through `block_header` and `check_block`; theorems stated at the inner functions lose the tie to the block unless it is carried. | intra-call |

### 1.3 The session line

Sources: W4's handoff note, `Layered/Session/Reach.lean`, `Core.lean`, `JobReady.lean`, `Rollback.lean`, `Layered/Check/StorePool.lean`, and `Session/discharge.md` on `origin/session-m1` (`faf40eb458`), checked against `kernel/src` at `f7b82d7bdb` (all *read*).

| Obligation or change | What forces it | Kind |
|---|---|---|
| Delta B (`DispatchResults`, `77af49b907`) and Delta B2 (`InputReady.returned` split out of `DispatchResults`, `StorePoolEntryOK.extend`, `Reach.lean:347-353, 436-437`) | `Input::install` automatically dispatches a background worker batch once `!defer_submit && jobs.len() >= BATCH` (`parse.rs:1210-1212`, `BATCH = 32768` at `:2143`). Workers run against `PendingBatch` (`parse.rs:237-240, 2017-2064`) while later `declare` calls grow `t`, `env` and `jobs`; at `settle_batch` (`parse.rs:1805-1842`), each worker returns a `Store` pushed back into `inp.stores` (`:1817-1819`). Eligibility of those returned stores must track the *current* input across intervening calls (`InputReady.returned`), while the per-job certificates stay at the dispatch snapshot (`DispatchResults`). | cross-call |
| Delta B4 (worker validation recorded in `DispatchResults`, `JobValidated.lean`, `Reach.lean:353`) and `validate_worker_signature` rewind (`parse.rs:2737-2752`, `session-refinement.md:717-722`) | Safe constants defer `builtins::validate` to the worker thread (`check_validated`, `parse.rs:2747-2752`), where it runs against `batch.env` with a local `t.checkpoint()` / `t.rewind` (`:2738-2742`). Because validation does not run at `declare`, `ConstNameOK` is not known until join and requires recording `builtins::validate` in `DispatchResults` (Delta B3 had assumed workers do not validate and was withdrawn). | cross-call (deferred validation) |
| Delta B5 (`JobOf.tree`, `Reach.lean:290-295`) | Checking a queued constant job is deferred from `declare` to `flush`, after later calls grow `inp.t`. Because `Terms.scope.nodes` does not enforce child index `<` parent index (`term.rs:186-190`), `TermClosed inp.t` at a later input does not imply that a job's term subtrees lie in `q.captured.preArenas`; `JobOf` must carry `Below` closure in `preArenas` separately. | cross-call + statement |
| Delta B6 (`BatchReach.entry` keeping `Q₀ <+: Q`, `CutReach H Q₀ b.pre`, `PhysicalCatalogueEq`, `Reach.lean:362-372`) | While a background batch is in flight in `pending_batch`/`pending`, later `declare` calls append to `Q` and `inp.env.decls`. At join (`settle_batch`), `JobOf.ready` must be constructed at the *dispatch-time* cut `H ++ Q₀` and snapshot `b.pb.env`, not the current input's `H ++ Q` and `inp.env`. | cross-call |
| Readiness facts for queued jobs (`Ready`, `JobOf.ready`, `RowsClosed`, `footIn_of_closed`, `Reach.lean:159-204`, `JobReady.lean:125`) | `Input::install` eagerly inserts unverified safe constants into `inp.env.decls` (`parse.rs:1208`) before their typing jobs run. A worker's snapshot `batch.env` therefore contains later queued declarations beyond job `i`'s predecessor cut; `RowsClosed` + `JobOf.dependencies` + `Ready.footIn` are needed to prove the check never reaches those later rows. | cross-call |
| Generation context of a cut (`cutGen`, `JobReady.lean:56-125`; `JobOf.spell`, `JobOf.known`, `Reach.lean:286, 303-307`) | `synthetic::Context` resolves only the 25 `synthetic::SPELLINGS` (`synthetic.rs:16-33, 99-107`), while `WorldAgreesC` took `GenContextC` over `fixedSpellings` (originally 120 names, now shrunk to the same 25 at `4a07cef17c`). `cutGen` constructs a ghost `GenContextC` from the predecessor cut and proves two-way agreement with `s.job.context` via `JobOf.spell` and `JobOf.known`. | statement + cross-call |
| `ready_live` (owed by W4 to W1; `session-refinement.md:611-613`) | Synchronous checks (`inductive::check_block` at `inductive.rs:719, 1165` using `input.context()`, which does *not* call `flush()` first, `declaration.rs:293-296`; and queries at `parse/query.rs:56-78` using `Context::LIVE`) enter `agrees_of_ready` at the current input's `env` and `t`. `JobOf.ready` covered only queued jobs; an analogous `Ready` producer at the live input was owed. | cross-call |
| `CachedContextOK`, `gens`, `gensCached` (`Reach.lean:394-400, 418-420`) | `Input::context` (`parse/views.rs:805-820`) lazily caches `Arc<synthetic::Context>` keyed by `(env.synthetic_installs, views.current, views.generation)` plus `context_reset`, bumping `generations` only when spellings change or `context_reset` is set (`parse.rs:253-259`). Between calls `inp.context` can be stale, forcing conditional spelling agreement and generation-uniqueness invariants across queued jobs, pending batches, and `inp.context`. | cross-call |
| `StorePoolEntryOK`, `PoolEligible`, `checks`, `baseHolder` (`StorePool.lean`, `Reach.lean:426-442`) | Worker `Store`s in `inp.stores` reuse NbE value/type/defeq caches across jobs and batches whenever `store.generation == Some(ctx.generation)` (`nbe.rs:708-715`) and reuse `Store.native` verdicts across generations whenever `store.verdict_known == ctx.known()` (`nbe.rs:678-683`). `inp.checks` persists native verdicts across packages (`parse.rs:991-995`) and `base_verdicts` seeds stores for the input's life (`parse.rs:250, 1896, 1938-1942`). | cross-call |
| Rollback, open frames, undo journals, and poisoned-input join (`FrameReach`, `EnvJournaled`, `TermsPrefix`, `DepUndoOK`, `FinishReady`, `PoisonedPost`, `Reach.lean:215-254, 445-462`, `Rollback.lean`) | `checkpoint` (`parse/transaction.rs:495-520`) opens undo journals in `env`, `names`/`levels`/`exprs`, `views`, and records `t.checkpoint()`, `dependencies.len()`, `dependency_undo.len()`, `string_package`. `rollback` (`parse/transaction.rs:565-596`) runs even when `transaction_failed = true`: it first joins any in-flight batch (`let _ = self.finish()`, `:567`, forcing `FinishReady` on poisoned inputs), clears `jobs`/`stores`/`checks`, sets `context_reset`, freezes and rewinds `t`, forgets `fingerprints`, rolls back `env`/index maps/`views`, and replays `dependency_undo` (`:579-585`, forcing `DepUndoOK`). | cross-call |
| `ViewsIdle` (`Core.lean:64-81`, `discharge.md:12, 16, 23`) | `Input` carries module-view maps and undo journals (`root`, `views.{current, local, minted, copies, copy_of, owners, partial_definitions}`, `parse.rs:283, 289-291`) even on view-free sessions, and `declare`/`checkpoint`/`commit`/`rollback`/`display_name`/`declaration_name` branch on them. | cross-call |
| `InputCore` bookkeeping (`NameKeysOK.spelling`, `PartialShape`, `FingerprintsValidFor`, `InputUnpacked`, `checking_cache`, `Core.lean:24-157`) | `env.name_map` maps display `Arc<str>` to the first-interned slot (`env.rs:514-516`) used by `synthetic::resolve`; `env.checking_cache` (`env.rs:145, 357, 630`) accelerates lookups on snapshots and is cleared on writes; `inp.fingerprints` (`parse.rs:285, 1185`) caches theorem hashes until rollback (`parse/transaction.rs:574`); `InputUnpacked` tracks `storage::Map` flat/local overlay. | cross-call |
| Cold re-check on failed reordered batch (`parse.rs:1835, 1850-1869`, `FlushErr.lean`) | When a reordered parallel batch fails at `err_idx > 0`, `settle_batch` runs `recheck` on a fresh fork of `t` with a pooled store before returning `Err` and poisoning the input (`parse.rs:1835, 1850-1869`), so `FlushErr` must show `recheck` and `err.import(&mut self.t)` (`:1844`) preserve `TermsPrefix`, `EnvJournaled`, and `InputCore`. | intra-call (failure path) |

### 1.4 The gaps in the signed module statement

Source: W2's audit of the signed batch 2b module statement (`84f9fc8adc`, `EndStatement/ModuleExact.lean`, `EndStatement/ModuleSelection.lean`, `theory/ModuleTheory/Invariant.lean`) against `kernel/src/artifact/{arena.rs,mod.rs}` at `f7b82d7bdb` (all *read*). All three are *statement* artefacts: they are omissions in the Lean formalization of `module-interface.md`, not missing invariants of the Rust kernel.

| Gap | What forces it (and concrete failure) | Kind |
|---|---|---|
| **Finding A:** Imported `.name`/`.level`/`.term` wire references (`w.slot ≠ SELF_SLOT`) are unconstrained by `EncodesSection` and `RootPremises` (`ModuleExact.lean:112-138`, `ModuleSelection.lean:119-138, 199-246`) | On import, `artifact::arena::resolve` and `read_level` (`artifact/arena.rs:405-440, 455`) resolve non-`SELF_SLOT` name, level and term wire refs directly out of `imported[w.slot]` (the sparse referenced sections in `artifact/mod.rs:428-435, 500-518`). `EncodesSection` (`ModuleExact.lean:119-124`) constrains `S.cells` only at `sid`'s own `SELF_SLOT` tables, while `DependencyRealization` (`ModuleSelection.lean:119-138`) and `AgreesAt` (`:199-212`) constrain only `.decl` addresses (`depDomain`, `atRow`). Swapping `S.slot ⟨D, .term, 7⟩` and `⟨D, .term, 8⟩` in a leaf's source `S` preserves all five fields of `RootPremises` (`:238-246`) while falsifying `RowPlaced` / `ReplayEq`. | statement |
| **Finding B:** `DependencyRealization` and `LeafPrefixesOK` omit `Inv` / `CutWF` / freshness clauses required to insert an external leaf's cuts into `s'.D` (`ModuleSelection.lean:76-86, 119-138`, `ModuleTheory/Invariant.lean:181, 202-214`) | `DependencyRealization` gives `StepR` on `items` but omits `EnvWF`, `CatOKM`, `CutSemM`, `PrefixLedgerEq` and `QuotUniqueAt` at intermediate dependency prefixes `items.take j` (which `LeafPrefixesOK` carries for `S.sourcePrefix j`). Neither structure supplies `CutWF C`, `C.qualifiedReplay b = true` (needed by `ItemStep` at `Invariant.lean:181` to take `StepR` rather than `ReplayStepT`), `RecursorCtorInj` on `SectionSource` rows, or disjointness of the leaf's virtual epoch/placements from `t₀` and `s.D` (needed for `OrgInj`). | statement |
| **Finding C:** `S.slot` is not required to be injective on used wire addresses (`ModuleExact.lean:115-118, 131` vs `module-interface.md:278-280`) | `EncodesSection` binds `boundAddress` injectivity only on local declaration slots (`:131`) and does not require `S.slot` to be injective on used wire addresses (or equal receiver resolution when two distinct wire refs share a source slot). Without it, `resolveWire` need not factor through a single `ρ : Reloc`. | statement |

### 1.5 What the rows have in common

Joint reading across 1.2, 1.3 and 1.4: six causes account for every row.

1. **The invariant was demanded of failed inputs, and physical arena preservation was coupled to semantic soundness.** The kernel's contract after a failure is rollback or discard, and rollback rebuilds every cache and keeps only prefixes and journals (1.1). Non-mutating public calls (`str_name`, `num_name`, `level`, `node` at `parse.rs:465-485`; `inspect` calls; `display_name`/`declaration_name`; `take_large_checking_release`) do not check `transaction_ready()`, and `rollback` calls `self.finish()` (`parse/transaction.rs:567`). So a failed input needs only a **minimal physical core**: physical arena well-formedness (`StoreOK`/`LevelArenaWF`/`InstOK`) and `TermsPrefix`, `EnvRows`, `InputUnpacked`, `NameKeysOK`, `ViewsIdle`, `EnvJournaled`, `DepUndoOK`, `FinishReady`, and `base_verdicts` `HolderOK` — confirmed by `Session/Rollback.lean:161-205` (*read*). `scope_backend.rs:540-569` (*read*) confirms `rewind` releases all term-store caches, and `verified_level_store.rs:26-61` and `scope_backend.rs:474-480` (*read*) confirm that `Terms::level` and `Terms::node` validate child/level bounds before pushing and preserve arena well-formedness and prefixes for *any* arguments, with zero dependence on `EnvOK` or `StoreInv`. Crucially, **no later call on a failed input ever reads `EnvOK` (including `EnvOK.reservedSafe`), `StoreInv` on `checks` or `stores`, `CachedContextOK`, `HolderOK` on `checks`, or `LiteralAdmission`**. Every "on every outcome" checker frame, finding C and C8 arose because `TermsGrow` for `Engine` was proved only as a byproduct of `EnginePost` (which takes `EnvOK` and `StoreInv`), rather than a pure physical `Engine` frame lemma. Failures recovered *inside* a call (cold `recheck` at `parse.rs:1835, 1850-1869`, identical-redeclaration probe, `with_saved_decls` at `inductive.rs:3095`) are handled locally in 3.4.
2. **Cross-call asynchronous batching inside `declare` multiplied the session state.** Auto-submitting a background worker batch inside `Input::install` (`parse.rs:1210-1212`, `BATCH = 32768` at `:2143`) is the sole reason a pending batch can exist *between* public calls. That one 3-line branch forced Deltas B, B2, B4 and B6, `BatchReach`, `DispatchResults`, `InputReady.returned`, `PoolEligible.batch`, `StorePoolEntryOK.extend`, and `FinishReady` on poisoned inputs — while whole-stream NDJSON ingestion already disables it via `defer_submit = true` (`parse.rs:228-231`).
3. **Caches were handled one by one as they were met.** Twenty fields of `Input` cache a function of the logical content. Each needs the same two things: every write stores the function's value, and every operation either keeps it or invalidates the entry. Discovering them piecemeal (`checks`, `stores`, `Store.generation`, `verdict_known`, `context_source`/`context_reset`, `dependencies`/`dependency_undo`, `checking_cache`, `fingerprints`) repeatedly reopened the invariant. A complete field-by-operation inventory fixes the invariant once.
4. **Intermediate states of one call were given named, global obligations.** Most of 1.2 is about half-built environments inside `check_block` / `generate_nested`. These states are invisible outside `declare`; they caused churn because their frames were stated on every outcome (point 1) and over global `Input` cache fields like `context_source`/`generations` (point 3).
5. **The end statement describes history physically and through redundant layers.** Records carry captured arenas (`preArenas`/`postArenas`) and `SessionReach` is indexed over full prefixes `p : RustPrefix` alongside a separate 43-field `PhysicalObligations` / `SemanticObligations` / `C` / `M` interface. That produced `TermNamesIn`, Delta B5 (`JobOf.tree`), `FrameOK.append`, and repeated arena-transport lemmas.
6. **Module statement gaps (1.4) are isolated formalization omissions, not kernel-state churn.** Findings A–C stem from transcribing `EncodesSection`, `DependencyRealization` and `LeafPrefixesOK` in `EndStatement/` without imported `.name`/`.level`/`.term` table constraints, intermediate dependency-prefix `Inv` fields, and `S.slot` injectivity.

## 2. Rust simplifications

Every candidate below is subject to Gregor's hard constraint: **zero trade-off against speed**, verified by same-VM A/B measurement before landing (`--profile measure`, at least two alternating rounds `base, cand, base, cand`, measuring 8-core instruction span, wall time and peak anonymous RAM on CompPoly, CompStark, Mathlib and NDJSON export checking, plus the full kernel test suite, Verus, regress diff and image-byte diff). Each candidate names the exact `Rep` clause or field-table cell (Section 3.3 / Milestone 2) it removes.

### Proposed candidates (speed-neutral or faster)

| ID | Rust change (`f7b82d7bdb`, *read*) | `Rep` clause / field-table cell removed | Speed hypothesis | What Nat measures |
|---|---|---|---|---|
| **S1** | Remove automatic `submit` at `BATCH` from `Input::install` (`parse.rs:1210-1212, 2143`; `BATCH = 32768`), keeping parallel worker checking (`submit_jobs`, work-stealing, LIFO reordering, pooled `Store`s) intact inside `Input::flush` (`parse.rs:1960-1964`). Whole-stream NDJSON already sets `defer_submit = true` (`:228-231`). | **Deletes the entire in-flight batch half of `Rep` and `RepFailed`:** `pending = []` and `pending_batch = none` at every call boundary. Removes `BatchReach`, `DispatchResults`, `InputReady.returned`, `PoolEligible.batch`, `StorePoolEntryOK.extend` with a batch kept, `FinishReady` on poisoned rollback, and Deltas B/B2/B6. | Speed-neutral on per-module builds (`leap build`) and NDJSON: modules almost never submit 32,768 declarations before `flush()`, and NDJSON already sets `defer_submit = true`. If any real workload hits 32,768, test synchronous `self.flush()` at `BATCH` instead (still zero cross-call pending batch!). | First instrument whether any module in Mathlib, CompPoly, CompStark, Aeneas, or term-elab ever hits `!defer_submit && jobs.len() >= 32768`; then same-VM A/B on full builds (and with synchronous `flush()` at `BATCH` if hit). |
| **S2** | Eager `Input::context` refresh; delete `context_source` and `context_reset` (`parse.rs:253-259`, `parse/views.rs:805-820`). Refresh `self.context` eagerly at the 7 cold invalidation sites (`env.rs:667` when `is_spelling` — at most 25 times per session; `env.rs:721` `restore_decls`; `parse/transaction.rs:602, 610`; `parse/views.rs:606, 753`; `parse/views/bootstrap.rs:31`). `Input::context(&self)` becomes pure read-only `Arc::clone(&self.context)`. | Removes 2 fields (`context_source`, `context_reset`) from the field table; simplifies `Rep`'s context clause from conditional `CachedContextOK` to unconditional equality with `Input::spelling`; removes `CacheTracked` and 4 mutated fields (`context`, `context_source`, `context_reset`, `generations`) from all four intra-block checker frames; removes `context_reset = false` from `PoolEligible.captured`. | **Slightly faster or neutral.** Removes a 3-tuple + bool comparison on every `declare` (100% of hot calls) while running the 25-entry array rebuild at the exact same ~25 spelling-install and rare view/rollback sites (<25μs total once per session even in `read_trusted`/`replay`). | Same-VM A/B on `declare`-heavy workloads (NDJSON full Mathlib, CompPoly/CompStark builds, `artifact::replay`). |
| **S3** | Replace `Input.checks: Store` (`parse.rs:246, 991-996, 1936-1955`) with `Input.package_verdicts: (Known, FxHashMap<Name, bool>)`, keeping the transient `Store` local inside `check_block` and moving `(verdict_known, native)` back on exit via `mem::take`. (Minimal fallback if threading `&mut Store` through `inductive.rs` is too invasive: reset `checks` on package entry as well as exit.) | Removes `Input.checks` as a cross-call `Store` from `Rep` (`InputReady.checks.1` vanishes; only `HolderOK` on `package_verdicts` remains, identical to `base_verdicts`). At package entry, `store.generation = None` holds by construction. | **Neutral or slightly faster.** Intra-package `Store` reuse across `generate_inner` / `generate_nested` stages is unchanged; `mem::take` is zero-allocation; `Input` shrinks and avoids initializing/dropping an empty `Store` on `Input::new` and `rollback`. | Same-VM A/B on inductive-heavy modules (CompPoly, Mathlib `Init`/`Data`) and `Input::new`/rollback microbenchmarks. |
| **S4** | Tighten `Store::for_context` generation test (`nbe.rs:708-715`): replace `self.generation.is_some_and(\|g\| g != context.generation)` with `self.generation != Some(context.generation)`. | Collapses the two-branch store clause (`generation = none` vs `some g`) in `StorePoolEntryOK` and intra-package frames into a single branch (`generation = some ctx.generation`). | **Speed-neutral.** Every warm cache hit has `self.generation == Some(context.generation)` and executes the identical fast path; only a cold store (`generation = None`, once per thread startup) enters the reset branch. | Same-VM A/B on full builds and single-module cold checks. |
| **S5** | Run `builtins::validate` synchronously in `Input::install` for safe constants (`parse.rs:1207`, with local `t.checkpoint()`/`t.rewind`), matching unsafe/partial constants (`:1192`) and mutual blocks (`:1238`); remove `validate_worker_signature` from `check_validated` (`parse.rs:2737-2752`). | Removes Delta B4 (`DispatchResults` validation clause, `JobValidated.lean`), removes `validate_worker_signature` and worker `terms_rewind_private_at_base` (`session-refinement.md:717-722`), and establishes `ConstNameOK` synchronously at `declare`. | **Neutral or slightly faster.** For >99.99% of declarations `builtins::validate` returns on line `builtins.rs:73` without touching `t`; running it once in `install` (where `d.name` is hot in L1) removes `t.checkpoint()` + `validate` from every worker job. *Check before landing:* invalid reserved safe constants fail at `declare` instead of `flush`; audit kernel tests and `elab/` callers. | Same-VM A/B on full builds + NDJSON + kernel test suite audit for error timing. |

### Explicitly NOT proposed (speed or semantic constraints)

- **No kernel change is needed for failed inputs.** Point 1 of 1.5 is fixed by `RepFailed` plus a pure physical `Engine` frame lemma (independent of `EnvOK`/`StoreInv`). Candidate 8 (front refusal of unsafe reserved blocks) remains a clean kernel improvement, but is no longer required by the proof.
- **Keep worker `stores` reuse across jobs and batches (`parse.rs:243, 1893-1898`).** Reusing NbE value/type/defeq caches across jobs and flushes is core to kernel throughput; `StorePoolEntryOK` stays in `Rep`.
- **Keep `dependencies: NodeMemo<bool>` (`parse.rs:261`) and `env.checking_cache` (`env.rs:145`).** Dropping either causes quadratic DAG walks or slow hash lookups on the hot path; `DepClosed`/`DepUndoOK` and `EnvRows` stay.
- **Keep per-stage context capture inside `check_block` (`inductive.rs:1165, 1183, 1201, 1226`).** A block that declares a spelled name (`Nat`, `Bool`, `Eq`) requires later stages of the same block to resolve that spelling; this is semantic, not a cache.

## 3. The route: a clean model, its soundness, and a call-level simulation

### 3.1 What carries over

| Existing work | Size (files, lines; *measured* on trunk with `git ls-tree` and `wc`) | Role under this route |
|---|---|---|
| The typing calculus and its consistency, `metalean/Metalean` outside `Checker` | part of 325 files, 158,677 lines in all | The theory the model is proved sound against (`Env`, `EnvWF`, `Entry`, `EntryWF`, `Metalean.consistency`). Unchanged. |
| The value kernel, `metalean/Metalean/Checker/Value` | 23, 65,705 | Quarry for the model's soundness: the soundness of inductive admission for the classes it supports (`checkOrdinaryInductive_sound`, `NestedSound`), the native operations it verifies (`AccelVerify`, 7 of the kernel's 14), the seed environment. It has no flagged declarations, no four-call quotient and no query, and it declines a zero-capable nested block whose zero-rank discovery fails (`Check.lean:24-31`, `:1654-1657`, *read*); where the kernel accepts a block outside the condition `NestedSound` proves sufficient, the model's soundness is new theory. |
| Session theory, `refinement/theory/SessionTheory` | 63, 18,675 | Quarry for the model's soundness of inductive blocks and quotients (`BlockEvidence`, `StepBlockC`, the readings of rows). Its cuts and worlds are not the model's state. |
| Engine refinement, `Layered/Nbe` | 105, 103,076 | The simulation of every check the model states as a judgment: a Rust engine result gives a derivation, and `derives_sound` gives the judgment (`Nbe/Sound/DerivesSound.lean:27`). Unchanged, plus one physical frame lemma for the engine on refused runs (terms grow and stay well formed, from the arenas' invariants alone). |
| Per-call refinement, `Layered/Check` | 351, 214,381 | The bodies of the simulation theorems: constants, quotients, queries, the flat inductive route, the block's physical half. Reused; the statements are re-cut to the shape of 3.4. |
| Stateful proofs, `Layered/Session` | 56, 13,283 | Replaced by 3.3 and 3.4. Individual lemmas are reused: the rollback of the maps and views, the arena rewind, the journal of the environment, job readiness. |
| End statement and module statement, `LeapRefinement/EndStatement` | 20, 11,747 | Either kept as signed and recovered from the model (milestone 5), or restated over the model. The two texts are in 3.7; the choice is Gregor's. |

### 3.2 The model

The model says in Lean what the kernel does with each call, on abstract data: names are structural names, terms are trees over names, the environment is a list of rows. It has no handles, arenas, caches, journals or workers.

**State.**

```lean
structure Row where            -- one installed row
  name : Name;  params : List Name;  type : Term;  kind : Kind;  unsafeFlag partialFlag : Bool

structure K where
  entries : List (Decl × List Row × Bool)  -- each accepted declaration, the rows it installed, whether it is settled
  marks   : List Nat                        -- open checkpoints, innermost first: lengths of `entries`
  failed  : Bool                            -- set by any refused mutating call, cleared only by rollback
```

`Decl` is the declaration as the caller submits it (axiom, definition, theorem, opaque constant, quotient member, mutual definitions, inductive block). `Kind` carries what a row of that kind holds (a definition's value and hints, a former's parameters, indices, constructors and flags, a constructor's owner and field count, a recursor's rules). Every field of `K` is determined by the calls made and their results.

**The model has two kinds of content, and the split is the main design decision.**

1. **What a call computes is fixed by the model.** `RowsOf : K → Decl → List Row → Prop` says which rows a declaration installs. For a constant, a flagged declaration, a mutual definition block and a quotient member it is a function of the declaration and the entries present: one row each, with the quotient's four members staged over four calls. The same holds for the test for an identical redeclaration, the test of a reserved name's shape and safety, and what checkpoint, commit and rollback do to `entries` and `marks`. For an inductive block the layout is a function (which rows, in which order, with which names, arities, flags, owners and rule schemas: the formers, the constructors, the auxiliary types of nested occurrences, the recursors), but the kernel runs its engine while it generates: it peels parameter and index telescopes up to conversion, decides elimination into `Prop`-only or all sorts, and unfolds definitions to find nested occurrences (`inductive.rs:1164-1240`, `3076-3079`, *read* by the second reviewer). The Rust may pick any representative the engine returns. So each such component of a generated row is fixed by a judgment (it is a reduct of, or convertible to, the term the layout names) and not by a syntactic normal form. `entries` holds flagged rows as well as safe ones, since duplicate tests and unsafe declarations see them. All of this is new Lean, written from the Rust stage by stage; it is where the model is the kernel stated cleanly, and it is what makes the model cover every declaration the Rust accepts by construction.
2. **What a call checks is a judgment.** `Checks : K → Decl → Prop` is the conjunction of the typing and conversion facts the kernel establishes with its engine before it accepts: that an axiom's type is a type, that a definition's value has its type, the per-stage checks of a block (formers, constructors with positivity and universe conditions, the nested occurrences, the restored recursors, the computation rules). Each conjunct is a judgment of the typing calculus over the environment the settled and earlier rows denote. The model does not contain an evaluator.

**Why judgments and not an evaluator.** If the model ran its own evaluation and the Rust had to be shown to reach the model's answers, every place where the Rust engine answers from a recorded result would need a proof that a fresh evaluation reaches the same answer: conversions concluded from an earlier one (`record_congruence`, `nbe.rs:741-748`, *read*) and memoized weak head normal forms (`Layered/Nbe/Physical/CacheOK.lean:837-839`, *read*). That is a completeness property of the model's evaluator, and nothing existing proves it; the engine refinement proves that every engine result is sound. With judgments, that refinement is the simulation of each check as it stands, and the model still covers all the Rust accepts, because a judgment asks only that the fact holds. This is the one place where the reading of "the Rust simulates the model" matters, and it is listed for confirmation in 3.6.

**Operations**, as a relation `Step : K → Call → Outcome → K → Prop`. A mutating call other than rollback refuses a failed state; a refused mutating call sets `failed` and changes nothing else.

| Call | `Ok` step |
|---|---|
| new input | No entries, no marks, not failed. |
| builders, inspections | The state is unchanged. The model has no arenas: a builder's result is a handle, and what it denotes is part of the simulation relation. An inspection returns the projection of `entries`. |
| declare, identical redeclaration | The state is unchanged, when the model's comparison of the declaration with the installed rows succeeds. |
| declare, checked at once (flagged declarations, quotient members, inductive blocks, mutual definitions) | `RowsOf k d rs`, `Checks k d` holds where the kernel checks that kind (a flagged declaration installs rows and adds nothing to the logical environment), and `(d, rs, true)` is appended. |
| declare, deferred (safe constants) | `RowsOf k d rs` and `(d, rs, false)` is appended. |
| flush | Every unsettled entry is marked settled, and `Checks` holds for each at its own position, that is, over the entries before it. |
| query | Flush, then the answer is one the calculus admits over the settled environment (the type, the normal form or the conversion reported). |
| checkpoint | Flush, then push the length of `entries`. |
| commit | Flush, then pop the mark. |
| rollback | Truncate `entries` to the top mark, pop it, clear `failed`. Allowed in a failed state. |

**Soundness of the model.** `Sound k`: the settled entries, read in order, denote an environment of the calculus that is well formed, whose axioms are exactly the safe axioms among them, and in which every native operation the entries verify satisfies its defining equations. The theorem is that every step preserves `Sound`. Its content is exactly the theory the kernel rests on, and nothing about the Rust:
- for a constant, that `Checks` is the entry's well-formedness;
- for a quotient, the four members' rows against the quotient entry;
- for an inductive block, that rows satisfying `RowsOf`, under the block's `Checks`, are a well-formed inductive entry with its recursor rules: the inductive metatheory, including nested blocks in every universe the kernel accepts;
- for a native operation, that the verified schema gives the equations, for all 14 operations;
- for rollback, that a prefix of the entries denotes the prefix of the environment.

Consistency of the reached environment follows from `Sound` by the calculus's consistency theorem, under the same hypotheses on axioms as today.

### 3.3 The simulation relation

`Rep s m` (when `m.failed = false`) and `RepFailed s m` (when `m.failed = true`) relate a Rust `parse::Input` to a machine state `m : M`. Both are fixed once in Milestone 2 before any simulation proof starts.

**`Rep s m` (unpoisoned input, `s.transaction_failed = false ∧ m.failed = false`)** has four parts:
1. **Physical core & arenas:** `captureArenas s = m.arenas`, `StoreOK`, `LevelArenaWF`, `InstOK`, `NameKeysOK`, `TermNamesIn` (every name handle inside `s.t.scope.nodes`/`s.t.u.levels` is `< arenaLen s.env.names`), `EnvRows s.env rows`, `InputUnpacked s`, `ViewsIdle s m.marks.length`, `PhysicalCatalogueEq s (m.settled ++ m.pending)`, `EnvOK s.t s.env LIVE rows`.
2. **Transactions & undo:** `EnvJournaled s.env` matching `m.marks`, `TermsPrefix` chain from each mark to `s.t`, `DepUndoOK s` for each mark, `s.transaction` and parent links matching `m.marks`.
3. **Caches (one clause per cross-call cache field of 1.1, simplified by Section 2):**
   - *Spelling context:* `inp.context` resolves `synthetic::SPELLINGS` as `Input::spelling` (unconditional under S2; conditional on `context_source`/`context_reset` without S2), `gens`/`gensCached`.
   - *Worker stores & verdicts:* `StorePoolEntryOK` for `s.stores` (single-branch under S4), `HolderOK` for `s.base_verdicts` and `s.package_verdicts` (no cross-call `checks` value-store under S3; `checks` empty/valid without S3).
   - *Dependency & literal & scope memos:* `DepClosed s`, `LiteralAdmission s`, `string_package`, `FingerprintsValidFor s`, `expr_param_ok` / `level_masks` validity (or `EntryPhys`).
4. **Pending jobs:** `s.jobs` matches the safe-constant subset of `m.pending` with `JobOf` (each job's context, closedness, dependencies, spelling agreement, and `ConstNameOK` at `declare` under S5). Under **S1**, `s.pending = [] ∧ s.pending_batch = none` unconditionally; without S1, `BatchReach` + `InputReady.returned` stay here.

**`RepFailed s m` (poisoned input, `s.transaction_failed = true ∧ m.failed = true`)** states *only* what `rollback` and the non-`transaction_ready` public calls (`str_name`, `num_name`, `level`, `node`, `inspect`, `viewOp`, `take_large_checking_release`) read:
- Physical arena well-formedness (`StoreOK`, `LevelArenaWF`, `InstOK`, `TermNamesIn`) and `captureArenas s = m.arenas` extending every mark's `mk.arenas` (`TermsPrefix`);
- `EnvRows s.env rows` (with `PhysicalCatalogueSub s m.settled`, tolerating debris rows), `InputUnpacked s`, `NameKeysOK s.env`, `ViewsIdle s m.marks.length`;
- `EnvJournaled s.env` and `DepUndoOK s` matching `m.marks`, `s.transaction` matching `m.marks`;
- `HolderOK` for `s.base_verdicts`;
- `s.pending = [] ∧ s.pending_batch = none` under S1 (else `FinishReady s`).
- **Explicitly absent from `RepFailed`:** `EnvOK` (including `EnvOK.reservedSafe`), `StoreInv` on `checks` or `stores`, `CachedContextOK`, `HolderOK` on `checks`, `LiteralAdmission`, `DepClosed`, `FingerprintsValidFor`, `JobOf`.

### 3.4 The simulation theorems

One per public entry point, all of one uniform shape:

```lean
-- Mutating entry point (declare, flush, query, checkpoint, commit, releaseMem):
Rep s m → call s = ok (r, s') →
  ∃ m', Step m call r m' ∧ (r = .Ok _ → Rep s' m') ∧ (r = .Err _ → RepFailed s' m')

-- Non-transaction_ready entry point (strName, numName, level, node, inspect, viewOp, takeRelease):
(Rep s m ∨ RepFailed s m) → call s = ok (r, s') →
  ∃ m', Step m call r m' ∧ (m.failed = false → Rep s' m') ∧ (m.failed = true → RepFailed s' m')

-- Rollback (owned):
(Rep s m ∨ RepFailed s m) → rollback s cp = ok (.Ok (), s') →
  ∃ m', Step m (.rollback cp) (.Ok ()) m' ∧ Rep s' m'
```

Everything between entry and return of a single call (the four intra-block checker frames, half-built environments inside `generate_nested`, `ordered_ctors` / `IndFromBlock` / `CtorFromBlock`) is **strictly private** to that entry point's simulation proof and never appears in `M`, `Rep`, `RepFailed`, or any cross-milestone interface.

**Recovered inner failures (listed explicitly):** Three places recover from an inner failure without poisoning the input and keep their own local invariant inside their call's proof: (1) cold `recheck` of a failed reordered batch (`parse.rs:1835, 1850-1869`, which still returns `Err` to the caller after `recheck`, so it only needs `RepFailed` at exit plus a valid `t.fork_leased()` and pooled store entering `recheck`); (2) `identical_redeclaration` (`declaration.rs:258`), which reads without mutating; and (3) `with_saved_decls` in `generate_nested` (`inductive.rs:3095`, `env.rs:717-721`), which restores `env.decls` on success and leaves debris on error (the error exits `declare` to `RepFailed`).

### 3.5 Where every obligation of Section 1 goes

| Obligation (from 1.2, 1.3, 1.4) | Where it goes under this route |
|---|---|
| Checker frames on refused runs; `GenerateNestedFrame` on `Err` outcomes; Finding C | **Gone:** `RepFailed` asks nothing of `EnvOK`, `StoreInv`, `CachedContextOK` or `checks`; needs only the pure physical `Engine` frame lemma (`TermsGrow` from `StoreOK`/`LevelArenaWF`/`InstOK` alone). |
| Checker frames on accepted runs; `GenerateNestedOK`, `GenerateNestedLit`, `GenerateNestedFlags`, `NestedAddTypedPhys`, `ordered_ctors`/`IndFromBlock`/`CtorFromBlock` | Strictly local lemmas inside `declare(Inductive)`'s simulation proof (Milestone 3); S2 removes `context`/`context_source`/`context_reset`/`generations` and `CacheTracked` from all four checker frames. |
| Deltas B, B2, B6; `BatchReach`, `DispatchResults`, `InputReady.returned`, `PoolEligible.batch`, `FinishReady` | **Gone under S1** (no cross-call pending batch). If S1 cannot land, they live once in `Rep` (part 4) and `RepFailed` (`FinishReady`), owned by Milestone 4. |
| Delta B4 (`JobValidated.lean`, `validate_worker_signature` rewind) | **Gone under S5** (synchronous `builtins::validate` in `install`). Without S5, inside Milestone 4's `flush` simulation. |
| `CachedContextOK`, `CacheTracked`, `gens`, `gensCached` | Simplified to unconditional `inp.context` equality under **S2** (in `Rep` part 3). |
| `InputReady.checks.1` and two-branch `Store` invariant | `checks` value-store **gone under S3**; two-branch store fact **collapsed to one branch under S4**. `StorePoolEntryOK` for worker `stores` stays in `Rep` part 3. |
| `M1InputFacts`, `HolderOK` (`base_verdicts`/`package_verdicts`), `DepClosed`, `DepUndoOK`, `FingerprintsValidFor`, `ViewsIdle`, `EnvJournaled`, `NameKeysOK`, `InputUnpacked` | Fixed upfront in `Rep` / `RepFailed` and verified systematically via Milestone 2's field-by-operation table. |
| `ready_live`, `JobOf.ready`, `cutGen`, `RowsClosed`, `footIn_of_closed` | `ready_live` is an immediate corollary of `Rep` at call entry (part 1 + `m.settled ++ m.pending`); `JobOf.ready` stays in Milestone 4's `flush` proof (simplified by the landed 25-name `fixedSpellings` shrink `4a07cef17c`). |
| `NativeAt` / `hNatStep` | Theory-side discharge of `NativeSound W` for the 14 binary `Nat` ops (owned by Nat worker, Milestone 3). |
| `TermNamesIn`, `nameKeyDenotes_inj`, `ExprTreeEq`, Delta B5 (`JobOf.tree`) | `TermNamesIn` is a 1-line clause of `Rep`/`RepFailed` part 1, maintained once by builders and `Engine`; `JobOf.tree` stays in `Rep` part 4 (Milestone 4). |
| `ExactFreshRows`, `CutWF`, `RowsClosed`, `BlockArm` | `CutWF` and `RowsClosed` live directly in `M` / `MSound`; `BlockArm` is the `Admit` producer for safe inductive blocks (still requires the multi-day `inductive-theory.md` §7–13 theory work); `ExactFreshRows` is proved per declaration kind in Milestone 3 and feeds Milestone 5 directly. |
| Module statement gaps A–C (1.4) | Milestone 6: amend `EncodesSection`, `DependencyRealization` and `LeafPrefixesOK` (or state the external premise directly on `ModuleWire.decodeSection` rows with imported-table constraints and injectivity) before resuming module proofs. |

### 3.6 Open decisions for Gregor before Milestone 1 starts

1. **Confirm `Cut`/`TWorld` (`SessionTheory`) as `M`'s state instead of positional `KEnv`/`KAccel` (Section 0, point 2).** Both denote into the exact same `Metalean.Env` and consistency theorem; `Cut`/`TWorld` avoids a ~3–5k-line `KEnv ↔ LogicalWorld` bridge and handles flagged rows, 4-call quotients and all 14 `Nat` ops natively.
2. **Approve Nat-worker A/B measurement of S1–S5 (Section 2) before freezing Milestone 2's `Rep` and field table.** S1 + S2 + S3 + S5 together remove roughly half of the cross-call state in `Rep` and Milestone 4; knowing which ones pass the zero-speed-cost gate determines the exact fixed shape of `Rep`.
3. **Keep `KernelSound` (`EndStatement/`) as signed and recover it in Milestone 5**, rather than restating the top-level theorem over `M`.

### 3.7 The end statement: the two texts

The signed statement, for milestones 1 to 3 (`EndStatement/Statement.lean:774-777`, *read*):

```lean
def KernelSound (b : BuildIdentity) (A : Call → Prop) : Prop :=
  M1Witnesses b ∧ ∀ p : RustPrefix, (∀ ev ∈ p, A ev.call) → ExecPinned b p → Live p →
    (∀ o ∈ observations p, PhysicalAt p o) ∧
    ∀ (J : Selection p), ∃ D : WorldFamily p J, FamilyOK D
```

It speaks of the Rust execution alone. `PhysicalAt p o` describes each observation of the prefix physically (the installed rows of a declare against the submitted declaration through captured arenas, the retained prefix of a failed input, the answer of a query). `WorldFamily p J` with `FamilyOK` assigns to every cut of the journal a world of the calculus and asserts the catalogue, the semantics of each record and the ledger.

The statement restated over the model (a draft; `Run`, `Follows` and `Sound` are the objects of 3.2 and 3.3, to be fixed in milestone 1):

```lean
def KernelSoundK (b : BuildIdentity) (A : Call → Prop) : Prop :=
  M1Witnesses b ∧ ∀ p : RustPrefix, (∀ ev ∈ p, A ev.call) → ExecPinned b p → Live p →
    ∃ r : K.Run, r.Follows p ∧ ∀ k ∈ r.states, K.Sound k
```

`r.Follows p` says that the run makes the calls of `p` in order, per input, with the same outcomes, and that every value the Rust returned to its caller (an inspected row, a query's answer, a handle) denotes the model's value at that point. `K.Sound k` is the invariant of 3.2: the settled entries denote a well-formed environment with exactly their safe axioms.

| | Signed text | Restated over the model |
|---|---|---|
| What a reader must trust to understand it | The definitions of `PhysicalAt`, `Selection`, `WorldFamily` and `FamilyOK` (the journal, captured arenas, cuts, the catalogue and semantic clauses). | The model (3.2) and the denotation of returned values. |
| What it says about rows | Each installed row is described exactly and physically, per declaration kind. | The rows are the model's, by `Follows`; their physical form is not in the statement. |
| What it says about meaning | For every selection, a family of worlds over the cuts of the journal. | One environment per model state. Selections and families of worlds return only with import. |
| Proof cost under this route | Milestone 5 recovers it from the model: the physical description of rows and the journal's cuts are rebuilt from `Follows`. | `Follows` is the simulation theorems of 3.4 composed along the prefix; `Sound` is milestone 1. No separate milestone. |
| Status | Signed, with its amendments. | New text; signing it changes what the theorem says. |

Either text can be the end of this route. The second is shorter and is what the route proves directly; the first keeps the statement Gregor has already read, at the cost of milestone 5.

## 4. Plan per milestone

Every interface below is owned by the two standing reviewers: any signature change after signing requires both. Size estimates are in lines of Lean, grounded in the nearest existing component. None of these milestones is yet a complete paper argument down to named lemmas; Milestones 1 and 2 must reach that standard (with Milestone 2's field-by-operation table complete) before proof work resumes.

| Milestone | Interface (owned by Fable & Astra) | Contents | Reuses | Size estimate and basis |
|---|---|---|---|---|
| **0. Speed-neutral Rust simplifications (Nat worker, parallel with M1)** | Same-VM A/B reports + extraction diff for S1–S5 (and C8 re-pin if kept) | Measure S1 (`BATCH`), S2 (eager `context`), S3 (local `checks` store), S4 (`for_context`), S5 (sync `builtins::validate`); land only those verified speed-neutral or faster; single re-pin extraction. | Existing C6/C7 extraction pipeline | ~200–400 lines of Rust; 1 re-pin. |
| **1. The machine `M` and its theory-side soundness** | `Mark`, `M`, `Admit`, `Step`, `MSound`, `M_sound`, `M_consistent` | Markovian machine over `Cut`/`TWorld`; `MSound` preservation for every `Call` (`declare`, `flush`, `query`, `checkpoint`, `commit`, `rollback`, builders, inspections); consistency from `EnvWF` + `Metalean.consistency`. | `theory/SessionTheory` (63 files, 18,675 lines), `Metalean.consistency` | **1,000–2,000 lines.** Basis: `SessionTheory` already proves per-step `Cut`/`TWorld` soundness; only the Markovian wrapper, mark stack and consistency corollary are new. |
| **2. Simulation relation `Rep`/`RepFailed`, field table, and pure physical `Engine` frame** | `Rep`, `RepFailed`, complete field-by-operation table (~46 `Input` fields + `Environment`/`Terms`/`Store`/`Views` × ~10 entry points), pure physical `Engine` frame lemma (`TermsGrow` without `EnvOK`/`StoreInv`) | Definitions; arena/denotation monotonicity and rewind lemmas; pure physical frame across `Engine` (closing Finding C and `Err`-path checker frames permanently); systematic "untouched" frame schema for the field table. | `Layered/Terms` (4,703 lines), `Session/Core.lean`, `Session/Rollback.lean` | **3,500–6,000 lines** (smaller if S1–S3 land). Basis: `Layered/Terms` + `Session/Core.lean` + `EngineTermsFrame.lean`. |
| **3. Simulation of synchronous calls, inductive blocks, and native equations** | Uniform 3.4 simulation theorem for builders, inspections, `viewOp`, `releaseMem`, `takeRelease`, `declare` (constants, duplicate, flagged, mutual, quotient, flat & nested inductive), `query`; plus `NativeSound` (`hNatStep`) | One simulation proof per entry point; `ready_live` from `Rep`; `NativeSound` for the 14 `Nat` ops; `BlockArm` theory (`inductive-theory.md` §7–13, porting `axInst` to theory) and nested-inductive local frames (accepted path only). | `Layered/Nbe`, `Layered/Check` (`DeclStreamSoundness`, `InductiveEndToEnd`, `Query`, `QueryRead`), `BlockCalls`/`block-rows`/`block-cut`, `block-arm` | Builders/inspect/constants/quotient/query: **3,000–5,500**. `NativeSound` (14 ops): **2,000–4,000**. Flat inductive + `BlockArm` theory (§7–13): **6,000–10,000**. Nested inductive (accepted path only, no `Err` frames): **5,000–9,000** (high variance; requires complete paper proof before starting). |
| **4. Simulation of `flush`, `checkpoint`, `commit`, `rollback`** | Uniform 3.4 simulation theorems for these four calls; local invariants for recovered inner failures (`recheck`) | Deferred job settlement over `m.pending`, `JobOf.ready` + `cutGen` (25 spellings), cold `recheck` to `RepFailed`, checkpoint/commit/rollback journal restoration from `Rep ∨ RepFailed` to `Rep`. | `Session/Rollback.lean`, `Session/JobReady.lean`, `Session/Flush*.lean` from `session-m1` | **2,500–5,000 lines with S1** (no cross-call `pending_batch`); **5,000–10,000 lines without S1**. Basis: `Layered/Session` is 13,283 lines with cross-call batching. |
| **5. End-statement recovery (`KernelSound`)** | Theorem: every reachable `ExecPinned` trace is simulated by `M`, yielding the signed `KernelSound` (`EndStatement/`) | Trace induction lifting 3.4 single-call simulations to `RustPrefix`, projecting `M.settled` / `MSound` directly to `SessionInv` and the signed `EndStatement` roots (replacing the 43-field `PhysicalObligations`/`SemanticObligations`/`C`/`M` layer). | `LeapRefinement/EndStatement` as signed | **1,500–2,500 lines** (direct projection because `M.settled` is already `Cut U32`). |
| **6. Modules & import** | Amended batch-2b statement (fixing Findings A–C of 1.4); `M` extended with module views/registry/import step; simulation of `enter_module`, `write_artifact`, `import`, `freeze`/`thaw` | Fix Findings A–C on `EncodesSection`/`DependencyRealization`/`LeafPrefixesOK`; extend `M` and `Rep` with active `Views` (replacing `ViewsIdle`); connect W2's `ModuleReturnsAssembly` (`b886f5659c`) and W5's `WriterDecodes`. | `ModuleWire`, `theory/ModuleTheory`, `ModuleReturnsAssembly`, `Image/FreshProof` | **Not estimated** until Findings A–C are fixed and M1–M2 are signed. |

**Order.** Milestone 0 (Nat measurements of S1–S5) and the paper plans for Milestones 1 and 2 run in parallel first. Proof work starts on M1 and M2 only once M0 decides the exact Rust shape (S1–S5) and both reviewers sign the complete paper plans (including the field-by-operation table). Milestones 3 and 4 run in parallel after M1 + M2. Milestone 5 follows M3 + M4. Milestone 6 starts after Findings A–C are amended and M2's `Rep` is fixed.

**What this document does not yet contain (required before proof work resumes):** the exact Lean definitions of `M`, `Admit`, `Step`, `Rep`, and `RepFailed`; the complete ~110×10 field-by-operation table; the paper proof of the pure physical `Engine` frame lemma and of each simulation theorem down to named lemmas; and the A/B measurements for S1–S5.
