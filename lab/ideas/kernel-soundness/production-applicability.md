# What Leap’s kernel guarantee covers

Leap translates source text into declarations, such as definitions and theorems, and sends them to a separate process, the **kernel worker**, to check. On a successful module commit, the worker returns a sequence of bytes called the **kernel section**. Leap stores this section alongside other data in a compiled module file (a `.leap` artifact).

**The guarantee covers only the declarations the kernel accepted.** Lean code can catch the exception raised by a refusal and keep a separately checked replacement, such as an axiom in place of a failed proof. A zero exit status alone does not establish that every original proof passed or that a theorem uses no axioms. Suppressing a diagnostic about a failed proof is different from catching the exception: a source build can fail even when the module’s message log shows no error.

Two formal theorems cover different scopes:

- **Single session (`Leap.Statement.kernel_sound`):** applies to calls within one checking session.
- **Multi-process build (`Leap.Statement.MultiProcess.kernel_sound`):** tracks declarations across separate sessions, module imports, and saved copies of kernel state, where each imported section or loaded state points back to the operation that produced it, forming a directed acyclic graph (DAG).

Both theorems include the same two single-session examples, one accepting a definition and one refusing a definition. The build theorem itself includes no example of one process importing a module from another.

## When the guarantee applies

The source checks below support [four uses of the kernel](#6-what-each-result-means), provided four conditions hold:

1. **Verify zero admitted proof steps.** Both theorems are proved on Lean 4.36.0 with no admitted steps (`sorryAx`). Verify this on the revision under review by running `lake env lean -DmaxHeartbeats=20000 scripts/end_walk.lean` from `kernel/verification/refinement/`. If a change introduces an admitted step, the guarantee becomes conditional until that step is closed.
2. **Accept the trusted base and hash assumption.** You must trust the Rust compiler and the [assumptions about the computer and operating system](stateful-layer-premises.md). The theorem also allows an explicit alternative outcome, `MultiProcess.HasBlake3Collision`, in which two different kernel sections committed in the runs under consideration have the same BLAKE3 hash; concluding soundness requires ruling out that outcome.
3. **Assume no external tampering.** Outside actors must leave Leap’s files and processes on the machine alone. Leap’s own code must still preserve the bytes it writes and reads.
4. **Trace every import and saved state to a compatible producer (§4).** Every imported kernel section and every load of saved kernel state must match the exact bytes produced by an earlier operation in the same run or another run at the same kernel revision. This includes local files, shipped libraries, and downloaded archives reused in later builds. For distributed files, trust both their production and their delivery, even on an offline machine.

## 1. Which sources and calls the check covers

Application source paths below are relative to `leap/src/` unless noted otherwise. File and line references point to the revision recorded in the `Production-source` trailer of the commit that logged the source check (revisions before the crate rename keep those files under `elab/src/`). Print that revision from the repository root with:

```sh
git log -1 --no-merges --grep='^Production-source: ' --format='%(trailers:key=Production-source,valueonly)' -- lab/ideas/kernel-soundness/production-applicability.md ideas/kernel-soundness/production-applicability.md
```

For a release, compare that revision against the release sources under `kernel/`, `leap/`, and `release/build.sh`. Inspect every change that affects the evidence below and renew the four verdicts for that release, following the call alphabet and release checklist below.

| Question | Source check |
| --- | --- |
| **Is this the modeled kernel?** | `kernel/verification/audit/check-image.py` compares the kernel's Rust sources, package description, locked dependencies, and build script against `Generated.stamp`. All 20 packages in `kernel/Cargo.lock` match `leap/Cargo.lock` by version, source, and checksum. |
| **Do build settings agree?** | `release/build.sh:50–56` selects 64-bit x86 and `measure` settings (inheriting `panic = "abort"` from `release`). The kernel’s `diagnostic` feature is off (`leap/Cargo.toml:31,42–54`), and debug assertions and overflow checks are off, matching `kernel/verification/aeneas/translate.sh`. |
| **Which code calls the kernel?** | Only five files under `leap/src/` call into the kernel: `build/checkpoint.rs`, `build/driver.rs`, `kernel.rs`, `kernel/report.rs`, and `kernel/worker.rs`. The first two use only the path helper; direct local checking is test-only (`kernel/worker.rs:436–440`), and the kernel worker runs all production checks. |
| **Are the calls modeled?** | Of 41 operations used, 26 are in `Call` (session operations) and 15 in `MultiProcess.Call` (module operations). `name_text` is unused, while `term_counts` and unmodeled `Input::count` are test-only. |

Additional build and helper details:

- **Application-only crate features:** Building the full application enables additional dependencies for `cc` (`jobserver` and `libc`), `bytemuck` (`bytemuck_derive`), and `num-bigint` (`serde`). The system-interface library `leap-sys` also uses `rustix` 1.1.6.
- **Seven auxiliary helpers:** Paths (`snapshot::path`), spelling (`is_special_name`), universe arguments (`universe_args`, `UniverseArgs::as_slice`), diagnostics (`Error::exception`, `Error::provisional_constants`), and checking limits (`with_limits`).

### Call alphabet and release checklist

`MultiProcess.Call` and `MultiProcess.CallReturn` in `kernel/verification/refinement/src/LeapRefinement/Statement/MultiProcessAPI.lean` extend the session alphabet `Call` in `src/LeapRefinement/Statement/KernelAPI.lean`. A successful `writeBootstrap` event records the bytes published by the rename even though the Rust function returns unit.

| Category | Rust entry point | Return or handle | Consumer under `leap/src/` |
| --- | --- | --- | --- |
| **Session operations (`Call`)** | `Input::new`, builders, `declare`, `flush`, `checkpoint`, `commit_checkpoint`, `rollback`, queries, inspections, memory calls | `CallReturn` | `kernel.rs`, `kernel/report.rs`, `kernel/worker.rs` |
| **Root creation** | `Input::new_root(threads)` (`parse.rs`) | `InputId` (`root = true`) | `kernel/worker.rs` |
| **Module identity and root view** | `Input::name_native_module(index, name)`, `Input::enter_root_view(index, name, imports, partial_axioms)` (`parse/views.rs`) | `Result<()>` | `kernel/worker.rs` |
| **View naming and inspection** | `visible_constant`, `declaration_name`, `declared`, `display_name`, `repeated`, `view_generation` (`parse/views.rs`) | `Name` / `bool` / `u64` | `kernel.rs` |
| **Module artifacts** | `begin_module_artifact`, `commit_module_artifact`, `rollback_module_artifact`, `import_module_artifact` (`artifact/{mod,io}.rs`) | `ModuleCheckpoint` / `Section` / `()` / `Provenance` | `kernel/worker.rs` |
| **Bootstrap snapshots** | `snapshot::write_bootstrap`, `snapshot::load_bootstrap_mapped`, `snapshot::load_bootstrap_mapped_root` (`snapshot.rs`) | `io::Result<()>` / `io::Result<InputId>` | `kernel/worker.rs` |
| **In-process freeze/thaw** | `snapshot::freeze`, `snapshot::thaw` (`snapshot/thaw.rs`) | `Result<Arc<Frozen>, (io::Error, Input)>` / `InputId` | `kernel/worker.rs` |
| **Checking pools** | `checker_pool`, `Checkers::clone`, `Input::bind_checkers` | `PoolId` / `()` | `kernel/worker.rs` |

Applying `Leap.Statement.kernel_sound` or `Leap.Statement.MultiProcess.kernel_sound` to a release requires checking five items:

1. **Source and build match:** Run `python3 -I kernel/verification/audit/check-image.py HEAD` against the release revision to verify kernel sources, `Cargo.toml`, `Cargo.lock`, build script, extraction inputs, and generated Lean image against `Generated.stamp`. Verify matching target pointer width (`Usize`), feature flags, conditional compilation, overflow and debug-assertion settings, and `panic = "abort"`.
2. **Call inventory:** Audit every public kernel call in each configured mode (`leap/src/build/{checkpoint,driver}.rs`, `kernel.rs`, `kernel/{report,worker}.rs`), including wrappers, imports, and callbacks. `ConsumerCallsCovered` (`ReleaseAudit.Coverage`) checks supplied lists against `Call`, and `MultiProcess.ConsumerCallsCovered` (`ReleaseAudit.DagCoverage`) checks against `MultiProcess.Call` plus exempt `snapshot::path`; neither establishes list completeness.
3. **Unmodeled paths and helpers:** `Input::count` and the standalone NDJSON reader `read_and_check` sit outside both modeled alphabets. Separately account for `with_limits` scopes and cancellation polls, `is_special_name`, `universe_args` / `UniverseArgs::as_slice`, and `Error::exception` / `Error::provisional_constants`.
4. **Safe-caller and host rules:** Safe Rust enforces `CallerBorrowing` / `MultiProcess.CallerBorrowing`, synchronous calls enforce `CallReturnPairing` / `MultiProcess.CallReturnPairing`, and `panic = "abort"` enforces `NoReuseAfterUnwind` / `MultiProcess.NoReuseAfterUnwind`. Verify unsafe code, foreign calls, native callbacks, forked workers, checking-pool lifecycle (`src/LeapRefinement/Host/WellBehaved.lean`, `src/LeapRefinement/Statement/MultiProcessHost.lean`), and byte-stable mapped backings.
5. **Producer linkage (multi-process theorem):** Establish `ArtifactProvenance` so every import matches an earlier commit's bytes and BLAKE3 hash (`importMatch`), every bootstrap load matches an earlier write's bytes (`snapshotMatch`), and event order plus producer edges admit a strict ranking. Verify `MultiProcess.ExternalStagingUnmodified` for relied-upon writes, trace pre-existing local/cached/downloaded files to their producers, and retain `MultiProcess.HasBlake3Collision`.

## 2. Code outside Rust’s automatic memory checks

Both the kernel and the application forbid `unsafe` Rust (`kernel/Cargo.toml:13`, `leap/Cargo.toml:38`). The worker uses `mimalloc` for memory allocation. Leap’s own code that bypasses Rust’s memory-safety checks on this path lives in `leap-sys`, which calls operating-system and runtime functions. Below, `worker.rs` means `leap/src/kernel/worker.rs` unless noted otherwise.

| Operation | Why it preserves the kernel’s data |
| --- | --- |
| **Lean runtime** | Although the binary links Lean’s runtime, the worker enters at `leap/src/main.rs:64` and decodes requests into an empty store. It never opens the application’s memory-mapped modules, calls native Lean code, or runs Lean callbacks. Shared storage in `env.rs:663–723` is used only by the multi-module build process. |
| **Allocation and process control** | The worker configures allocator options, releases memory, writes profiling data on exit, sets process restrictions, and asks Linux to terminate if a specified parent exits. None receives a reference to kernel data (`main.rs:58`, `worker.rs:4513–4547`, `leap/leap-sys/src/{allocator,process}.rs`, `leap/leap-sys/src/{allocator,profile}.c`). |
| **Reading saved images** | `map_immutable` opens a read-only mapping (`artifact.rs:354`, `worker.rs:4469`), and `release_mmap_pages` lets the OS discard clean pages and reload them later. Backing files must keep identical bytes through every reader’s last read (§4). Recovery truncates only status and trace logs (`build/recovery.rs:234–256`). |
| **Measurement and scheduling** | `leap/leap-sys/src/perf.rs` reads performance counters into local variables, and `yield_to_zygote` lowers the session thread’s scheduling priority (`build/recovery.rs:522`, `worker.rs:3486`, `leap/leap-sys/src/uv.rs`). Neither accesses kernel data. |

## 3. Who owns each checking session

The formal proof specifies permitted executions as `Runs` (for one session) and `MultiProcess.Runs` (for multi-module builds). The properties below connect those specifications to the kernel worker:

- **Calls and replies:** The main connection and each additional session run on their own threads. Each thread owns its kernel state and processes requests in sequence, Rust enforces exclusive access during changes, any panic stops the process, and listener threads for new sessions and cancellation never touch kernel state (`worker.rs:2575,3187,3280,3535–3554`).
- **Background checks:** Each connection has a pool of checking threads; the worker keeps a handle for process lifetime and copies it into each kernel input before use (`worker.rs:2670,3158–3174,3482,3675,4372`). An idle checking thread may retain its handle after an input is discarded, runs one task at a time, and replies on that task’s channel (`kernel/src/parse/checkers.rs:25–50,116–159`).
- **Cancellation:** Each connection’s request thread stores its connection in thread-local storage so `with_limits` reads the right cancellation flag per batch. The worker clears the flag before reuse, the cancellation listener sets it for the targeted connection, and the kernel checks it (`worker.rs:3172–3208,3258,3673,3981,4020,4203`, `kernel/src/limits.rs:45–46`).
- **Creating and ending sessions:** When a build forks a lane or the editor forks from its template, the child leaves the inherited worker connection alone and opens its own (`build/driver.rs:899`, `build/checkpoint.rs:1152`, `lsp/template.rs:155–163`, `build/lsp_env.rs:811–831`). On retirement, the main worker drops its kernel before waiting for active sessions; no session can retire the main worker; on quit or closed connection, the main worker exits without running the kernel’s destructor (`worker.rs:2703–2724,3557`).
- **Sharing state:** The worker can freeze a checked state so multiple sessions each get their own working input. The sharing test counts decoded-page cache references independently of the underlying file (`kernel/src/storage/page_cache.rs:72–88`). A background image writer gets its own input from the frozen state and stays active until completion, while its helper thread only releases clean pages and exits first (`worker.rs:3223–3245,3397–3470`).

## 4. Where the bytes came from

Leap can import a module’s kernel section or load a saved **image** of checked modules. In the proof, `ArtifactProvenance` links each import to an earlier commit with identical bytes and hash (`importMatch`) and each image load to an earlier image write with identical bytes (`snapshotMatch`), across the same run or earlier runs at the same kernel revision (including modules used to build each image). The hash-collision alternative applies only once these links are established.

| Source | How to identify the producer |
| --- | --- |
| **Module built from source** | `build/driver.rs:3962–3969,4022–4044` writes the kernel section returned by `commit_module`. If a file already exists under its content hash, the bytes actually read still need a matching producer (`artifact.rs:282`). |
| **Stand-in converted from `.olean`** | Leap opens a module, strictly checks every new declaration without replacements, and commits (`build/driver.rs:3592–3646`, `worker.rs:707–768,3888–3894`). Already-imported declarations can be reused under the adoption rules below. |
| **Cached module repacked for new imports** | Leap checks new declarations and commits a fresh section on both sequential and parallel paths (parallel skips checking when all declarations are already available or empty; `build/checkpoint.rs:495–536,1983–2006,2084–2104,3822–3904`, `worker.rs:657–690,1839–1855`). Pre-existing files need the same producer check. |
| **Images saved during a build** | Trace every module used to build the image, including any prior image prefix. The worker calls `write_bootstrap` for intermediate and final images (`build/driver.rs:2036,2083`, `worker.rs:3437–3439,3953,4306–4334`), and every later copy must preserve those bytes. |
| **Local files and reused mappings** | Account for the user cache, workspace files, pre-build imports, any store readable by the worker, and files already mapped via `ROOT_IMAGE_CACHE` (`worker.rs:4447–4452`). Paths, build IDs, permissions, and matching hashes alone cannot establish provenance; unused files need no producer. |
| **Shipped libraries and downloads** | `release/build.sh:60` copies prebuilt toolchain libraries and `release/build.sh:94` (`bundle-programs`) bundles startup snapshots (`kernel.image` under `programs/snapshots/`, built by the release's `leap-elab` over `root/toolchain` via `bundle_toolchain_startup_snapshots` in `cli.rs`). `build/dependency_cache.rs:17–24,84–95` downloads from `LEAP_CACHE_URL` and checks server-supplied SHA-256 digests. |

Because Leap can import shipped and downloaded sections and load bundled startup snapshots without re-checking their declarations, the release builder or server must supply the output of compatible kernel runs, unchanged in transit. This applies equally to later builds reusing an earlier download.

### Reuse, import completion, and image publication

- **Reusing a declaration (stand-ins):** `check_stand_in_adoption` compares an incoming declaration against an imported copy (signature, kind, visibility, and bodies where required, including theorem proofs on replay; an imported theorem can also satisfy an axiom without exposing its proof). Because Leap keeps the already-installed declaration, its earlier check carries the guarantee (`meta/visible.rs:335–440`, `build/driver.rs:3552–3563,3633`, `build/checkpoint.rs:438–451,5925`).
- **Reusing a cached section:** After a private edit, Leap may select an earlier artifact after checking public, meta, and kernel interface digests, direct imports and flags, and manifest dependency hashes. Trace the selected section’s actual bytes to their producer even when both versions expose the same interface (`build/checkpoint.rs:336–347,2298–2310,4748–4755,4858–4881`, `build/interface.rs:1051,1095`).
- **Synchronous imports and takeover:** For a synchronous import, the client waits for a worker reply before recording installation; during worker takeover, the original worker forwards a user-cache import’s module index and hash before replying (`worker.rs:1123–1132,1167–1176,3760–3787`). On synchronous user-cache refusal, the build can roll back and rebuild from source (`build/checkpoint.rs:587–614`).
- **Packed-image index remapping:** With a packed image, `KernelSources::image_module` and `KernelSources::image_index` remap indices for `ImportSection` and `EnterRoot` (`worker.rs:151–163,1432,1496–1506`).
- **Pipelined async imports:** `import_section_async` and `import_cached_section_async` drain one reply at 256 (`MAX_IN_FLIGHT_IMPORTS`, `worker.rs:1143–1155`) and 16 (`worker.rs:1185–1196`) pending imports. The client saves the first `import_failure`, drains via `drain_ready` / `drain_imports` before barriers, and pipelines `import_section_async` / `begin_module_async` unless `pending`, `deferred_failure`, or `import_failure` is set (`worker.rs:1142–1158,1534–1560,2156–2207`, `build/driver.rs:907–916`, `build/checkpoint.rs:2671`).
- **Async bootstrap loads:** The client can start loading a bootstrap image via `load_bootstrap_image_async`, where `await_bootstrap_image` or `Worker::finish` consumes the reply through `finish_bootstrap` (`worker.rs:1298–1326,2196–2206`, `build/driver.rs:2109–2110`, `build/checkpoint.rs:1258–1259,1324–1326`).
- **Publishing an image:** `MultiProcess.ExternalStagingUnmodified` requires no other writer to modify a staged file before publication. The kernel serializes writes within a process, creates a fresh temporary file, and renames it into place (`kernel/src/snapshot.rs:49–90,119–140`).
- **Background and cache writers:** Background writers use distinct numbered destinations (`build/checkpoint.rs:2913,3182,3319`), and a cache writer holds exclusive directory access to write, link, or copy bytes (`build/cache.rs:203–219`, `build/checkpoint.rs:3441–3455,4504–4513,5098–5110`). Replacing a directory entry leaves already-mapped files intact.

## 5. Local process isolation

The worker verifies that clients connecting to its session sockets or sending cancellation messages have the same operating-system user ID. It keeps the file recording module-reuse permissions in a private directory and refuses to follow symbolic links when opening it (`worker.rs:2834–2864,3192–3196,3288,3539`). These checks are separate from the theorem, and the assumption against outside interference still applies.

## 6. What each result means

All four verdicts below depend on the conditions above, including the producer history of every dependency used in the run.

| Use | Result covered by the theorem under those conditions |
| --- | --- |
| **Kernel worker** | A checking reply covers the declarations the kernel actually accepted. A successful module commit returns the hash and bytes of that module’s kernel section. |
| **Build (`leap build` or `lake build`)** | Each published module contains the committed kernel section. A failed source build (including one suppressing a refusal diagnostic with `suppressElabErrors`) publishes no artifact. On success, inspect retained declarations since Lean code can catch exceptions or capture diagnostics, with any replacement checked separately. |
| **CLI (`leap`, `leap exe`, `--run-main`)** | Checking and building carry the same guarantee as a build. Running a checked program gives no guarantee about runtime behavior, and the standalone `leap-kernel` NDJSON reader (`read_and_check` in `kernel/src/main.rs`) is outside the claim. |
| **Language server** | For a completed document version, the editor receives checking diagnostics for submitted declarations, and an error-free result covers that version’s retained declarations. The server publishes no compiled module. |

### Worker replies, batch submission, and error reporting

- **Worker replies:** The worker checks each permitted replacement separately and keeps it only on success, recording either the accepted replacement or its absence on refusal. Strict checking allows no substitutions, and a rejected commit rolls back the module (`worker.rs:3882–3894,4135–4154,4200–4216,4270–4282`).
- **Submitting a build:** Leap queues new declarations (`meta/visible.rs:278`); forgetting an already-declared name errors (`core.rs:1085–1089`). Each command submits queued names still in the environment. At module end, Leap submits its own constants (filtering adopted imports via `is_own_const`), waits for the worker, and handles outstanding refusals before writing the module; the worker skips entries already confirmed or refused (`build/driver.rs:2601–2619,2634–2636,2658–2716,2782–2794`, `worker.rs:2394–2400`).
- **Batch checks:** Every refusal is added to the build’s error list before diagnostic formatting, and `refusal_fallback` installs the checked replacement or removes the entry (`elab/log.rs:513–544,596–610`). Any reporting error or nonempty refusal list fails the source build before publication, even if Lean suppresses the diagnostic due to a synthetic `sorry` (`build/driver.rs:2615–2619,2634–2636,2700–2706,2726–2729`).
- **Forwarded commands:** When Lean code runs a sub-command, Leap can drain refusals for that command’s declarations early so the batch reporter never sees them (`elab/lean_meta/boundary.rs:2977`, `core.rs:908–913`, `worker.rs:1012–1016,4061–4064`). The command reporter applies the same replacement rule and emits a plain kernel error if structured reporting fails or the command’s own log remains error-free (inherited errors do not count); surrounding commands like `#guard_msgs` can capture messages (`elab/log.rs:190,550–594`).
- **Caller suppression:** Forwarded commands inherit `suppressElabErrors`, marking added declarations so replacements apply without logging diagnostics (`elab/lean_meta/boundary.rs:2843,2860,2881`, `elab/log.rs:618–624`). Whenever reporting adds no error to the command’s log, Leap saves the reason separately and passes it back to the enclosing command when restoring the log (`elab/log.rs:568–594`, `elab/lean_meta/messages.rs:484–490`).

### Synchronous checks, capture, and build failure

- **Synchronous checks (`Elab.async false`):** A refused `addDecl` throws an exception; Leap records the reason and `MessageData` object (`elab/lean_meta/kernel_exception.rs:352–391`, `elab/initialize.rs:215`, `elab/lean_meta.rs:6056–6061`) and recognizes it (up to wrapper depth 16) in `Lean.Elab.logException` and error-level `Lean.logAt`, saving the reason when `hasSyntheticSorry` is true or outermost `MessageData.hasTag` is false (`elab/lean_meta/boundary.rs:4418–4423`, `elab/lean_meta/messages.rs:960–1057`).
- **Forwarded synchronous refusals:** A forwarded command logging a synchronous refusal directly under `suppressElabErrors` records the reason before calling the caller’s logger (`elab/lean_meta/boundary.rs:2904–2914,2968–2977`, `elab/lean_meta/kernel_exception.rs:257–278`).
- **End of command:** If a command has no other errors, Leap adds separately recorded reasons to build errors; uncaught error exceptions without a logged error also fail the build (`elab/log.rs:486–506`, `build/driver.rs:2534–2544,2556–2569`).
- **Suppression and recovery tests:** [runtime.rs](../../../leap/tests/checkpoints/runtime.rs) tests both a [synthetic `sorry`](../../../leap/tests/fixtures/suppressed_kernel_refusal_fails_build.lean) and `suppressElabErrors` (sync and async): messages show no error, yet the build fails with no output artifact or user-cache entry (unlike stock Lean, which writes the replacement axiom under `suppressElabErrors`).
- **Capturing logged errors:** When the command reporter logs an error, no separate reason is recorded; restoring the log removes later entries and updates the error count (`elab/lean_meta/messages.rs:1061–1082`, `elab/log.rs:208–214`). In the [capture test](../../../leap/tests/checkpoints/runtime.rs#L556), `#drop_bad` and `#guard_msgs` succeed (sync and async) and `#print axioms suppressedRefusal` lists `suppressedRefusal` itself.
- **Caught exceptions:** In [environment.rs](../../../leap/tests/checkpoints/environment.rs), [caught_kernel_refusal.lean](../../../leap/tests/fixtures/caught_kernel_refusal.lean) catches the exception so the module builds, and [caught_kernel_refusal_use.lean](../../../leap/tests/fixtures/caught_kernel_refusal_use.lean) distinguishes `kernelProbeBad` (axiom of its own name) from `flippedRetried` (no axioms).
- **Failed source builds:** Only successful source builds populate the source cache. Without a reference build, Leap discards a failed module and blocks importers; with a reference build permitting substitution, it rolls back and tries a stand-in (making it available to importers while keeping the original failure and nonzero exit; `build/driver.rs:1246–1309,1338`, `cli.rs:3737–3742,3802,5724–5753,5773–5775,5801,5826–5831,5993–6016`).
- **Running a target (`--run-main`):** `--run-main` runs the same checks, can execute a target that passed checking before any stand-in replaces it (even if it differs from the reference build), and skips failed targets (`build/driver.rs:1267–1271,3931–3935,4153`, `cli.rs:7622–7641,7719`).

### Language server diagnostics and edits

- **Pipelined checking:** The server marks each command in progress and pipelines at most one `pending_kernel` batch behind elaboration (commands with no queued declarations pass without draining at `build/lsp_env.rs:1848–1854`). Before submitting the next command’s declarations, serving an interactive request, or finishing input, it drains via `drain_pending_kernel!` and attaches refusal diagnostics to that command’s snapshot (`build/lsp_env.rs:1523–1589,1658–1687,1831–1973`).
- **Cancellation and end-of-input:** The three `Cancelled` branches take `pending_kernel` and attempt rollback without calling `drain_pending_kernel!` (`build/lsp_env.rs:1594–1601,1649–1656,1814–1823`). With pending `begin_module_async` or `import_section_async` imports, end-of-input calls `flush_imports` (`build/lsp_env.rs:1639,1658–1662`) before draining remaining declarations.
- **LSP reporting:** Separately recorded refusals report as plain errors when no other unreported error exists, and uncaught command errors missed by logging are handled (`elab/log.rs:408–417`, `build/lsp_env.rs:1760–1780`). Remaining unsuppressed refusals produce error diagnostics (falling back to plain text), and forwarded commands / caller suppression apply the same rules as builds (`build/lsp_env.rs:1604–1703,1826–1973`, `elab/log.rs:449–482,550–594,618–624`).
- **Waiting for completion:** Wait for the file’s progress indicator to clear or `textDocument/waitForDiagnostics` to finish for the requested version (`lsp/worker.rs:814–819,942–948`).
- **Edits and prefix retraction:** After an edit, the server restores the unchanged prefix (including suppressed messages), first trying `rollback_to_command` (`Request::Retract`) to keep checked prefix layers when the prefix hash matches, and falling back to `rollback_module`, `begin_module`, and resubmitting the prefix (discarding the new refusal list) if there is no checkpoint or rollback returns `false`, while `Err` propagates (`build/lsp_env.rs:1386–1407`, `worker.rs:1638–1706`). The verdict for that prefix rests on the original checks and saved diagnostics.
- **LSP cancellation and build imports:** Cancellation rolls back to the last completed, non-pending command (`snap_idx.saturating_sub(1)` when `pending_kernel` is active) and leaves the interrupted version unfinished (`elab/app.rs:499,539`, `build/lsp_env.rs:1368–1408,1491–1512,1649–1657,1814–1823`). Libraries loaded from the build directory still require §4 provenance (`build/lsp_env.rs:526–544`).
