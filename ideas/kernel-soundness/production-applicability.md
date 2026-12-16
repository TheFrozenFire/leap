# What Leap’s kernel guarantee covers

Leap translates source text into declarations, such as definitions and theorems. A separate process, the **kernel worker**, checks those declarations. For each module it can commit the declarations it accepted and return a sequence of bytes called the **kernel section**. Leap stores this section alongside other data in a compiled module file (a `.leap` artifact).

**A successful build can contain a checked replacement for a declaration the kernel refused.** For example, the worker can accept an axiom in place of a failed proof. The guarantee follows what the kernel accepted. A successful exit alone cannot establish that every original proof passed or that a theorem uses no axioms.

The theorem for a single checking session (`kernel_sound`) concerns calls within that session. The theorem for builds (`kernel_sound_dag`) follows the declarations across sessions, imports and saved copies of kernel state. Each use points back to an earlier run that produced the data. Together these links form a directed acyclic graph, or DAG.

## When the guarantee applies

The source checks below support [four uses of the kernel](#6-what-each-result-means), subject to four conditions.

1. Complete the proofs the build theorem depends on. In particular, the [inductive declaration proofs](stateful-layer-m3-inductive.md#open-proofs-behind-the-checked-block) contain unfinished steps. Until those steps are proved, the result is conditional.
2. Trust the Rust compiler and the [assumptions about the computer and operating system](stateful-layer-premises.md). The theorem allows another outcome, `HasBlake3CollisionM6`, where different inputs have the same BLAKE3 hash. The soundness conclusion requires ruling out that outcome.
3. Assume outside actors leave Leap’s files and processes on the machine alone. Leap itself must still preserve the bytes it uses.
4. Trace every import and every load of saved kernel state to the exact bytes produced by a compatible earlier kernel run (§4). This includes local files, the libraries shipped with Leap and downloads reused in later builds. For distributed files this requires trusting their production and delivery, even on a machine that builds offline.

## 1. Which sources and calls the check covers

Paths to application source files are relative to `elab/src/`. The file references below use the revision recorded in the `Production-source` field of the commit that records the source check. From the repository root, print that revision with

```sh
git log -1 --no-merges --grep='^Production-source: ' --format='%(trailers:key=Production-source,valueonly)' -- ideas/kernel-soundness/production-applicability.md
```

For a release, compare that revision with the release sources under `kernel/`, `elab/` and `release/build.sh`. Check any changes that affect the evidence below and issue the four verdicts for that release. The [deployment checks](stateful-layer-plan.md#deployment-coverage) and [list of kernel operations](stateful-layer-m6.md#1-call-alphabet-and-release-coverage) give the criteria.

| Question | Source check |
|---|---|
| Is this the kernel represented in the proof? | `kernel/verification/audit/check-image.py` compares the Rust sources, package description, locked dependencies and build script with `Generated.stamp`, the record of the translation into Lean. All 20 packages in `kernel/Cargo.lock` match `elab/Cargo.lock` by version, source and checksum. Building the whole application enables additional dependencies for `cc` (`jobserver` and `libc`), `bytemuck` (`bytemuck_derive`) and `num-bigint` (`serde`). The system interface library `leap-sys` also uses `rustix` 1.1.6. |
| Do the build settings agree? | `release/build.sh:50–56` selects the 64-bit x86 build and the `measure` settings, which inherit termination on panic from `release`. The kernel’s `diagnostic` feature is off (`elab/Cargo.toml:31,42–54`). Debug assertions and overflow checks are off as in `kernel/verification/aeneas/translate.sh`. |
| Which code calls the kernel? | The five application files are `build/checkpoint.rs`, `build/driver.rs`, `kernel.rs`, `kernel/report.rs` and `kernel/worker.rs` under `elab/src/`. The first two only use the helper that computes a file path. Direct local checking is test-only (`kernel/worker.rs:420–424`). The worker runs the production checks. |
| Are the calls modeled? | Of the 41 operations used, 26 are in `Call`, the proof’s list of session operations, and 15 in `CallM6`, its list of module operations. `name_text` is unused. `term_counts` and the unmodeled `Input::count` are test-only. Seven helpers handle paths (`snapshot::path`), spelling (`is_special_name`), universe arguments (`universe_args`, `UniverseArgs::as_slice`), diagnostics (`Error::exception`, `Error::provisional_constants`) and checking limits (`with_limits`). |

## 2. Code outside Rust’s automatic memory checks

The kernel and application forbid unsafe Rust (`kernel/Cargo.toml:13`, `elab/Cargo.toml:38`). The worker uses `mimalloc` to allocate memory. Leap’s own code that bypasses Rust’s checks on this path is in `leap-sys`, the library that calls operating system and runtime functions. Here and below `worker.rs` means `elab/src/kernel/worker.rs` unless otherwise specified.

| Operation | Why it preserves the kernel’s data |
|---|---|
| Lean runtime | The binary includes Lean’s runtime, but the worker starts at `elab/src/main.rs:64` and decodes requests into an empty store. It never opens the application’s mapped modules, calls native Lean code or runs Lean callbacks. The shared storage functions in `env.rs:596–656` are for the process building multiple modules. |
| Memory allocation and process control | The worker sets allocator options, releases memory and writes profiling data before exiting. It sets process restrictions and checks its parent. These functions receive no references to kernel data (`main.rs:58`, `worker.rs:4243–4277`, `elab/leap-sys/src/{allocator,process}.rs`, `elab/leap-sys/src/{allocator,profile}.c`). |
| Reading large files | A memory mapping lets the worker read an image directly from a file. `map_immutable` opens a read-only mapping (`artifact.rs:348`, `worker.rs:4199`). `release_mmap_pages` lets the operating system discard clean pages and read them again. The backing file must keep the same bytes through the last read by every user, including users of a shared mapping (§4). Recovery shortens only the status and trace logs (`build/recovery.rs:289–311`). |
| Measurement and scheduling | `elab/leap-sys/src/perf.rs` reads counters into local variables. `yield_to_zygote` lowers the session thread’s scheduling priority (`build/recovery.rs:564`, `worker.rs:3229`, `elab/leap-sys/src/uv.rs`). Neither operation accesses kernel data. |

## 3. Who owns each checking session

The proof describes permitted executions in `Runs` for one session and `RunsM6` for modules. The following checks connect these descriptions to the worker.

**Calls and replies.** The main connection and each additional session have their own thread. Each thread owns its kernel state and handles requests in sequence. A call returns to the thread that made it. Rust enforces exclusive access during changes, and a panic stops the process. The listeners for new sessions and cancellation do not operate on a session’s kernel state (`worker.rs:2318,2930,3023,3278–3297`).

**Background checks.** Each connection has a group of checking threads called a pool. The worker keeps a handle to the pool for the life of the process. It copies that handle into the kernel input before use (`worker.rs:2413,2901–2917,3225,3418,4108`). An idle thread can keep its own handle even when an input is discarded. A checking thread runs one task at a time and sends the result on that task’s reply channel (`kernel/src/parse/checkers.rs:30–55,132–175`).

**Cancellation.** Each thread records its connection in thread-local storage, so `with_limits` reads the correct cancellation flag for each batch. The worker clears the flag before reuse, and the listener sets it for the selected connection. The kernel observes cancellation when it checks the flag (`worker.rs:2915–2951,3001,3416,3717,3756,3939`, `kernel/src/limits.rs:45–46`).

**Creating and ending sessions.** When a build or editor process creates a child, the child leaves the inherited connection alone and opens its own (`build/driver.rs:768`, `build/checkpoint.rs:1064`, `lsp/template.rs:163–171`, `build/lsp_env.rs:820–840`). On retirement the main worker drops its kernel before waiting for active sessions. A session cannot retire the main worker. On a quit request or a closed connection the main worker exits without running the kernel’s destructor (`worker.rs:2446–2467,3300`).

**Sharing state.** The worker freezes a checked state so multiple sessions can start from it. Each gets its own working input. The sharing test counts references to the cache of decoded pages, independently of the underlying file (`kernel/src/storage/page_cache.rs:72–88`). A background image writer gets its own input from the frozen state. The worker counts the writer as active until it finishes. Its helper thread only releases clean pages and finishes before the writer exits (`worker.rs:2966–2988,3140–3213`).

## 4. Where the bytes came from

Leap can import a module’s kernel section or load an **image**, a file containing the kernel state after checking several modules. The proof calls the links back to earlier runs `DagWiring`. Each successful import needs an earlier successful commit with the same bytes and hash (`importMatch`). Each successful image load needs an earlier successful image write with the same bytes (`snapshotMatch`). Follow the links through every earlier run at the same kernel revision, including the modules used to make each image. The collision alternative applies only after establishing these links.

| Source | How to identify the producer |
|---|---|
| A module built from source | `build/driver.rs:3651–3658,3711–3733` writes the kernel section returned by `commit_module`. If the file already exists under its content hash, the bytes actually read from that file still need a matching producer (`artifact.rs:282`). |
| A module converted from Lean’s own compiled file (`.olean`) | Leap can use this module in place of a local build. It calls this a **stand-in**. It starts a module, strictly checks new declarations without replacements, then commits the module (`build/driver.rs:3281–3335`, `worker.rs:691–752,3624–3630`). A declaration already available from an import can be reused under the rules below. |
| A cached module packaged for a different set of imports | Leap checks the new declarations and commits a fresh kernel section. Both the sequential and parallel paths store the returned bytes. The parallel path sends no check request when all declarations are already available or the list is empty (`build/checkpoint.rs:445–486,1840–1863,1937–1957,3641–3723`, `worker.rs:641–674,1686–1702`). Existing files require the same producer check as source builds. |
| Images saved during a build | Trace the modules used to build the image, including a prefix loaded from a prior image. The worker calls `write_bootstrap` for intermediate and final images (`build/driver.rs:1801,1848`, `worker.rs:3180–3182,3689,4042–4070`). Each later copy must preserve the bytes. |
| Local files and reused mappings | Include the user cache, workspace files, imports before a build starts, and any store the worker has permission to use. For a root image reused from `ROOT_IMAGE_CACHE`, follow the file already mapped in memory (`worker.rs:4177–4182`). Paths, build identifiers, permission records and matching hashes alone cannot establish the history. Unused files need no producer. |
| Shipped libraries and downloads | `release/build.sh:60` copies the toolchain’s prebuilt libraries into the release. `build/dependency_cache.rs:17–24,84–95` downloads libraries from the configured server (`LEAP_CACHE_URL`) and compares the archive with a SHA-256 checksum from that same server. Leap can import these sections without checking the declarations again. The release builder or server must supply the output of compatible kernel runs, unchanged in transit. This applies to later builds that reuse an earlier download. |

**Reusing a declaration.** For a stand-in, `check_stand_in_adoption` compares the incoming declaration with one already installed from an import. It checks the signature, declaration kind and permitted visibility. It compares bodies where required, including theorem proofs on replay. An imported theorem can supply a requested axiom without exposing its proof. Leap stores the installed declaration, so the earlier check of that declaration supplies the guarantee (`meta/visible.rs:335–440`, `build/driver.rs:3241–3252,3322`, `build/checkpoint.rs:392–405,5588`).

**Publishing an image.** The proof requires the file being written to stay unchanged by other writers until publication (`StagingUnmodifiedM6`). The kernel serializes writes within a process, creates a fresh temporary file and renames it into place (`kernel/src/snapshot.rs:49–90,119–140`). Background writers use distinct numbered destinations (`build/checkpoint.rs:2750,3019,3141`). A cache writer holds exclusive access while publishing a directory. It can write an image directly, link an existing file or copy its bytes into that directory (`build/cache.rs:125–140`, `build/checkpoint.rs:3260–3274,4302–4311,4794–4806`). Replacing a directory entry leaves an already mapped file intact.

## 5. Local process isolation

The worker checks that clients connecting to its session sockets and sending cancellation messages have the same operating system user ID. It keeps the file recording permissions to reuse modules in a private directory and refuses to follow a symbolic link when opening it (`worker.rs:2577–2607,2935–2939,3031,3282`). These checks are separate from the theorem. The assumption about outside interference still applies.

## 6. What each result means

All four cases require the conditions above, including the history of every dependency used by that run.

| Use | Result covered by the theorem under those conditions |
|---|---|
| Kernel worker | A checking reply concerns the declarations actually accepted. A successful module commit returns the hash and bytes of that module’s kernel section. |
| Build (`leap build` or `lake build`) | For a successful build, the kernel section of a published module contains the committed result. A refused declaration may have been replaced or omitted. |
| Command line (`leap`, `leap exe`, `--run-main`) | Checking and building carry the same guarantee as a build. Running a checked program gives no guarantee about its runtime behavior. The standalone `leap-kernel` reader for line-delimited JSON (`read_and_check` in `kernel/src/main.rs`) is outside the claim. |
| Language server | For a completed document version, the editor receives the checking diagnostics for the submitted declarations. An error-free result concerns that version’s retained declarations. The server publishes no compiled module. |

**Worker replies.** The worker tries each permitted replacement in a separate check and keeps it only on success. A refusal records the replacement or its absence. Strict checking permits no such substitutions. A rejected commit rolls back the module (`worker.rs:3618–3630,3871–3890,3936–3952,4006–4018`).

**Submitting a build.** Leap queues new declarations for checking (`meta/visible.rs:278`). It can forget an unsubmitted declaration, but forgetting one already declared in the kernel raises an error (`core.rs:1050–1054`). Each command submits the queued names still in the environment. At module end Leap submits the full list of constants, waits for the worker and processes any outstanding refusals before writing the module. The worker skips entries already confirmed or refused (`build/driver.rs:2351–2406,2471–2483`, `worker.rs:2154–2160`).

**Reporting refusals.** A reporting error or a nonempty list of refusal messages fails the build (`build/driver.rs:2321–2325,2389–2393,2415–2418`). Two cases can leave that list empty. A command with missing syntax can suppress further errors after a parse error. Lean can also suppress a message containing a placeholder proof inserted during error recovery, called a synthetic `sorry`, when the worker accepted a replacement. For an affected entry, `refusal_fallback` installs the checked replacement or removes the entry (`elab/log.rs:420–450,482–509`). Parse errors have their own failure path (`build/driver.rs:2166–2175,2205`). The verdict does not assume that every synthetic `sorry` produces a separate error.

**A failed source build.** Only a successful source build records its output in the source cache. Without a reference build Leap discards a failed module and blocks its importers. With a reference build, when the driver allows substitution, it rolls back the transaction and attempts to install a stand-in. Success makes the stand-in available to importers. The original failure remains in the build report and causes a nonzero exit (`build/driver.rs:1087–1137,1166`, `cli.rs:3492,5133,5356–5364`).

**Running a target.** The command line uses the same checks. `--run-main` can run a target that passed checking but differs from the reference build. It runs before any stand-in replaces that target and skips failed targets (`build/driver.rs:1096,3623`, `cli.rs:2107,4186,4248`).

**Editor diagnostics.** The language server marks a command as in progress, submits its declarations and waits for checking before saving the command’s state. It emits an error for each unsuppressed refusal, using plain text if formatting fails. Suppression for incomplete syntax follows the parse diagnostic. The server applies the same replacement or removal rule to the affected entries (`build/lsp_env.rs:1291–1358,1470–1542`, `elab/log.rs:348–380,506`). Wait for the file’s progress indicator to clear or for `textDocument/waitForDiagnostics` to complete for the requested version (`lsp/worker.rs:831–836,934–940`).

**Edits and cancellation.** After an edit, the server restores the saved state, including which messages were suppressed. When it restarts the module it resubmits the unchanged prefix and discards the new refusal list. The verdict for that prefix rests on the original checks and the diagnostics saved with each command, which the editor receives again. Cancellation rolls back to a completed command and leaves the interrupted version unfinished (`elab/app.rs:499,539`, `build/lsp_env.rs:1132–1171,1254–1287,1336–1340,1461–1466`). Libraries the editor loads from the build directory still require the earlier runs in §4 (`build/lsp_env.rs:520–538`).
