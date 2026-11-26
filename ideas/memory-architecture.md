# Memory architecture

A full build's peak memory, all of its Pss with mapped files included, must be at or below stock's `lake build` of the same project on the same machine, and the design must not give up speed it does not have to. This is where the memory of a full 8-lane build goes and the architecture that brings it under stock's.

## Where it goes

The census measures full builds on one xlarge (AMD EPYC 9455, 16 cores, 31 GiB), on CPUs 0-7, with the measured build. `bench/memory-census/run.sh P` runs it: it samples every process's smaps every 5 s, compares the lanes' page frames with the zygote's, and logs each startup phase's resident memory. `stock.sh P` measures stock's cold `lake build` against the pinned built dependencies the same way. The table gives the peak sample's Pss in GiB; wall times are from runs without the page-frame comparison, which slows a build.

| | Aeneas | CompPoly | CompStark |
|---|---|---|---|
| **ours: peak Pss** | **12.1** | **16.2** | **17.8** |
| lanes' private anonymous memory (8 lanes) | 8.1 | 10.1 | 10.6 |
| kernel workers' heaps (8) | 1.35 | 2.4 | 2.9 |
| zygote heap, shared by the lanes | 0.2 | 0.2 | 0.2 |
| mapped files | 2.1 | 2.9 | 3.7 |
| wall time | 118 s | 90 s | 161 s |
| **stock: peak Pss** | **4.75** | **6.83** | **10.33** |
| lean processes' heaps | 3.6 | 5.1 | 8.2 |
| lake's heap | 0.15 | 0.16 | 0.26 |
| mapped .olean files and libraries | 0.85 | 1.35 | 1.65 |
| wall time | 147 s | 202 s | 222 s |

The mapped files at the peak, Pss in GiB (the largest mapping's size in brackets):

| | Aeneas | CompPoly | CompStark |
|---|---|---|---|
| dependency set's kernel image, by the 8 kernel workers | 0.65 (0.76) | 1.07 (1.24) | 1.44 (1.80) |
| dependency set's module artifacts | 0.43 (0.91) | 0.64 (1.28) | 0.85 (1.73) |
| term index | 0.17 (0.17) | 0.33 (0.33) | 0.60 (0.61) |
| native code | 0.22 | 0.20 | 0.17 |
| dependency set's elaborator snapshot (nodes, names, constants) | 0.21 (0.44) | 0.25 (0.78) | 0.31 (1.11) |
| the build's own artifacts | 0.14 | 0.21 | 0.10 |
| Lean core's .olean images | 0.22 | 0.12 | 0.16 |

What the numbers say:

- **Lanes keep what they built and restored.** Each lane's private memory grows module after module and is never given back. Aeneas: 0.3 GiB per lane after the fork, 0.9 GiB at the end. CompStark: up to 2.4 GiB in the lanes that build its heavy modules. One process building all of Aeneas alone (one lane) grows from 0.67 to 2.0 GiB and peaks at 2.7 GiB. That is 1.35 GiB of retained per-module state over 270 modules, plus a heavy module's working set. Eight lanes retain 5.2 GiB: every lane restores the project modules it imports from the others into its own heap (66-400 modules per lane, 37-72 M instructions each).
- **The lanes copy half the zygote's heap.** The zygote's heap is 0.41-0.52 GiB at the fork. Comparing page frames, each lane has written, and so copied, 0.15 GiB of it after 11 s and 0.22-0.23 GiB by the end: 1.8 GiB across 8 lanes. The page map cannot tell reference-count writes from the lane's other writes to imported state.
- **A kernel worker's heap is its view of the dependency set, not its imports.** Each of the 8 workers holds 0.15-0.36 GiB. The kernel's own counters put project modules' rows at 2.5 MB, its NbE stores' live tables at under 1 MB, and decoded image pages at 33 MB. The views' per-declaration registry (354k owners and declaration rows, built when the bootstrap registry is read) is the next candidate; the rest is not accounted for yet.
- **The kernel image is the largest mapping and is mostly resident.** Each worker has about 80% of it resident. The dependency set's terms are mapped in two forms: the kernel's image, almost fully touched, and the elaborator's snapshot, of which 15-30% is touched. The artifacts are about half touched. The term index is fully resident.
- **Stock pays per module, not per lane.** A lean process lives for one module. It maps its imports, builds its import tables and the module's state in its heap, and exits. Stock's peak is the sum of the modules running at one instant. At Aeneas's peak that is one process with 3.6 GiB.
- **What demands pages.** Page faults in the one-lane Aeneas build with page returns disabled, so each page faults once at its first use (`faults.sh`, in a build whose allocator and term store return no pages):

  | Area | Share |
  |---|---|
  | Lean runtime: objects, non-exclusive array copies, Lean code such as bv_decide's AIG and LRAT passes, the interpreter, regions | ~35% |
  | Terms (interning, instantiate, local tables) | 15% |
  | Meta-layer state and handles | 9% |
  | Elaborator | 4% |
  | Discrimination trees | 3% |
  | Environment maps | 2% |
  | Names | 2% |
  | Unattributed | 17% |

  In the 8-lane builds with page returns on, terms are 36% of all faults, because the term store's local slabs are released after each declaration and faulted in again. In CompStark, the kernel's checking threads' NbE working memory is 12%. A build touches about five times its peak in total: most memory is short-lived churn, and the peak is decided by what lives long.

So the gap to stock is structural, not a leak to find. Eight long-lived lanes each accumulate every module they touch, and each of eight kernel workers rebuilds its own view of the same dependency set. Stock's processes live for one module.

## Options

**(a) Imported state as read-only, mapped, persistent objects, shared by every lane.** The dependency set already is mostly this: its snapshot, kernel image and artifacts are mapped, and lean-rt treats objects with reference count 0 as persistent, so reference counting skips them, as stock's compacted regions do. What is not shared:

- The zygote's heap: the import tables and Lean objects built at startup.
- Every project module a lane imports from another lane. It is replayed into the importing lane's heap.

Carrying this to the end means three things:

- Mark the zygote's imported Lean objects persistent before the fork.
- Import a module another lane built by mapping its artifact: its term section as a segment of the term store, its entries region as persistent objects (module-artifacts.md describes this).
- Keep the replayed elaboration data in mapped tables, not per-process maps.

- Memory: removes most of the 1.8 GiB of copied zygote pages, and most of the restored modules' retained heap, about 4 of Aeneas's 5.2 GiB.
- Mapped side: adds what the imported segments map and touch. They replace heap copies of the same terms, so the net is negative as long as a lane touches less than it copies today.
- Speed: a gain. Restoring by mapping replaces 37-72 M instructions of ingest per module, 7-10% of a build's instructions.
- Work: large, across the artifacts worker (format, term-section import), the LLVM worker (persistent objects in the runtime and native code) and meta (extension states).
- It does not remove a lane's own retained state.

**(b) Per-module state freed at module boundaries, or lanes that do not outlive a module.** Two forms:

- Freeing per-module state inside a long-lived lane needs every subsystem to tell what a later module needs from what it does not. Every miss is silent growth.
- A process per module, forked from the zygote, exits after writing its artifact and so retains nothing by construction. Its peak is the sum of the modules running at one instant, as stock's is, but on one shared import.

The second form depends on (a). Today each module would replay its whole project closure, about 100 modules at 37 M instructions each for a late Aeneas module, roughly 1 T instructions per build against today's 0.9 T. With import by mapping, the per-module cost is the fork, the faults on the zygote pages it touches (with persistent imports, only its own writes) and the per-process index entries of its imports. The index is the open question: the term store is hash-consed, and every process needs index entries for the terms it can reach (module-artifacts.md). Building them for a module's whole closure on every fork must cost much less than the replay it replaces. Otherwise the index itself has to be shared: built into the artifacts or the dependency set's image, read in place.

- Memory: removes the retained growth, 1.35 GiB in one lane and 5.2 GiB in eight for Aeneas, and the per-lane baseline. What remains is the shared import plus the working sets of the modules running at the peak. On one lane those spike 0.1-0.7 GiB above baseline for Aeneas, much less than stock's 3.6 GiB process.
- Speed: costs the warm per-lane caches (stock has none either) and adds a fork per module. It gains what restore costs today.
- Work: medium on top of (a). The scheduler forks from the zygote instead of feeding long-lived lanes. Crash recovery, retirement and memory admission become per module, which they already partly are.

**(c) One multi-threaded process sharing one immutable import.** Memory is the best of the three: one import, no copy-on-write, per-thread module state freed with its thread. The costs:

- The runtime's reference counts are not atomic, so objects reachable from two threads have to be marked for atomic counting, as Lean does. The import being persistent covers the large part.
- The elaborator's process-global state has to become concurrent or per-thread: the term store and its hash-cons index, names, caches.
- One crash or a stack overflow in any module ends the build, where today a lane dies alone and its modules are rebuilt.
- Speed: potentially the best (no forks, shared caches), but every shared structure's synchronization costs on the hot paths.
- Work: the largest by far, across every subsystem, with no intermediate state that ships.

A shared kernel for all lanes is (c) on the kernel side alone. It would need the kernel's single journal (checkpoints, tentative layers, module rollback) split per open module: the deepest part of the kernel's proof model. It is not proposed. The kernel's share is reached through the views and the image instead (step 2).

## Proposal

(a) then (b) as a process per module, in steps that each land and are measured with the census:

1. **Persistent imports** (the LLVM worker for the runtime, meta for the extension states). Mark the zygote's imported Lean objects persistent before the fork. The census's page-map comparison measures the copied pages with marking on and off.
2. **The kernel's view of the dependency set, shared** (the kernel session's kernel-api worker, with build-speed). The views' per-declaration registry goes into the dependency set's kernel image as mapped tables, read in place as its name and declaration indexes already are. That leaves each worker with decoded pages and its own modules. The image's residency, 80% in every worker, is measured first: does loading touch it, or do the checks?
3. **Import a lane's module by mapping its artifact** (the artifacts worker), with its entries region persistent. Measure restore instructions, lane heap per imported module, and the mapped pages the import touches.
4. **A shared term index for imported segments** (the artifacts worker and build-speed), if step 3's per-process index entries are a large share of a module's import cost.
5. **A process per module from the zygote** (build-speed), once a module's import costs a small fraction of its elaboration. Lanes become the scheduler's eight slots, and nothing outlives its module.

Expected totals at the peak, in Pss GiB. "Mapped" assumes step 2 brings the kernel image's residency down to what the checks reach and step 3 adds no more than it replaces. "Heap" is the shared import plus the 8 concurrent modules' working sets and index entries, plus the kernel workers:

| | mapped | heap | total | stock |
|---|---|---|---|---|
| Aeneas | 1.7-2.2 | 2.0-2.5 | 3.7-4.7 | 4.75 |
| CompPoly | 2.5-3.0 | 3.0-3.5 | 5.5-6.5 | 6.83 |
| CompStark | 3.0-3.6 | 4.5-6.0 | 7.5-9.6 | 10.33 |

The heap column rests on one-lane working sets measured only for Aeneas. CompStark's heavy modules (2.4 GiB lanes today) can put several GiB in one module's working set, and whether eight of them run at once decides its range. Aeneas's upper end meets stock's with no margin: its share of mapped files has to come down too. The kernel image and the term index, both almost fully resident, are the candidates.

Option (c) is not proposed: it reaches the same memory as (a)+(b) at the largest cost and loses per-module crash isolation.

## Open measurements

- Each module's working set, its peak above the process's baseline, per project, from a one-lane build's samples. The heap estimates rest on it.
- How many of the lanes' copied zygote pages are reference-count writes (step 1, marking on and off).
- The kernel worker's heap in bytes: the views' registry, the NbE stores' capacity after `clear()`, and what remains. And what keeps 80% of the kernel image resident in each worker (step 2).
- Index-entry instructions and bytes, and mapped pages touched, per imported module under step 3.
