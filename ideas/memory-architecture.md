# Memory architecture

A full build's peak memory must be at or below stock's `lake build` of the same project on the same machine, and the design must not give up speed it does not have to. This is where the memory of a full 8-lane build goes today and the architecture that brings it under stock's.

## Where it goes

Full builds on one xlarge (AMD EPYC 9455, 16 cores, 31 GiB), CPUs 0-7, measured build, main at c8f7eacc6, which includes the dependency set's startup fix. The census (`bench/memory-census` on branch `memory-census`) samples every process's smaps every 5 s. These are the peak sample's Pss in GiB. Stock's `lake build` was measured the same way: cold, against the pinned built dependencies.

| | Aeneas | CompPoly | CompStark |
|---|---|---|---|
| **ours: peak Pss** | **11.8** | **16.8** | **17.9** |
| lanes' private anonymous memory (8 lanes) | 7.7 | 10.6 | 10.6 |
| kernel workers' heaps (8) | 1.3 | 2.4 | 2.9 |
| zygote heap, shared by the lanes | 0.2 | 0.2 | 0.2 |
| mapped files: dependency-set snapshot and kernel image, artifacts, term index, Lean images, native code | 2.0 | 2.8 | 3.7 |
| wall time | 118 s | 90 s | 161 s |
| **stock: peak Pss** | **4.75** | **6.83** | **10.33** |
| lean processes' heaps | 3.6 | 5.1 | 8.2 |
| lake's heap | 0.15 | 0.16 | 0.26 |
| mapped .olean files | 0.7 | 1.2 | 1.5 |
| wall time | 147 s | 202 s | 222 s |

What the numbers say:

- **Lanes keep what they built and restored.** Each lane's private memory grows module after module and is never given back. Aeneas: 0.3 GiB per lane after the fork, 0.9 GiB at the end. CompStark: up to 2.4 GiB in the lanes that build its heavy modules. One process building all of Aeneas alone (one lane) ends at 2.0 GiB and peaks at 2.7 GiB. That is 1.35 GiB of retained per-module state over 270 modules, plus a heavy module's working set. Eight lanes retain 5.2 GiB: every lane restores the project modules it imports from the others into its own heap (66-400 modules per lane, 37-72 M instructions each).
- **The fork is cheap but not free.** The zygote's heap at the fork is 0.4-0.5 GiB after the startup fix. A lane still shares 0.19-0.29 GiB of it at the peak, so it has copied or freed the rest by writing to those pages. That costs at most about 0.3 GiB per lane. Some of it is reference-count and free-list writes on imported objects; the census cannot separate those from the lane's own writes without a page-map comparison.
- **One kernel worker per lane** costs 0.17-0.36 GiB each. Each maps the dependency set's kernel image, which is shared and clean: 4.7-10.6 GiB resident across them, 0.65-1.4 GiB Pss.
- **Mapped files are cheap.** Their pages are clean and shared, and the cgroup's anonymous peak, which validation measures, does not count them. Stock maps its .olean files the same way.
- **Stock pays per module, not per lane.** A lean process lives for one module. It maps its imports, builds its import tables and the module's state in its heap, and exits. Stock's peak is the sum of the modules running at one instant. At Aeneas's peak that is one process with 3.6 GiB.
- **What demands pages.** Page faults in the one-lane Aeneas build with page returns disabled, so each page faults once at its first use (`faults.sh`):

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

  In the 8-lane builds with returns on, terms are 36% of all faults, because the term store's local slabs are released after each declaration and faulted in again. CompStark's kernel checking threads are 17%. The total pages a build ever touches, 13.5 GiB for Aeneas in one lane, is five times its peak: most memory is short-lived churn, and the peak is decided by what lives long.

So the gap to stock is structural, not a leak to find. Eight long-lived lanes each accumulate every module they touch. Stock's processes live for one module.

## Options

**(a) Imported state as read-only, mapped, persistent objects, shared by every lane.** The dependency set already is mostly this: its snapshot, kernel image and artifacts are mapped, and lean-rt treats objects with reference count 0 as persistent, so reference counting skips them, as stock's compacted regions do. What is not shared:

- The zygote's heap: the import tables and Lean objects built at startup.
- Every project module a lane imports from another lane. It is replayed into the importing lane's heap.

Carrying this to the end means three things:

- Mark the zygote's imported Lean objects persistent before the fork.
- Import a module another lane built by mapping its artifact: its term section as a segment of the term store, its entries region as persistent objects (module-artifacts.md describes this).
- Keep the replayed elaboration data in mapped tables, not per-process maps.

- Memory: removes the copy-on-write of the zygote's heap (up to 0.3 GiB per lane) and most of the restored modules' retained heap, about 4 of Aeneas's 5.2 GiB.
- Speed: a gain. Restoring by mapping replaces 37-72 M instructions of ingest per module, 7-10% of a build's instructions.
- Work: large. The artifacts worker owns the format and the term-section import. The LLVM worker owns persistent objects in the runtime and native code. Meta owns the extension states.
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

## Proposal

(a) then (b) as a process per module, in steps that each land and are measured with the census:

1. **Persistent imports.** Mark the zygote's imported Lean objects persistent before the fork. Measure the lanes' copied pages with a page-map comparison against the zygote (the census today only bounds them at 0.3 GiB per lane).
2. **One kernel process for the build** instead of one per lane, checking the lanes' modules on its threads over the one mapped kernel image. This saves 1-2.5 GiB of the eight workers' heaps. Its cost is the IPC the lanes already pay.
3. **Import a lane's module by mapping its artifact** (the artifacts worker's term-section import), with its entries region persistent. Measure restore instructions and lane memory per imported module.
4. **Shared term index for imported segments,** if step 3's per-process index entries are a large share of a module's import cost. Settle this with the artifacts worker on step 3's numbers.
5. **A process per module from the zygote,** once a module's import costs a small fraction of its elaboration. Lanes become the scheduler's eight slots, and nothing outlives its module.

Expected result: a build's peak is the shared import (0.5 GiB of heap and its mapped files) plus the working sets of the modules running at the peak and their index entries. For Aeneas that is about 2-3 GiB of anonymous memory against stock's 3.75. CompStark's heavy modules (2.4 GiB lanes today) need their working sets measured per module before claiming the same; step 5's census answers it.

Steps 1-2 are small and independent. Step 3 is the artifacts worker's import path, already designed. Step 4 decides whether step 5's speed holds. Option (c) is not proposed: it would reach the same memory as (a)+(b) at the largest cost and lose per-module crash isolation.

## Open measurements

- Each module's working set, its peak above the process's baseline, per project, from a one-lane build's samples. Step 5's estimate rests on it.
- The pages lanes copy from the zygote, by page map, and how many are reference-count writes (step 1).
- Index-entry instructions and bytes per imported module under step 3.
