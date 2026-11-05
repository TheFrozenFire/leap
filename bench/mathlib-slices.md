# Mathlib slices for hill climbing

Two fixed numbers to drive a faster Lean build stack, in the way Mathlib's instruction count drove the kernel: a ~10 s `check` to run constantly and a ~1 min cold `build`. Both are on Mathlib at the `v4.35.0` toolchain bump (`56a005855e`), which is clean code for this purpose: all 8,624 files use the module system and 11 use `import all`. Scripts and data are in [mathlib-slices/](mathlib-slices); [run.sh](mathlib-slices/run.sh) runs each mode.

## The numbers

| benchmark | what | stock Lean 4.35 / Lake | metric |
| --- | --- | ---: | --- |
| `check` | re-elaborate 16 Mathlib files against built imports with Mathlib's Lean options, 16 in parallel | 315 G instructions | user instructions |
| `build` | cold `lake build` of a 240-module slice, dependency packages prebuilt | 79 s, 1,109 G instructions | user instructions |

The hill-climbing metric is user-mode instructions (`perf stat -e instructions:u`), as wall time on this shared 16-core host varies with load; wall time at 16 cores is reported alongside, because a stack can save work while lengthening the critical path. The result of a run is the environment it produces, not its files: a stack is free to choose its own intermediate formats, compilation of metaprograms and artifacts, and need not write `.olean` files. A stack may also elaborate differently from stock Lean, producing different but equivalent terms. A result counts only if all of the following hold, checked after the timed run:

- An independent kernel (the leap Rust kernel) accepts the stack's environment, exported in lean4export's NDJSON format.
- Every named declaration of the stock build has a counterpart of the same name and kind whose type is definitionally equal to the stock type, and, for definitions, whose value is definitionally equal to the stock value. The comparison runs in the stock environment, declaration by declaration in dependency order, so each declaration means what it means in stock Lean. Proofs may differ freely, and so may auxiliary declarations the elaborator generates (matchers, proof abbreviations, equation lemmas), which are not compared by name.
- Inductive types and structures have the same constructors, fields and universe parameters.

**`check`** is the agent's feedback loop: import, elaboration and kernel checking of one file. The 16 files are a seeded random sample ([check-files.txt](mathlib-slices/check-files.txt)) of the 576 files that the 88 Mathlib commits after the pin edited, restricted to files under 50 G instructions (55 of a random 60; the largest, `Analysis/Calculus/FDeriv/Mul`, takes 117 G). They span algebra, analysis, topology, measure theory, probability, order and ring theory, at 7 to 48 G each. `run.sh` runs them with `lake lean`, which applies the Lean options of Mathlib's lakefile (`maxSynthPendingDepth`, `autoImplicit` and Mathlib's linter set) as `lake build` does.

**`build`** is the import closure of `Algebra.Group.Basic`, `Order.Basic`, `Data.Nat.Basic` and `Data.List.Basic`: 240 modules, of which 199 are tactic and metaprogramming infrastructure (`Mathlib.Tactic`, `Lean`, `Util`; 84% of module time) and 41 the foundations of algebra, order, naturals and lists. Every Mathlib build starts with this base, but the slice weights metaprogram elaboration and compilation far above its share in Mathlib; the mathematical breadth is in `check`. A slice with more mathematics costs more wall time: the union with `Data.Finset.Basic`, `Order.Filter.Basic`, `Tactic.Ring`, `Data.Rat.Defs` and `GroupTheory.Perm.Basic` has 550 modules and a 49-module import chain. The measured run had a load average of 10. Its longest import chain sums to 58 s of the 79 s, and module times add up to 591 s: a cold Mathlib build is bound by its critical path, not by total work. A 94-module slice (`Algebra.Group.Basic` alone) took 90 s at load 18 with an 84 s critical path. A faster stack has to make each module on the chain faster; more cores do not help.

## Replay of real commits

The 88 first-parent commits between the pin and the next toolchain bump, applied one by one to the built slice, cost 268 s and 1,989 G instructions in total ([replay-results.txt](mathlib-slices/replay-results.txt)):

- 79 commits do not touch the slice; Lake's no-op check costs about 1 s and 1.9 G instructions each.
- 7 commits rebuild 4 to 46 modules, in 5 to 39 s. Four of them are edits to `Mathlib.Tactic.Translate.Core` (the `to_additive` and `to_dual` implementation), each rebuilding the same 46 modules: a change to a metaprogram reruns every module that uses it. One is the refactor making `Set` a structure (255 files, 39 modules rebuilt).

The replay takes about 4.5 minutes, too slow for the inner loop, and is dominated by one pattern, so it serves as a periodic check rather than a third hill-climbing number. Full Mathlib and the [CompPoly edit loop](edit-loop.md) serve as held-out workloads, to catch overfitting to the slices.

## Setup

The measurements used a clone of Mathlib at `56a005855e` with its dependency packages (batteries, aesop, Qq, plausible, proofwidgets, importGraph, LeanSearchClient, Cli) symlinked from a prebuilt project, a second clone at the same commit with Mathlib's prebuilt cache (`lake exe cache get`) for `check`, and a shallow clone of mathlib4 history for the replay. [mgraph.py](mathlib-slices/mgraph.py) reads the import graph from file headers; [build-modules.txt](mathlib-slices/build-modules.txt) has per-module build times of the measured `build` run.
