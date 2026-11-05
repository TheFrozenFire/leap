# Elaboration profile

Where Lean 4.35's CPU time goes when it elaborates Mathlib files, split finely enough to bound what a faster stack can gain while keeping Lean's metaprogramming API (`Expr`, `MetaM` and their behavior), on which Mathlib's tactics depend. Scripts and data are in [elaboration-profile/](elaboration-profile).

## Method

The 16 files of the [`check` benchmark](mathlib-slices.md), each re-elaborated with Mathlib's lakefile options ([mathlib-options](elaboration-profile/mathlib-options)) under `perf record -e cycles:u --call-graph dwarf` at 499 Hz ([record.sh](elaboration-profile/record.sh)). Stock Lean has no frame pointers, so stacks are unwound from DWARF and deep ones are truncated. [classify.py](elaboration-profile/classify.py) credits each sample to the innermost meaningful component on its stack: runtime functions, containers, `Expr`/`Name`/`Level` helpers and monad plumbing pass their cost to their caller, and any sample under import counts as import. Truncation does not affect this attribution. Inclusive shares, which need the whole stack, are lower bounds. The interpreter and kernel shares agree with Lean's own profiler within a few points. `cycles:u` excludes system time, which import spends on page faults, so the import share is a lower bound too.

## Result

| component | share of CPU | share excluding import |
| --- | ---: | ---: |
| import | 19% | |
| term core: `isDefEq`, `whnf`, `inferType`, `instantiateMVars`, substitution and universe instantiation | 28% | 34% |
| interpreter running Mathlib's metaprograms, including Mathlib's linters | 14% | 17% |
| environment and name lookups: reducibility status, attributes, extension state, name resolution | 8% | 10% |
| other `Meta` bookkeeping: metavariable declarations, telescopes | 7% | 9% |
| kernel | 4% | 5% |
| the rest: instance-search and `simp` logic, discrimination trees, term and command elaboration, compilation, parsing, linting | 20% | 25% |

Counted inclusively, the term core sits under at least 47% of non-import time and instance search under at least 32%. By leaf frame, reference counting and allocation are 27% of non-import time, hash maps and tries 9%, and C++ `Expr` primitives (instantiate, abstract, equality) 6%. Within the term core, reference counting and allocation are 30% and the C++ primitives 11%.

## Reading

Under API compatibility, the components split into those a new stack can replace below the API (import, interpretation, kernel, term core, bookkeeping and lookups: about 80% of CPU) and the logic that stays as it is (20%). Replacing the runtime alone (no import, metaprograms compiled about 4 times faster, a fast kernel) leaves 67% of CPU, a 1.5× speedup. Making the term core 10 times faster and bookkeeping and lookups 3 times faster on top leaves 32%, about 3×. With everything but the remaining logic free, the ceiling is 5×. Larger gains under the same API have to come from doing less work rather than doing it faster, for example by reusing instance-search results across files and builds, which the API cannot observe if the answers are the same.
