# The value core

A second implementation of the elaborator's core queries (`whnf`, `inferType`, `isDefEq` with metavariable assignment, and instance synthesis through them) on values instead of terms, in the style of [smalltt](../refs/smalltt.md), to race the term-based reference core ([REPORT.md](REPORT.md)). It lives in [`src/meta/nbe/`](src/meta/nbe) as its own [`Core`](src/core.rs), `Nbe`, selected with `--core nbe` (`leap-elab run`, `leap-elab replay`). `Nbe` wraps the reference core `Meta` and shares its state; its queries, and the tabled instance resolution that runs on them ([synth.rs](src/meta/nbe/synth.rs)), are its own, while the trait's other operations (abstraction, telescopes, `kabstract`, discrimination trees, `funInfo`) and the reference helpers the value core calls (`checkAssignment`, binder inference, candidate retrieval) are the reference's.

## Design

A value is either a term without loose bound variables, taken as it is (a tagged `Expr` id, no allocation), or a node in a per-query arena: a head (constant, free variable, metavariable) applied to a spine, a `fun`/`∀` closing over an environment, a projection, or a term suspended in an environment. Evaluation substitutes nothing: bound variables are looked up in environments, beta and `let` extend them, and a constant application stays glued and unfolds only when asked. Universe levels are still substituted into constant bodies (cached per constant and levels).

Quotation turns a suspended term back into exactly the term it stands for (`instantiateRev`, or `instantiateBetaRevRange` where Lean's `inferType` would beta), so values taken from the elaborator's terms quote back for free and results agree with the reference's terms. Quotes are memoized per node.

`whnf`, `inferType` and `isDefEq` follow the reference's decisions step by step: quick checks, proof irrelevance, `whnfCore` (matchers reduce through alternative markers, made into Lean's locals only when a term or type mentions them; recursors, quotients, projections, literals, smart unfolding), eta, projections, `Nat` literals and offsets, lazy delta reduction with the same heuristics, the comparison of applications in `FunInfo` order, structure eta, and the fallbacks. Metavariables are solved on values: the arguments are checked as a pattern on values, the solution is the quoted (unreduced, eta-short) value, checked with Lean's `checkAssignment`, and its type compared on values.

What the reference gets from hash-consing the value core recovers explicitly: equality of values (same term, same suspended term in the same environment, or after head beta the same head and pairwise-equal spines) memoized per pair; per node and environment cell, whether metavariables or free variables may occur; and before the expensive steps, values whose terms are cheap to make are quoted and instantiated, which gives the reference's cache keys and its instantiated terms to go on with.

The metavariable context, local contexts, saved states and caches keyed by terms are the reference's.

## Query logs

`leap-elab replay ENV META LOG --core nbe` runs the value core over a [query log](REPORT.md#query-log), checks each answer and state change exactly, and checks mismatches up to definitional equality with the reference in the logged state. The logs are the reference's, recorded on the term-mode part of the [verification corpus](../bench/verif-elab.md) (CompPoly 159, CompStark 153 and Aeneas 196 declarations) and on the [term-mode Mathlib corpus](../bench/term-elab.md) (991 declarations, Mathlib's options). Instructions are counted in-process, without profile guidance, which would favor the code it was trained on.

Current numbers, reference → value core (M instructions):

| log | isDefEq | whnf | inferType | synthInstance | all |
| --- | ---: | ---: | ---: | ---: | ---: |
| CompPoly | 119 → 145 | 8.0 → 10.6 | 23.6 → 39.0 | 171 → 190 | 356 → 418 (1.18) |
| CompStark | 172 → 205 | 51.2 → 58.0 | 18.8 → 31.6 | 215 → 240 | 481 → 559 (1.16) |
| Aeneas | 21.2 → 24.5 | 5.5 → 6.8 | 7.1 → 10.3 | 42.5 → 46.1 | 83.5 → 95.1 (1.14) |
| Mathlib | 2,568 → 3,668 | 134 → 168 | 194 → 264 | 11,219 → 13,223 | 14,463 → 17,671 (1.22) |

`instantiateMVars` is the reference's in both cores. Every answer agrees with the reference's; the state changes that are not definitionally equal to the logged ones are 2 on CompPoly, 13 on CompStark and 1 on Mathlib, universe assignments the reference leaves open and solutions with metavariables made in a different order.

## Scoreboard

Total instructions over the verification logs (CompPoly / CompStark / Aeneas, value core over reference). Changes that apply to both cores (the speed thread's) are in both columns.

| step | ratio |
| --- | --- |
| mirror of the reference, first log | 1.39 / 1.30 / 1.33 |
| heads without spines where the head decides; `whnfCore` makes the spine only for heads that reduce | 1.21 / 1.16 / 1.16 |
| cross-declaration instance answers, in both cores | 1.21 / 1.16 / 1.17 |
| transient `isDefEq` results kept only when no assignment changed, in both cores | 1.19 / 1.15 / 1.14 |
| heads of terms memoized per declaration | 1.16 / 1.12 / 1.12 |
| smart-unfolding markers memoized per term in the shared helper, `instantiateMVars` memo, in both cores | 1.19 / 1.18 / 1.13 |
| `whnf` and `inferType` of values memoized per arena | 1.18 / 1.16 / 1.14 |

What did not work:

- Turning an application term into an arena node the first time it is viewed, so later views read the node: most terms are viewed a few times, and making the node costs more than the walks it saves (1.26 / 1.19 / 1.21).
- A per-declaration table of term heads reallocated at every declaration: the allocation costs more than it saves on many small declarations (Aeneas 1.22); stamping entries with the declaration instead fixes it.

## Where the cost is

Profiles of the replays (frame pointers, `perf`) show the same sequence of problems in both cores; the value core's own costs are taking values apart (the head and spine of a term, a thunk forced), and the caches keyed by terms that a value which is not a term misses (`inferType` of a node, the K-like and structure-eta steps of recursor reduction, proof irrelevance). Instance candidate retrieval, a quarter of instance synthesis, is shared.
