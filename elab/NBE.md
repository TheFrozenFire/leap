# The value core

A second implementation of the elaborator's core queries (`whnf`, `inferType`, `isDefEq` with metavariable assignment, and instance synthesis through them) on values instead of terms, in the style of [smalltt](../refs/smalltt.md), to race the term-based reference core ([REPORT.md](REPORT.md)). It lives in [`src/meta/nbe/`](src/meta/nbe); `Meta::values` switches the reference's entry points to it, so the elaborator, instance search and the meta helpers all run on it.

## Design

A value is either a term without loose bound variables, taken as it is (a tagged `Expr` id, no allocation), or a node in a per-query arena: a head (constant, free variable, metavariable) applied to a spine, a `fun`/`∀` closing over an environment, a projection, or a term suspended in an environment. Evaluation substitutes nothing: bound variables are looked up in environments, beta and `let` extend them, and a constant application stays glued and unfolds only when asked. Universe levels are still substituted into constant bodies (cached per constant and levels).

Quotation turns a suspended term back into exactly the term it stands for (`instantiateRev`, or `instantiateBetaRevRange` where Lean's `inferType` would beta), so values taken from the elaborator's terms quote back for free and results agree with the reference's terms. Quotes are memoized per node.

`whnf`, `inferType` and `isDefEq` follow the reference's decisions step by step: quick checks, proof irrelevance, `whnfCore` (matchers reduce through alternative markers instead of fresh locals with inferred types; recursors, quotients, projections, literals, smart unfolding), eta, projections, `Nat` literals and offsets, lazy delta reduction with the same heuristics, the comparison of applications in `FunInfo` order, structure eta, and the fallbacks. Metavariables are solved on values: the arguments are checked as a pattern on values, the solution is the quoted (unreduced, eta-short) value, checked with Lean's `checkAssignment`, and its type compared on values.

What the reference gets from hash-consing the value core recovers explicitly: equality of values (same term, same suspended term in the same environment, or after head beta the same head and pairwise-equal spines) memoized per pair; per node and environment cell, whether metavariables or free variables may occur; and before the expensive steps, values whose terms are cheap to make are quoted and instantiated, which gives the reference's cache keys and its instantiated terms to go on with.

The metavariable context, local contexts, saved states, caches keyed by terms and the tabled instance resolution are the reference's.

## Query logs

`leap-elab replay ENV META LOG --values` runs the value core over a [query log](REPORT.md#query-log), checks each answer and state change exactly, and checks mismatches up to definitional equality with the reference in the logged state. Instructions are counted in-process, without profile guidance; ratios are value core over reference.

Term-mode Mathlib log (991 declarations):

| query | count | reference | value core | ratio |
| --- | ---: | ---: | ---: | ---: |
| isDefEq | 78,835 | 2.63 G | 4.25 G | 1.62 |
| whnf | 99,903 | 0.13 G | 0.19 G | 1.42 |
| inferType | 110,562 | 0.19 G | 0.27 G | 1.44 |
| instantiateMVars | 139,201 | 0.34 G | 0.34 G | 1.00 |
| synthInstance | 24,058 | 16.71 G | 23.12 G | 1.38 |
| all | 452,559 | 20.00 G | 28.17 G | 1.41 |

Term-mode part of the [verification corpus](../bench/verif-elab.md) (508 declarations):

| project | queries | isDefEq | whnf | synthInstance | all |
| --- | ---: | ---: | ---: | ---: | ---: |
| CompPoly | 37,322 | 76.1 → 114.0 M | 4.4 → 6.6 M | 165 → 226 M | 270 → 377 M |
| CompStark | 63,273 | 739 → 207 M | 86.2 → 36.5 M | 235 → 315 M | 1,096 → 607 M |
| Aeneas | 20,571 | 16.2 → 23.5 M | 3.6 → 5.3 M | 25.3 → 33.6 M | 55.0 → 75.1 M |

CompStark's conversion is dominated by smart unfolding of structurally recursive definitions, where the reference recomputes which matchers are marked on every unfolding; the value core memoizes that per term. With the same memo, the reference takes 178 M for `isDefEq` and 33.1 M for `whnf` on CompStark (482 M in all), so on equal algorithms the value core is 1.16× the reference there, and 1.4× on the other logs.

All answers agree with the reference's exactly except some `inferType` results (9 on Mathlib), which agree up to definitional equality. Of the queries whose assignments differ (581 on Mathlib, 131 on the verification logs), all but 3 on Mathlib and 12 on CompStark agree up to definitional equality; the rest are universe assignments the reference leaves open and solutions with metavariables made in a different order. `instantiateMVars` at the trait boundary is the term-level instantiation, which is quotation.
