# The value core

A second implementation of the elaborator's core queries (`whnf`, `inferType`, `isDefEq` with metavariable assignment, and instance synthesis through them) on values instead of terms, in the style of [smalltt](../refs/smalltt.md), to race the term-based reference core ([REPORT.md](REPORT.md)). It lives in [`src/meta/nbe/`](src/meta/nbe) as its own [`Core`](src/core.rs), `Nbe`, selected with `--core nbe` (`leap-elab run`, `leap-elab replay`). `Nbe` wraps the reference core `Meta` and shares its state; its queries, and the tabled instance resolution that runs on them ([synth.rs](src/meta/nbe/synth.rs)), are its own, while the trait's other operations (abstraction, telescopes, `kabstract`, discrimination trees, `funInfo`) and the reference helpers the value core calls (`checkAssignment`, binder inference, candidate retrieval) are the reference's.

## Design

A value is either a term without loose bound variables, taken as it is (a tagged `Expr` id, no allocation), or a node in a per-query arena: a head (constant, free variable, metavariable) applied to a spine, a `fun`/`∀` closing over an environment, a projection, or a term suspended in an environment. Evaluation substitutes nothing: bound variables are looked up in environments, beta and `let` extend them, and a constant application stays glued and unfolds only when asked. Universe levels are still substituted into constant bodies (cached per constant and levels).

Quotation turns a suspended term back into exactly the term it stands for (`instantiateRev`, or `instantiateBetaRevRange` where Lean's `inferType` would beta), so values taken from the elaborator's terms quote back for free and results agree with the reference's terms. Quotes are memoized per node.

`whnf`, `inferType` and `isDefEq` follow the reference's decisions step by step: quick checks, proof irrelevance, `whnfCore` (matchers reduce through alternative markers, made into Lean's locals only when a term or type mentions them; recursors, quotients, projections, literals, smart unfolding), eta, projections, `Nat` literals and offsets, lazy delta reduction with the same heuristics, the comparison of applications in `FunInfo` order, structure eta, and the fallbacks. Metavariables are solved on values: the arguments are checked as a pattern on values, the solution is the quoted (unreduced, eta-short) value, checked with Lean's `checkAssignment`, and its type compared on values.

What the reference gets from hash-consing the value core recovers explicitly: equality of values (same term, same suspended term in the same environment, or after head beta the same head and pairwise-equal spines) memoized per pair; per node and environment cell, whether metavariables or free variables may occur; and before the expensive steps of `isDefEq`, both values are quoted and instantiated, which gives the reference's cache keys and its instantiated terms to go on with: quotes are memoized per node, and without the keys the results of values that unfolding made are never cached, so the same problems are solved again (on Mathlib, unifications of binder types 30 times the reference's cost).

The metavariable context, local contexts, saved states and caches keyed by terms are the reference's.

## Query logs

`leap-elab replay ENV META LOG --core nbe` runs the value core over a [query log](REPORT.md#query-log), checks each answer and state change exactly, and checks mismatches up to definitional equality with the reference in the logged state. The logs are the reference's, recorded on the term-mode part of the [verification corpus](../bench/verif-elab.md) (CompPoly 159, CompStark 153 and Aeneas 196 declarations) and on the [term-mode Mathlib corpus](../bench/term-elab.md) (991 declarations, Mathlib's options). Instructions are counted in-process, without profile guidance, which would favor the code it was trained on.

Current numbers, reference → value core (M instructions):

| log | isDefEq | whnf | inferType | synthInstance | all |
| --- | ---: | ---: | ---: | ---: | ---: |
| CompPoly | 104 → 110 | 6.9 → 7.9 | 20.0 → 21.2 | 125 → 132 | 286 → 301 (1.05) |
| CompStark | 122 → 133 | 40.7 → 35.9 | 16.2 → 17.5 | 168 → 174 | 368 → 382 (1.04) |
| Aeneas | 19.2 → 20.8 | 4.9 → 5.5 | 6.4 → 6.7 | 29.4 → 30.6 | 66.5 → 70.2 (1.06) |
| Mathlib | 2,175 → 2,439 | 115 → 129 | 157 → 161 | 8,964 → 9,520 | 11,715 → 12,555 (1.07) |

`instantiateMVars` is the reference's in both cores. Every answer agrees with the reference's; the state changes that are not definitionally equal to the logged ones are 12 on CompStark and 1 on Mathlib, universe assignments the reference leaves open and solutions with metavariables made in a different order.

## End to end

`leap-elab run … --core nbe`, gated as [verif.sh](verif.sh) and [score.sh](score.sh) gate, both cores built alike without profile guidance (at `adfefe7`):

| corpus | pass (both cores) | reference | value core | ratio | geomean over stock, reference → value core |
| --- | --- | ---: | ---: | ---: | --- |
| verification, term part | 500/508 | 0.88 G | 0.91 G | 1.03 | 15.5× → 14.9× |
| verification, tactic part | 302/528 | 7.16 G | 7.40 G | 1.03 | 9.8× → 9.4× |
| verification, total | 802/1036 | 8.05 G | 8.31 G | 1.03 | 13.0× → 12.5× |
| term-mode Mathlib | 972/991 | 12.83 G | 13.64 G | 1.06 | |

The same declarations pass in both cores, with the same failures.

## Reduction-heavy work and the hybrid

The query logs of the verification corpus's tactic part, recorded with the reference, reduce more than the term-mode logs. `--core hybrid` answers top-level `whnf` (the logged `whnf` queries) with the value core and every other query with the reference. On the logs recorded with match reduction as Lean's `whnfMatcher` (below default transparency it keeps the transparency, and unfolds `@[match_pattern]` definitions and the `canUnfoldAtMatcher` list), all three cores on one build (M instructions):

| log | reference | value core | ratio | value core `whnf` | hybrid | ratio |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| CompPoly | 290.9 | 304.7 | 1.05 | 1.16 | 292.7 | 1.01 |
| CompStark | 371.5 | 384.2 | 1.03 | 0.88 | 370.4 | 1.00 |
| Aeneas | 67.8 | 71.2 | 1.05 | 1.11 | 68.6 | 1.01 |
| CompPoly, tactic part | 2,180.6 | 2,276.8 | 1.04 | 0.90 | 2,171.9 | 1.00 |
| CompStark, tactic part | 1,354.7 | 1,377.1 | 1.02 | 0.89 | 1,339.4 | 0.99 |
| Aeneas, tactic part | 453.1 | 488.6 | 1.08 | 1.00 | 454.2 | 1.00 |
| Mathlib | 11,534 | 12,341 | 1.07 | 1.12 | 11,551 | 1.00 |

Before match reduction stopped raising the transparency to default, the value core's `whnf` was 0.76 on Aeneas's tactic part: much of its advantage was in those default-transparency reductions of discriminants. By the reference's cost of a `whnf` query, the value core wins queries of 300 to 1,000 instructions (0.60) and over 10,000 (0.78 to 0.91), and loses the cheapest (1.37, cache hits and immediate returns) and those of 1,000 to 10,000 (1.36 to 1.74). Reductions inside the reference's queries stay on terms in the hybrid, and its `whnf` populates the reference's caches by term less than the reference's own does (CompStark's `isDefEq` 1.03 under the hybrid).

End to end (`run --core`, gated, at `e2e0e84`), all three cores pass the same declarations, 838/1036 on the verification corpus and 972/991 on term-mode Mathlib:

| | reference | value core | hybrid |
| --- | ---: | ---: | ---: |
| verification, all | 7.38 G | 7.70 G | 7.37 G |
| geometric mean over stock, term part | 15.6× | 15.0× | 15.5× |
| geometric mean over stock, tactic part | 10.6× | 10.1× | 10.5× |
| term-mode Mathlib | 12.66 G | 13.49 G | 12.68 G |

Per declaration, the hybrid is faster than the reference by more than 1% on 26 declarations and slower on 107: its wins are a few heavy reductions (CompStark's `terminal_afterTrace`, 0.96 of 80 M), its losses many small declarations whose `whnf` queries are cheap.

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
| memo tables that a large query grew are dropped instead of cleared | 1.17 / 1.14 / 1.14 |
| `inferType` of an application term by one substitution of the arguments | 1.15 / 1.14 / 1.12 |
| `isDefEq` runs eta, projection, `whnfCore`, literal and offset steps only for heads they apply to | 1.12 / 1.11 / 1.09 |
| more checks take only the head | 1.12 / 1.11 / 1.09 |
| top-level `whnf` of terms with metavariables in the epoch-stamped memo | 1.12 / 1.10 / 1.08 |
| cheaper interning and substitution in the shared store, in both cores | 1.13 / 1.12 / 1.10 |
| `isDefEq` takes both heads once per step; whether `whnfCore` reduces a constant memoized | 1.09 / 1.09 / 1.06 |
| top-level `whnf` returns a term whose head no step reduces without an arena | 1.08 / 1.08 / 1.05 |
| every `isDefEq` step keyed by its quoted terms, not only cheap ones | 1.04 / 1.03 / 1.05 |
| instance search as the reference's (universe lists per candidate, inductive conclusions), in both cores | 1.04 / 1.03 / 1.06 |
| redex heads from the head memo; `whnf` recursing through unfolded terms | 1.04 / 1.03 / 1.05 |
| constants at universe levels with metavariables unfolded by one substitution of levels and arguments, cached by the application (Mathlib `whnf` 1.27 → 1.13) | 1.04 / 1.03 / 1.04 |
| heads of terms from the store's spine table, in both cores | 1.05 / 1.04 / 1.06 |

What did not work:

- Turning an application term into an arena node the first time it is viewed, so later views read the node: most terms are viewed a few times, and making the node costs more than the walks it saves (1.26 / 1.19 / 1.21).
- Skipping `toCtorWhenK` when the major premise already is the constructor: the cost is in majors that are not (no change).
- Values whose terms are cheap to make taking the caches by term in `whnf` and `inferType`: the quoting costs more than the hits save (CompPoly 1.24, and 1.16 for `inferType` alone).
- `whnf` of a value through its quoted term, so the caches by term key it: values holding a matcher's alternatives must stay values (quoting makes the alternatives locals, and answers change); of the others, those with metavariables win on CompStark (1.01) and lose more on instance search in CompPoly (1.10), and those without lose on all three.
- Smart unfolding traversing the unfolded body as the reference does, without the memo of which subterms hold a marked matcher: the bodies share subterms, and CompStark's `isDefEq` triples.
- `toCtorWhenK` and proof irrelevance taking values through their quoted terms for the caches by term: no gain, even with quotes memoized by `isDefEq`.
- Universe levels substituted lazily: environments carry a level substitution, evaluation applies it at the constants and sorts it reaches and quoting at the terms it quotes. For constants' values, matchers and recursor rules (1.06 / 1.05 / 1.06), and for the types of heads alone (1.06 / 1.05 / 1.06), it loses to instantiating once per constant and levels, which the declaration's later unfoldings reuse, while every visit and quote of a lazy value pays the substitution's lookup again.
- A per-declaration table of term heads reallocated at every declaration: the allocation costs more than it saves on many small declarations (Aeneas 1.22); stamping entries with the declaration instead fixes it.

## Where the cost is

Profiles of the replays (frame pointers, `perf`) show the same sequence of problems in both cores. The value core saves substitution: unfolding, instantiating `∀`-types and beta-reducing evaluate instead of rebuilding terms, and on reduction-heavy work (CompStark's `whnf`) it is faster than the reference. It pays for that in the steps around it: values taken apart (the head of a value, a thunk forced, a node made), values quoted for the caches by term, which the results of unfolding would otherwise miss and solve again, and the reference's caches by term missed by values that stay values. Most of the elaborator's queries are shallow unifications of instance types and short reductions of terms the caches have seen, where the reference's hash-consed terms already give the value core's savings for free; changes to the shared store and caches help both cores, and the reference, which reads more of them, gains as much or more.
