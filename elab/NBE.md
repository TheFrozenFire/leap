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
| CompPoly | 98.6 → 103.9 | 7.4 → 7.0 | 21.1 → 22.3 | 119.7 → 121.9 | 277.7 → 286.1 (1.03) |
| CompStark | 124.2 → 122.3 | 40.1 → 33.4 | 17.1 → 18.2 | 162.2 → 166.1 | 365.4 → 361.9 (0.99) |
| Aeneas | 18.4 → 20.1 | 4.8 → 5.1 | 6.7 → 7.0 | 28.5 → 29.3 | 65.4 → 68.5 (1.05) |
| Mathlib | 1,961 → 2,173 | 104 → 113 | 160 → 165 | 8,281 → 8,567 | 10,821 → 11,334 (1.05) |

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

The query logs of the verification corpus's tactic part, recorded with the reference, reduce more than the term-mode logs. `--core hybrid` answers every query with the reference but top-level `whnf` (the logged `whnf` queries), which it routes by a prediction made before the query runs. Terms that need no step and cache hits it answers as both cores do. Otherwise the kind of the head (memoized per constant and transparency), the number of arguments and the transparency choose: heads that do not unfold (constructors, axioms, definitions the transparency keeps closed), structural recursion, matchers and recursors go to values, as do beta and `let` redexes with four or more arguments or below default transparency, reducible definitions at default transparency and class projections at reducible transparency; the rest stays on terms. All three cores on one build (M instructions):

| log | reference | value core | ratio | value core `whnf` | hybrid | ratio | hybrid `whnf` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| CompPoly | 280.6 | 294.8 | 1.05 | 0.97 | 280.6 | 1.00 | 1.01 |
| CompStark | 369.8 | 374.7 | 1.01 | 0.84 | 366.5 | 0.99 | 0.90 |
| Aeneas | 66.3 | 70.1 | 1.06 | 1.12 | 66.8 | 1.01 | 1.10 |
| CompPoly, tactic part | 2,138.2 | 2,272.6 | 1.06 | 0.89 | 2,133.1 | 1.00 | 0.94 |
| CompStark, tactic part | 1,374.5 | 1,403.0 | 1.02 | 0.85 | 1,363.4 | 0.99 | 0.91 |
| Aeneas, tactic part | 445.6 | 487.4 | 1.09 | 1.00 | 445.7 | 1.00 | 0.99 |
| Mathlib | 11,057 | 12,037 | 1.09 | 1.12 | 11,062 | 1.00 | 1.04 |

The rule is fitted to the costs of each `whnf` query in both cores. Taken from separate runs of each core, those costs promise 0.90 of the reference's `whnf` (the per-query oracle 0.84); taken inside the hybrid, with every query on values against the reference's own run, 0.92 (oracle 0.86). The hybrid gets 0.96 (0.975 with every query on values): what a query costs depends on what earlier queries left in the caches, and each choice changes that for the queries after it. Of the hybrid's remaining loss, CompStark's `isDefEq` (1.01) is the reference missing entries its own `whnf` makes in caches other than `whnf`'s: the types of matchers' motives and the `isDefEq` of `toCtorWhenK` (`inferType`, `isDefEq` and delta caches, 30 to 50% smaller under the hybrid). Unfolding values through the caches by term does not bring them back.

End to end (`run --core`, gated, at `5f164e4`), the reference and the routed hybrid pass the same declarations, 847/1036 on the verification corpus and 972/991 on term-mode Mathlib:

| | reference | hybrid |
| --- | ---: | ---: |
| verification, all | 7.464 G | 7.455 G |
| geometric mean over stock, term part | 15.6× | 15.5× |
| geometric mean over stock, tactic part | 10.6× | 10.6× |
| term-mode Mathlib | 12.447 G | 12.452 G |

The hybrid's gains are a few heavy reductions on CompStark (2.898 against 2.905 G on its tactic part); on the many small declarations whose `whnf` queries are cheap, routing costs a little more than it saves.

The value core alone, at `035bbf7` with the types of terms kept in the caches by term, passes the same declarations as the reference (884/1036 on the verification corpus, 972/991 on term-mode Mathlib): 7.351 against 7.153 G on the verification corpus (1.03; geometric means over stock 15.4× against 15.9× on the term part and 10.8× against 11.1× on the tactic part) and 12.30 against 11.80 G on Mathlib (1.04).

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
| `whnf` of a term whose head no step reduces cached as the reference caches it | 1.04 / 1.03 / 1.05 |
| Lean's `evalNat` and `mkNatLit` in the offset step, in both cores (logs recorded again) | 1.05 / 1.01 / 1.06 |
| `whnf` unfolds without the cache by term (tactic parts 1.06 / 1.02 / 1.09, Mathlib 1.09) | 1.05 / 1.02 / 1.06 |
| whether a value is stuck on a metavariable decided from its head before its spine (logs recorded again with Lean's simp) | 1.04 / 1.02 / 1.05 |
| the types of terms inferred inside a query kept in the caches by term, as the reference keeps them (tactic parts 1.02 / 1.00 / 1.05, Mathlib 1.05) | 1.03 / 0.99 / 1.05 |
| structure eta projects a term as a term, for the caches by term (logs recorded again) | 1.03 / 0.99 / 1.05 |

What did not work:

- Turning an application term into an arena node the first time it is viewed, so later views read the node: most terms are viewed a few times, and making the node costs more than the walks it saves (1.26 / 1.19 / 1.21).
- Skipping `toCtorWhenK` when the major premise already is the constructor: the cost is in majors that are not (no change).
- Values whose terms are cheap to make taking the caches by term in `whnf` and `inferType`: the quoting costs more than the hits save (CompPoly 1.24, and 1.16 for `inferType` alone).
- `whnf` of a value through its quoted term, so the caches by term key it: values holding a matcher's alternatives must stay values (quoting makes the alternatives locals, and answers change); of the others, those with metavariables win on CompStark (1.01) and lose more on instance search in CompPoly (1.10), and those without lose on all three.
- Smart unfolding traversing the unfolded body as the reference does, without the memo of which subterms hold a marked matcher: the bodies share subterms, and CompStark's `isDefEq` triples.
- `toCtorWhenK` and proof irrelevance taking values through their quoted terms for the caches by term: no gain, even with quotes memoized by `isDefEq`.
- Universe levels substituted lazily: environments carry a level substitution, evaluation applies it at the constants and sorts it reaches and quoting at the terms it quotes. For constants' values, matchers and recursor rules (1.06 / 1.05 / 1.06), and for the types of heads alone (1.06 / 1.05 / 1.06), it loses to instantiating once per constant and levels, which the declaration's later unfoldings reuse, while every visit and quote of a lazy value pays the substitution's lookup again.
- A per-declaration table of term heads reallocated at every declaration: the allocation costs more than it saves on many small declarations (Aeneas 1.22); stamping entries with the declaration instead fixes it.
- Routing each top-level `whnf` of the hybrid to the core that its features predict cheaper, without memoizing the head's kind: computing the features (six table lookups) costs as much as an average `whnf` query, and the routed hybrid's `whnf` was slower than with every query on values.
- In the hybrid, unfolding the value core's values through the caches by term, so that its `whnf` leaves the reference's chain of `whnf` and unfolding entries behind: the hybrid's `isDefEq` does not change, and the value core loses 8 to 18% in `isDefEq` and instance search.
- `whnf` of terms inside a query reading the cache by term without quoting its own results into it, and `isDefEq`'s lazy delta unfolding without that cache: `isDefEq` reuses both (Mathlib's `isDefEq` 1.16 → 1.19 and 1.26).
- `whnf` of terms with metavariables inside a query kept in the reference's memo by assignment epoch: slower on every log (Mathlib 11.33 → 11.37 G).

## Where the cost is

Profiles of the replays (frame pointers, `perf`) show the same sequence of problems in both cores. The value core saves substitution: unfolding, instantiating `∀`-types and beta-reducing evaluate instead of rebuilding terms, and on reduction-heavy work (CompStark's `whnf`) it is faster than the reference. It pays for that in the steps around it: values taken apart (the head of a value, a thunk forced, a node made), values quoted for the caches by term, which the results of unfolding would otherwise miss and solve again, and the reference's caches by term missed by values that stay values. Most of the elaborator's queries are shallow unifications of instance types and short reductions of terms the caches have seen, where the reference's hash-consed terms already give the value core's savings for free; changes to the shared store and caches help both cores, and the reference, which reads more of them, gains as much or more.

Substitution and quoting, from frame-pointer profiles of the replays (shares of each core's query samples, scaled to its query instructions; M instructions):

| | reference, Mathlib | value core, Mathlib | reference, CompStark tactic part | value core, CompStark tactic part |
| --- | ---: | ---: | ---: | ---: |
| bound variables instantiated | 1,079 | 670 | 605 | 372 |
| universe levels instantiated | 1,357 | 1,279 | 143 | 141 |
| `instantiateMVars` | 1,880 | 2,046 | 271 | 279 |
| abstraction | 156 | 146 | 79 | 123 |
| quoting and evaluation | | 621 | | 264 |

The value core substitutes bound variables 35 to 40% less, and pays it back in quoting and evaluation; taking values apart (views and heads of values and terms, nodes, thunks, application) costs it about 1.3 G of exclusive instructions on Mathlib, against the reference's 0.34 G more in substitution and interning. The kinds that are the same in both cores are forced by what both share:

- `instantiateMVars` at every step of `isDefEq` before the caches, as the reference (Mathlib 6.9%): the caches are keyed by instantiated terms. Values see through solved metavariables without it.
- Instance search: the type of each new subgoal metavariable is a term (`MVarDecl`), so every binder of a candidate's type is instantiated with its universe levels and the earlier subgoals (Mathlib 3.4% of query instructions); the table keys are instantiated, normalized terms (`table_key`, 4.0%). Of `synthInstance`'s 9.0 G on Mathlib, 6.3 G is the `isDefEq` of the goal with a candidate's conclusion (202 k tries, 85% succeed), 0.42 G instantiating binder types and 0.34 G the conclusion.
- Universe levels of constants' types and values, instantiated once per constant and levels (lazily, it lost, see above); levels with metavariables are new at every use.
- The trait's `instantiateMVars` and binder abstraction (`mkLambdaFVars`, `mkForallFVars`) return terms (Mathlib 1.4% and 1.2%, CompStark's tactic part 4.6% and 3.3%).

## Work shared on values

The value core quotes both sides of every expensive `isDefEq` step and keys its caches by the instantiated terms, so it pays for values and for terms. The alternative, built on the branch `nbe-native` (`LEAP_NBE_NATIVE`), shares work on values instead, as smalltt does: the arena lives for the declaration; `whnf`, unfolding and `inferType` are memoized by value (in the assignment epoch when metavariables may occur); `isDefEq` results are keyed by the pair of values (for the declaration when neither has metavariables, until an assignment is undone when all their metavariables are solved, until the next checkpoint and only in their assignment epoch otherwise, as the reference's transient cache); nodes and environment cells are hash-consed, so equal structure is one value; values are quoted only at the trait's boundary and in assignments. Its climb, value core over reference (CompPoly, CompStark, Aeneas, their tactic parts, Mathlib):

| step | ratio |
| --- | --- |
| the value core as on `main` | 1.03 / 0.99 / 1.05 / 1.02 / 1.00 / 1.06 / 1.05 |
| memoized by value, `isDefEq` keyed by the pair of values | 1.48 / 4.77 / 1.16 / 1.93 / 7.79 / 1.18 / 4.52 |
| hash-consed nodes and environment cells | 1.46 / 4.38 / 1.18 |
| pairs whose metavariables are all solved kept until an undo | 1.45 / 2.28 / 1.19 |
| universe levels counted as solved, and a term with metavariables identified by its instantiation | 1.13 / 1.21 / 1.11 / 1.11 / 1.37 / 1.11 / 1.12 |

It gives the same answers as the reference, exactly or up to definitional equality, and end to end passes the same declarations (891/1036 on the verification corpus, at `b99c45c`): 8.56 against 7.68 G (1.11; geometric means over stock 14.7× against 15.9× on the term part, 10.3× against 11.1× on the tactic part). It stays behind for two reasons, both about identity:

- The elaborator's problems arrive as terms with chains of solved metavariables: the same problem comes with different metavariables solved to the same thing. Keyed by the values as they come, 2% of CompPoly's expensive `isDefEq` steps on terms with solved metavariables hit, and the reference's caches, keyed by the instantiated terms, held 89% of the misses (`isDefEq` 2.0 times the reference); identifying a term with metavariables by its instantiation, which is the reference's substitution, brought it to 1.19. Values cannot identify a problem without that substitution.
- A term has one representation; a value has several: a suspended term in an environment, its evaluated node, a node made by application, the term itself, each with its own identity. Memoized by identity, the same term reached by another route is a miss, and is evaluated and compared again. Against the value core on `main`, on CompStark's tactic part, native sharing saves 0.3 G of quoting and substitution and spends 1 G more on evaluation and comparison (`eval`, `apply`, forcing, structural equality `v_same` +0.2 G) and 0.25 G on hash-consing. Turning results into terms, which the value core on `main` does, is what gives them one identity, and hash-consed terms are the reference's representation.

The flag itself costs the default path 0.3 to 0.5% (the hash-consing branch at every node, the universe flag), so it stays on its branch.

## Where the remaining gap is

By query kind and the reference's cost of the query, over the seven logs (value core minus reference, M instructions, with the ratio; at `4fb9453`):

| | under 1,000 | 1,000 to 10,000 | 10,000 and over |
| --- | ---: | ---: | ---: |
| `isDefEq` | +16.5 (1.38) | +36.2 (1.11) | +219.7 (1.06) |
| `whnf` | −15.3 (0.86) | +20.9 (1.35) | −49.7 (0.84) |
| `inferType` | +16.9 (1.14) | +9.9 (1.04) | +0.5 (1.00) |
| `synthInstance` | +0.2 (1.07) | +0.4 (1.01) | +300.5 (1.03) |
| all | +18.7 (1.05) | +67.8 (1.06) | +471.1 (1.03) |

Of the gap of 558 M (3.5%), none is in the heavy reductions: there the value core wins (`whnf` of 10,000 instructions and more, 0.84, 50 M saved, 34 M of it on CompStark's tactic part). Unification carries it all, `isDefEq` (+272 M) and the unifications of instance search (+301 M), most of it in large problems, which are many small steps each paying the value core's overhead (taking values apart, quoting them back for the caches); Mathlib's log holds 488 M of it. `whnf` loses only on reductions of 1,000 to 10,000 instructions (1.35), too short for evaluation to pay for the arena.

Where values belong if the term core wins: in reduction only, entered by what a reduction costs as it runs rather than by a prediction of it. The term core's `whnf` runs as it does; a reduction that goes on past a budget of steps (unfoldings, matcher and recursor steps) continues on values from there, and its result is quoted into the caches by term, where `isDefEq` and later queries find it. That keeps values where they win (CompStark's reductions, `decide`-style computation, structural recursion, long matcher chains), keeps them out of the medium reductions where they lose, and needs no rule fitted to logs (the hybrid's routing by head kind lost 4% on held-out code). Unification, instance search and `inferType` stay on terms: their work sharing is keyed by terms (see the section above), and their steps are too small for evaluation to pay.

## Handing reductions over mid-way

The branch `nbe-handover` (`--core reduce`) builds that: the term core's `whnf` and `whnfCore` count their reduction steps (unfoldings, matcher and recursor steps) since the outermost call, and a reduction past a budget continues on values, its answer quoted to the term the term core returns and cached under the same key. It is exact: the query-log replays have the term core's mismatches at every budget, and end to end no fragment changes and the pass sets are the same (902/1036 on the verification corpus, 972/991 on term-mode Mathlib). It saves little:

| budget | CompPoly | CompStark | Aeneas | CompPoly, tactic part | CompStark, tactic part | Aeneas, tactic part | Mathlib |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 1.00 | 0.99 | 1.00 | 0.99 | 0.99 | 1.01 | 1.01 |
| 8 | 1.00 | 1.00 | 1.00 | 0.99 | 1.00 | 1.00 | 1.00 |
| 32 | 1.00 | 1.00 | 1.00 | 0.99 | 1.00 | 1.00 | 1.00 |

End to end at budget 8, against the term core of the same build: 8.616 against 8.658 G on the verification corpus (0.995), 11.820 against 11.808 G on Mathlib (1.001); counting the reduction steps in every `whnfCore` call costs the term core itself 0.25%. The verification corpus's slowest declarations do not move (CompPoly's `witness_divByLinearY_decomposition`, 0.885 → 0.875 G): their matcher and recursor steps run in `whnfCore` under `isDefEq` (`kabstract`'s unifications, 90% of that declaration), each step is already expensive (tens of thousands of instructions, half of it substituting into matcher and `casesOn` bodies), and a reduction there is short in steps. Handing a matcher application to values before its first step makes that declaration slower (1.30 G): `isDefEq` goes on with the result, which must be a term, so quoting it substitutes into the alternative's body as the term core does, and the term core reuses, within a declaration, the alternative that a metavariable-free matcher application took, which values cannot key. So mid-way handover does not pay on this workload, and the hook stays on its branch.

