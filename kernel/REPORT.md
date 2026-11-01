# Rust checker: performance and correctness evidence

At `KERNEL_THREADS=4`, the delivered checker accepts all six main corpora. The primary Mathlib run takes **255.567 seconds / 5.801 GB**, or **0.08117× the official time and 54.37% of its peak memory**. The median of the 3 identical-executable Mathlib runs is 255.567 seconds. The memory target is met. The recorded timings do not establish the supplied third-place target of 0.07.

**The whole-executable set-theoretic soundness theorem remains unproved.** The completed component proofs, their premises, the finite tests, and the remaining obligations are distinguished below. Optimizing the checker does not complete the earlier missing theorem or establish protection of every accepting path under arbitrary future edits.

The current formal gate passes 169 checks: **27 positive proof roots and 142 semantic negative controls**. All 29 Rust unit tests pass. The actual Terms integration passes 9,249 cases normally and another 9,249 with every expression fingerprint forced to collide, retaining its original node-identity assertions. Rust 1.88 tests and CLI controls pass. Miri passes six term/storage tests and two name/snapshot tests. The delivered executable passes all 226 Arena cases, 56 semantic CLI cases, 82 driver cases and 10,353 False-oracle fuzz cases. Final fingerprints and measurements are indexed by `verification/results/SUMMARY.json`.

## The statement being assessed

The corrected membership condition excludes constants that depend, through their types or values and transitively through other constants, on any axiom except `propext`, `Classical.choice`, and `Quot.sound`. Valid declarations and uses of other axioms, including `sorryAx`, remain accepted. The intended model fixes False to the empty set and equality to the truth value of equality of denotations, even though membership of the excluded constants is not asserted.

Dependence includes the constructor expansion of literals. This qualification matters independently of implementation details. `verification/counterexamples/literal-excluded-axiom.ndjson` makes String empty and declares an arbitrary axiom `String.ofList : List Char → String`. Its accepted `bad : False` eliminates the empty string literal. The theorem's written syntax does not explicitly reference that axiom; the literal's constructor reading does. Excluding such implicit dependencies would make the corrected statement false. The example is an acceptance control, not a rejection manufactured to avoid the correction. The exact treatment of all dependencies and extension over excluded declarations remains an open proof obligation.

The universe assumption is ZFC with an ω-chain of Grothendieck universes. Level expressions are interpreted as naturals, including `imax u v = 0` at `v = 0`. Propositions are the two truth values; proof terms use one fixed set marker. The intended semantic argument also needs suitable marker/graph representation conditions. An axiom-free accepted identity/transport input obstructs the stronger reading requiring the same standard graph encoding to work for every externally prescribed proof set. The last section gives that argument explicitly. The finite interpreter uses an admissible ordinal-3 marker; the formal set-algebra lemmas state their representation premises rather than claiming them for arbitrary encodings.

## Build and reproduction

`build.sh` and `run.sh` implement the Arena contract. The checker reads NDJSON from standard input, writes diagnostics to stderr, and uses zero only for acceptance. `run.sh` executes the checker on `IN`. This is a single Rust process with worker threads, so its process RSS is also its whole process-tree RSS.

Rust 1.88 is the minimum supported compiler. The performance compiler is Rust 1.99.1 (`58cf8f9c3`, LLVM 23.1.1). The delivered executable SHA-256 is `875bc0e345c5311e0975cf83942000d9e3dc32d6dec586a732005dfa9bb31b6b`. Two default builds produced identical bytes, matching the ordinary-release comparison binary.

The build script selects ordinary generic CPU code generation: optimization level 3, thin LTO, one code-generation unit and overflow checks. Cargo's normal caller-flag precedence applies. The script rebuilds this crate's release artifacts before compiling, avoiding stale builds with preserved source timestamps; dependencies remain cached. Native code generation, profile weights, function alignment, size optimization and eight code-generation units were slower in their final trials. Experimental profile data and its accepted Std/CSLib training provenance remain in `verification/performance/` for reproduction, but the default build does not consume it. See `verification/performance/README.md` for details.

Useful commands, after building, are:

```sh
./build.sh
IN=resources/arena/_build/tests/init.ndjson KERNEL_THREADS=4 ./run.sh
cargo test --locked --all-features
cargo fmt --check
cargo clippy --locked --all-targets --all-features -- -D warnings
python3 verification/test_verifier_result.py
python3 verification/check_formal.py
python3 verification/check_scope_erasure.py
python3 verification/soundness_gate.py
python3 verification/driver_gate.py
python3 verification/fuzz_false.py --random-cases 10000
python3 verification/check_mutations.py
target/performance-tools/bin/python verification/performance/check_arena_cases.py
```

Verus is pinned to `0.2026.10.18.7d82994`, with its bundled Rust 1.99.1 and Z3. The workflow checks the downloaded archive SHA-256. It has been added and tested locally; no remote CI run or branch-protection configuration is claimed. The Arena scripts additionally need the runner's Python dependencies (`jsonschema`, `markdown`, `jinja2`, `pyyaml`) and installed exports. Both the corpus benchmark wrapper and the fixed regression-index wrapper call the unmodified `resources/arena/lka.py` runner with an explicit checker dictionary; neither loads a checker catalogue. The regression wrapper permits the supplied fixture-cache symlinks while restricting its index to relative fixture paths.

The paired measurement commands, run sequentially after validation, are:

```sh
target/performance-tools/bin/python verification/performance/arena_bench.py --label reproduced-checker --threads 4 init-prelude init std cedar cslib mathlib
target/performance-tools/bin/python verification/performance/arena_bench.py --label reproduced-official --official --threads 4 init-prelude init std cedar cslib mathlib
python3 verification/summarize_results.py --performance-label reproduced-checker --official-performance-label reproduced-official --hash-corpora
```

The reference option selects the provided official binary on this machine, whose fingerprint is recorded alongside its measurements. It does not build or inspect another independent checker.

## Performance changes and their correctness boundaries

| Change | Reason and preservation argument |
| --- | --- |
| Dense export-index tables with a sparse exact fallback | Consecutive indices use arrays. Sparse and arbitrary-precision natural indices keep exact lookup semantics without input-controlled giant allocation. An independent exact-map comparison covers mixed updates. |
| Imported expression storage | Imported compound records enter the checked append-only arenas without retaining a full expression lookup table. Leaf interning remains. An input may contain duplicate syntax at different IDs. Reserved signatures and nested-type mapping therefore compare syntax explicitly. |
| Compact terms and names | Nodes occupy 16 bytes on this target. Nat and String payloads are shared; empty universe arguments need no allocation or reference count. Structural names remain distinct from their displays. Immutable name snapshots share their arenas. |
| Validated interning hints | Compact fingerprint buckets retain collision chains. Every hit checks actual node structure and relevant flags. Hints carry no semantic correctness assumption, and fingerprint injectivity is never assumed. Free-variable identity has a separately verified exact cache. |
| Private worker storage | Worker writes use private suffixes, avoiding reference-count uniqueness checks on a shared input prefix. Factory, fork, freeze and rewind preserve the verified sequence and scope invariants. Scratch cache entries are cleared at rewind. |
| Bounded table-capacity reuse | Cleared scratch tables retain allocations only up to capacity 16,384. Larger tables are released. Every entry is still removed between jobs; the exact empty-map postconditions are unchanged. The primitive-key caches retain the standard RandomState model. |
| Direct scratch discard | At the worker's immutable-prefix boundary, rewind truncates the private suffix directly instead of splitting it into a temporary vector for disposal. Caches are emptied first. The same prefix, metadata and cache invariants are proved. |
| Child-derived parameter flags | Scope reconstruction uses the existing constructor's disjunction of child universe-parameter flags. False flags satisfy the same unbounded conservative invariant, allowing parameter-free terms to skip universe substitution. The payload-preservation lemma is generalized to either flag value. |
| Binder and application telescopes | Consecutive binders and application arguments are opened simultaneously. Each checked domain/argument is still checked in its preceding context. Unchecked inference omits domain substitutions whose results it never used. The shared scope engine proves the resulting substitutions. |
| Checking lambdas against expected types | Domains are inferred and checked against expected domains; the opened body is fully inferred and compared with the expected result. Successful checked facts are cached only within the Checker. The complete inference/checking-cache refinement remains open. |
| Reusing locals | A local is reusable only at an identical type, with no defining value, and above the exact free-index bounds of all expressions being opened. A finite-model counterexample guards capture of an existing variable. Local contexts are immutable once entries are created. |
| Let checking | Fully checked lets can use a fresh local definition while checking the body, then close/substitute only the resulting type. The value and annotation are checked first. Unchecked inference retains its earlier substitution behavior. This has an informal semantic justification and finite model coverage; it is outside the completed inference refinement. |
| Universe instantiation | A cache reuses constructed terms only for exactly matching parameter and level lists. Rewind clears its entries and context. A verified identity test proves when the natural valuation is unchanged. The expression traversal and joint expression/level/context invariant remain open. |
| Proposition-family classification | A verified helper recognizes a literal Π telescope ending in a sort. The shortcut requires exactly the right application arity and universe arity, then substitutes that final level and tests it against zero. It has the same result as opening that literal telescope. Other shapes take ordinary inference. The caller's semantic refinement remains informal. |
| Inline application arguments | A safe Rust buffer stores up to eight arguments inline, spilling to Vec afterward. Its append, spill, slice, mutable-slice and reverse contracts preserve an exact mathematical sequence. Spine extraction and head/arity counting are verified against an immutable AST model. No new allocator or third-party container library was added. |
| Parsing/checking overlap | The parser can append to its own suffix while workers check one immutable snapshot. It joins the old batch before freezing the suffix for the next snapshot. Lexical dependency checks still occur when declarations are read. |
| Compiler optimization | Generic code generation and profile weights preserve source behavior under the ordinary compiler-correctness assumption. They add no logical acceptance rule. All release gates use the actual executable fingerprint. |

The batch limit is 16,384. Workers are capped by the requested count, the batch size, and eight. An arbitrary large `KERNEL_THREADS` therefore does not create an unbounded thread pool on this eight-core machine.

The optimization work retained the earlier soundness repairs: full common-body-type checks for lambda congruence/eta; annotation checking for lets; exact widened scope metadata at `Bound(u32::MAX)`; arbitrary-size right shift; strict metadata/record and duplicate-key validation; validated reserved signatures; constructor typing and family-instance guards on proposition-capable iota/quotient reductions; and authorization of native arithmetic against transitive defining packages. The valid custom Nat/String and quotient controls still accept.

Experiments were kept separate from the delivered algorithm. A shared typing cache was slower and removed. An aggressive application-congruence shortcut overflowed the stack on Init and was removed. A checked-lambda shortcut did not reduce work and was removed. A substitution-cache entry carrying its argument list verified successfully but was slower, so its production representation was removed; the original semantic store contracts remain verified. Omitting shared compound hints passed the scope-meaning contracts but failed the stronger integration assertion that retained owner-created terms keep their worker identities. The original lookups and assertions are retained. A bounded syntactic-equality shortcut had successful targeted verification and negative controls, but no clear performance benefit, and is unshipped. A variant comparison using one Cargo target directory accidentally reused the same executable across copied source trees. Those records are explicitly marked invalid. Corrected `isolated-*` comparisons use separate target directories and distinct executable hashes.

## Performance measurements

The primary delivery series is `verification/results/performance/delivery-final-4/measurements.json`; the paired reference is `official-final-4/measurements.json` under that same directory. The executable fingerprint matches every release gate and two byte-identical default builds. Memory uses decimal GB.

| Corpus | Checker seconds | Official seconds | Time ratio | Checker peak GB | Official peak GB |
| --- | ---: | ---: | ---: | ---: | ---: |
| init-prelude | 0.165 | 0.361 | 0.45844 | 0.015 | 0.078 |
| init | 13.533 | 79.336 | 0.17058 | 0.496 | 0.592 |
| std | 21.486 | 150.036 | 0.14321 | 0.852 | 0.975 |
| cedar | 30.846 | 165.552 | 0.18632 | 1.252 | 1.454 |
| cslib | 90.701 | 762.255 | 0.11899 | 2.618 | 3.666 |
| mathlib | 255.567 | 3148.683 | 0.08117 | 5.801 | 10.669 |

| Identical delivered executable: Mathlib run | Seconds | Ratio to final reference | Peak GB |
| --- | ---: | ---: | ---: |
| selected-plain-4 | 224.245 | 0.07122 | 5.803 |
| delivery-final-4 | 255.567 | 0.08117 | 5.801 |
| delivery-repeat-final-4 | 257.235 | 0.08170 | 5.808 |

The median Mathlib time is 255.567 seconds (0.08117× this reference). The memory target is met. The recorded timings do not establish the supplied third-place target of 0.07.

The supplied starting measurements were 0.50× official time and 17.4 GB for Mathlib. The primary delivered figures are 0.08117× and 5.801 GB; peak memory falls by 66.66%. The earlier complete official reference was 3,073.614 seconds / 10.668 GB. Against that denominator, the same primary run is 0.08315×. This sensitivity and the repeat range matter: the development minimum and an unshipped 223-second prototype are not delivery scores.

Both binaries are selected explicitly through the unmodified Arena runner at `KERNEL_THREADS=4`. The runs are sequential, with no competing checker, compilation or verifier work from this task. This task has an eight-CPU affinity and 20 GiB memory limit. This checker uses one process with threads, so its RSS is its whole process-tree RSS. Normal parsing, checking and disposal are included. Official stdout reports acceptance; this checker keeps stdout empty.

Compiler comparisons are recorded in `compiler-configurations.json`, `compiler-supplement-configurations.json`, `final-compiler-options.json`, `final-cgu8-build.json` and `delivery-compiler-selection.json` under `verification/results/performance/`. They use immutable executable snapshots and distinct target directories. Optional compiler settings did not establish a repeatable advantage; the default uses ordinary generic code generation. The anonymized supplied leaderboard is the only independent-checker comparison consulted.

## What the semantic argument would prove

The proof program follows the supplied sketch without treating agreement with Lean as soundness. For a dependency-closed relevant environment, universe valuation and satisfying local assignment, the interpretation needs three connected properties:

1. Successful full inference/checking establishes well-denotedness, a denoted type, and membership of the term in that type.
2. Successful conversion preserves denotations in the cases where a caller uses that fact. Common-type premises supply the proof/data separation needed when either term could be the proof marker.
3. Reduction preserves well-denotedness and non-proof denotations under the premises actually checked by the reduction rule.

A declaration-by-declaration construction then assigns definitions their values, theorem proofs the marker, approved axioms their valid set interpretations, inductives their fixed points, and recursors functions satisfying their computation equations. This would establish the corrected membership assertion and the fixed meanings of False and equality. None of these three entire executable relations has yet been refined and proved for all Rust branches, caches and callers.

The scope proofs already provide a useful part of this induction. The executable traversal uses exactly the bodies Verus checks. Under its store interface, lifting, single and simultaneous substitution, and free-variable abstraction preserve the unfolded tree. The owned backend implements that interface with exact scope metadata, checked factories, immutable-prefix extension and cache consistency. Returning the original term for empty/closed substitutions, or using the newest argument for a term whose exact loose scope is one, is justified by unbounded syntax lemmas. Retaining a simultaneous cache requires the same argument sequence; single substitution and abstraction preserve that sequence. The actual Terms adapters and the integrated context/universe premises still need their whole-program correspondence proof.

Universe comparison, normalization, scope checking, allocation and substitution use actual production bodies with natural-valuation statements. In particular, a successful sufficient comparison is valid for every natural assignment, including zero branches of `imax`. Normalization and substitution preserve those readings. Conservative parameter flags justify only the skips their contracts state. They do not by themselves prove every caller has a valid paired expression/level store.

The set-algebra models use ISet/IMap rather than finite containers. Product/lambda lemmas cover application membership, beta, eta, collapsed proof functions, the empty domain and proof/data separation. Lambda congruence has the common body-membership premise: bare untyped body equality is insufficient when an empty-domain lambda collapses to the marker. The runtime compares fully inferred body types at the innermost lambda/eta level; outer telescope levels compare domains. The finite interpreter retains a counterexample to omitting that premise.

Logical lemmas establish uniqueness of inhabitants of truth values, emptiness of False, equality introduction/elimination, propositional extensionality and choice. Quotient lemmas cover equivalence closure for arbitrary relations, representative-independent lifting, dependent proposition induction and proof irrelevance. These results have explicit hypotheses; they are not already a refinement of `quotient.rs` or every conversion shortcut.

For data inductives, a strictly positive accessible constructor operator has a least fixed point inside a sufficiently closed universe, with injective tagged constructor tuples. Mutual and nested families need a simultaneous construction and a proof of the implemented translation/restoration. Proposition-valued fibres instead use truth values and the allowed elimination restrictions. The abstract fixed-point and fold-constancy lemmas are checked. The positivity validator, generated types/rules/flags, nested restoration, and their correspondence to that construction are still unproved. Comparing supplied recursors against an internal generator does not prove the generator semantically correct.

Iota on a family whose level may be zero needs more than equality of proposition-valued result types. The runtime checks the normalized constructor application fully and compares the family, universe instances, parameters and indices against the expected major premise. Quotient reductions at source levels that may be zero have an analogous guard. The premise's universe, rather than a proof's normalized constructor universe, controls the guard. These checks are retained by the optimizations; the full semantic case analysis remains to be connected to the executable.

Nat/String literals use their constructor forms. Binary arithmetic is enabled only after comparing the supplied transitive defining packages to pinned reference terms. This avoids assuming equations merely from names such as `Nat.add`. The native right-shift implementation has an unbounded digit/word proof with explicit BigUint API models. The other arithmetic equations and the complete pinned-package/constructor correspondence still need their semantic proofs. No consistency or correctness of the official kernel is assumed to prove those equations.

## Completed formal coverage

The current gate uses immutable source snapshots, pinned tool fingerprints, minimum positive-result counts and semantic negative controls. Compiler errors, verifier crashes, resource exhaustion, timeouts, zero verified functions, inert edits and missing roots are not successful negative controls. The parser for verifier results has its own regression tests. Source/wrapper files reject proof holes or added assumptions, except for the explicit general-purpose-library specification files. The actual function-body macros erase contracts and ghost assertions without replacing executable algorithms.

Counts below include imported results rechecked by each root. They overlap and are not a count of independent theorems.

| Positive root | Verified results | Main boundary |
| --- | ---: | --- |
| polynomial comparison (`production`) | 10 | Sufficient universe comparisons under all natural valuations |
| universe normalization | 56 | Actual level AST/arena, prefix and valuation premises |
| level scope | 16 | Actual parameter-occurrence checking |
| level store/substitution | 95 | Allocation, validated hints, max/imax, valuation substitution and identity |
| scope index operations | 9 | Exact natural index/count relations |
| arbitrary right shift | 18 | Four explicit BigUint arithmetic API specifications |
| arena | 10 | Actual immutable-prefix/private-suffix storage; one Arc API model |
| primitive cache | 14 | Injective 96-bit tuple encoding and exact primitive-key map semantics |
| interner | 16 | Ownership/freeze behavior; hints have no semantic hash invariant |
| node equality | 30 | Exact immediate descriptions; explicit BigUint equality/clone APIs |
| structural comparison/spines | 59 | Acyclic immutable AST; exact syntax, Π tails, head, arity and argument order |
| empty universe arguments | 7 | Exact sequence through construction, access and cloning |
| inline arguments | 9 | Exact sequence through inline/heap operations and slice borrowing |
| metadata | 98 | Exact loose/free counts, shapes and justified skips |
| owned backend | 216 | Actual construction, caches, traversal interface, fork/freeze/rewind |
| driver helpers/schedule model | 16 | Actual count/error/status helpers; abstract all-schedule model |
| substitution model | 34 | Unbounded trees, binders, readings and block/single scope identities |
| DAG model | 47 | Prefix, unfolding, metadata and cache lemmas |
| abstraction model | 57 | Exact free-variable abstraction and reading correspondence |
| shared scope engine | 91 | Actual generic traversal under its interface contracts |
| lambda model | 2 | Common-type/separation and extensionality premises |
| product model | 9 | Explicit representation, membership and domain premises |
| quotient model | 22 | Equivalence, representative and proposition premises |
| fixed-point model | 10 | Abstract monotone family/operator premises |
| fold-constancy model | 4 | Recursor/proof-fibre hypotheses |
| logical model | 14 | Truth-value, equality, choice and elimination premises |
| marker obstruction | 3 | Conditional representation obstruction; inhabited example |

These statements constrain arbitrary future edits to the covered bodies, assuming the statements and verification infrastructure retain their meaning. The negative controls exercise wrong indices, reversed comparisons, false positivity, wrong hashes/hits, stale caches, broken prefix handling, unchecked hints, incorrect flags, argument loss/reordering, wrong telescope classification and missing model hypotheses. This is stronger than comparison with a reference checker on examples. It remains narrower than a theorem about the entire executable.

## Finite validation and what its oracle means

All six supplied main corpora accept on the delivered executable; the measurements above identify the paired reference. Completeness here means the available corpus evidence requested by the task. Universal termination/completeness, especially beyond representation or resource bounds, is not claimed.

The release evidence includes:

- **29 unit tests**, including independent finite-set interpretations of inference, checking, conversion and reduction. Higher-universe and infeasibly large readings are recorded as skips; they are not counted as model successes. Context freshness, arity/universe classification, cache rewind and immutable snapshots have dedicated controls.
- **56 semantic CLI cases**, across four thread settings. These reject axiom-free bad proofs of False, universe-membership and literal/arithmetic counterexamples while accepting the arbitrary-axiom, marker, custom-definition and quotient controls.
- **82 byte/driver cases**, including malformed and duplicate records, invalid UTF-8, trailing data, unset/non-UTF-8 thread settings, invalid numbers and maximum-usize configuration. Stdout and exit codes are checked.
- **226 Arena cases**, including all available performance cases: 128 acceptance controls, 72 rejection controls, and 26 cases whose Arena specification permits either outcome. Their expected labels are test specifications; passing them is not a set-theoretic soundness argument.
- **18,498 integration comparisons**: 9,249 normal and 9,249 with all fingerprints colliding. A direct tree reader supplies lifting/substitution/abstraction and reconstruction oracles. Distinct arguments cross inline and heap capacities, and the actual Terms adapter's maximal spine reconstructs the original tree.
- **10,353 False-oracle fuzz cases**, seed 7935241: 18 positive controls and 10,335 negative cases. The seed prefixes contain no unapproved axioms, preserve canonical empty False, and reach the varied suffix. A final axiom-free `bad : False` cannot have a member in any model. The campaign varies existing/generated expressions, thread settings and old/new batch boundaries, including 16,383/16,384/16,385/32,768. Positive controls prevent vacuous blanket rejection. Timeouts are inconclusive failures.
- **20 compiled source mutations**, with a passing baseline. Nineteen are detected by unit/CLI tests. The large-right-shift shortcut survives the finite suite and violates the unbounded formal statement; its Verus negative control rejects it. A first rewind mutation removed only one of three redundant resets and was behaviorally redundant. The recorded final mutation removes the complete reset sequence and is detected. No surviving harmful finite mutation is relabelled as a proof.
- **Rust 1.88**: all 29 tests, release compilation, and the semantic/driver CLI suites pass. **Miri**: six term/storage and two name/snapshot tests pass. These are selected executions, not universal memory or concurrency proofs.

The full testing and proof records distinguish source revisions and immutable executable snapshots. Historical runs are not silently relabelled as current. `verification/results/proof-audit-before-performance-delivery.md` preserves the earlier audit and its historical corpus results; `performance/` records both successful and abandoned experiments.

## Bytes, batches and threads

A successful return requires every parsed declaration check to succeed. Plain declarations are queued after lexical dependency checks; inductive and quotient packages are validated synchronously. The parser cannot enable a forward reference by delaying a job. Its dependency-seen array records only dependency traversals that succeeded against an environment whose declarations remain present; it does not stand for completed type checking. The full arbitrary-byte parser correspondence is nevertheless unproved.

Workers receive immutable term/name prefixes and a declaration snapshot. The parser appends privately; joining the previous batch drops its readers before the suffix is frozen for the next batch. Arena freeze preserves every sequence element. Checker contexts/caches are private, and scratch rewind clears caches whose identifiers could otherwise be reused. The joint environment/Terms/context invariant still requires its proof.

For the current loop, let N be a nonempty batch size and W its actual workers. N ≤ 16,384 and W = min(requested, N, 8), with W positive. Atomic `fetch_add` has a single modification order and returns distinct successive indices until wrapping. Each worker has at most one active job and stops on its first out-of-range claim. Thus at most N+W ≤ 16,392 claims occur, so the target usize cannot wrap. If every worker returns successfully, every in-range claim completed a successful check; every index below N was claimed. All handles are joined, and the verified sticky-error aggregator preserves any error. A spawn error, panic, parse error or failed check prevents successful return. Drop joins pending work on error paths; the successful path has already checked its verdicts explicitly.

`verification/verus/driver.rs` proves the abstract coverage invariant for natural job/worker counts and arbitrary schedules. It accounts for completed, active and stopped workers without requiring fairness to describe a successful stop. The mapping of the concrete atomic/thread/Vec operations and process exits to those transitions is a hand argument, conditional on standard-library/OS guarantees. The helper contracts concern normal returns. A future premature success exit elsewhere is outside those completed contracts.

## Trust and remaining obligations

The proof components rely on Verus, its translation/erasure, Z3, vstd's mathematical and standard-library models, Rust ownership/Arc/collection semantics, and their implementation/compiler/OS/hardware correspondence. The ordinary compiler-correctness assumption includes native and profile-guided optimization. Profiles are numerical hints, not proof certificates.

The added Arc specification models `Arc::get_mut`: success borrows the original pointee and failure leaves it unchanged; it does not assume success or uniqueness. BigUint is an opaque external type with explicit models for digit extraction/construction, zero, conversion to u64, equality and cloning where needed. General arithmetic, JSON and unchecked outer checker caches still rely on their general-purpose libraries (`serde_json`, `num-bigint`, `num-traits`, `num-integer`, `rustc-hash`, and std). Verified interning does not assume a custom AST Hash/PartialEq/Clone law or a correct/injective fingerprint. The actual derivations/code using other library operations remain in the end-to-end trust analysis.

The following are missing, rather than silently assumed established:

1. An integrated invariant for the outer parser, names/environment, paired expression/level stores, local contexts and all entry premises. Expression-level universe instantiation, its context cache and the parser's exact declaration correspondence need refinement.
2. The simultaneous inference/checking/conversion/reduction semantic induction over every executable branch and cache fact. In particular, unchecked inference and every fast return need exactly the well-denotedness/common-type premises their callers supply.
3. The accessible fixed-point construction for actual inductive/mutual/nested packages, generated/restored recursor correspondence, positivity/universe restrictions, projections, structure eta, quotients and their executable guards.
4. The exact corrected axiom-dependency exclusion and environment-extension argument, including implicit literal/computation dependencies, and semantic equations for the pinned arithmetic packages.
5. A whole-process theorem from arbitrary stdin bytes and every thread setting to constant membership, False and equality. This must include scheduling refinement, process-exit plumbing and every accepting path.

Rerunning the gates protects the verified statements, not every possible future modification to unverified code. A future change could accept a bad input outside every finite test while leaving all component theorems true. The user's full arbitrary-future-change requirement therefore remains unmet until the integrated theorem is completed and made a mandatory gate. Neither a large test count nor agreement with the official kernel closes that gap.

No code, documentation or write-up of another independent Lean checker was consulted. Reference material consists of the task/sketch, permitted official Lean source, export-format documentation, supplied corpora and Arena runner, the permitted anonymized leaderboard, and general Rust/Verus/LLVM/toolchain/library material. Other-checker-labelled corpora were not opened.

## Marker and graph-encoding qualification

The marker qualification can be sharpened into an obstruction if “fix a set •” means **every externally prescribed marker with fixed standard graph encoding**. `marker-identity.ndjson` is a 62-record, axiom-free export accepted under threads 1, 2 and 16. It contains only the following ordinary definitions/theorems (membership of constants is all the argument needs; it does not assume definitions denote their bodies):

```lean
def modelIdentity (A : Type) (a : A) : A := a
theorem modelForward (A : Type) (a : A) (P : A → Prop) :
    P a → P (modelIdentity A a) := fun h => h
theorem modelBackward (A : Type) (a : A) (P : A → Prop) :
    P (modelIdentity A a) → P a := fun h => h
```

With Kuratowski graphs, set d₀ = ∅, d₁ = {∅}, A = {d₀,d₁}, and choose • to be the graph of the identity function on A. This marker is a finite set in the universes, differs from A and is not an element of A; therefore A belongs to Sort 1. Write S for Sort 1. The type of modelIdentity denotes a dependent function set on S: the fibre A → A contains four distinct graphs, so not all its fibres are truth values. Membership forces modelIdentity's value to be a graph g on S, not • (its domain S contains at least A and the two truth values, whereas • has domain A). Thus f = g(A) is one of the four graphs A → A.

Choose the predicate graph Q on A with Q(d₀) = {•} and Q(d₁) = ∅. It belongs to the denotation of A → Prop and is not •. Nonemptiness of a Π reading implies nonemptiness of every fibre, in both branches of the task's Π definition. Therefore membership of modelForward and modelBackward forces the two displayed implications to have nonempty readings at every admissible A, a and P.

If f differs from •, ordinary graph application gives f(dᵢ) ∈ A. Forward at d₀ forces Q(f(d₀)) nonempty, hence f(d₀) = d₀. Backward at d₁ forces Q(f(d₁)) empty, hence f(d₁) = d₁. This makes f the identity graph •, a contradiction. If f is •, the special application rule gives f(d₀) = f(d₁) = •. Whatever set X the untyped reading assigns to Q(•), forward at d₀ forces X nonempty and backward at d₁ forces X empty. This is again a contradiction, independently of how out-of-domain graph application is totalized.

`verification/verus/marker_obstruction.rs` checks the algebraic core in three results without extra assumptions or unwind bounds. For arbitrary value type V, encode(x,y) represents a graph on two distinguished points a,b. Suppose the proof marker equals encode(a,b), proof application always returns the marker, and a non-marker graph returns its two components. A predicate distinguishing a and b cannot be preserved in both directions by any of the four graph candidates. If the candidate is the marker, both observations query the same value; otherwise the observations force its components to be a and b, making it the marker after all. A concrete natural-number encoding satisfies all these representation laws, so the premises are inhabited. Three negative controls drop the marker collision, proof-application law or predicate orientation and fail verification. This is a checked abstract algebra obstruction, with the full connection to the ZFC graph example given in the preceding paragraphs; it is not a verified construction of the complete universes or full constant-membership interpretation.

Consequently the proof development's choice of a suitable marker/representation is material. This is not a rejection test for the checker: the three declarations are valid and must accept. This valid input is also retained as an acceptance control, rather than weakening completeness to evade the obstruction. The obstruction concerns the stronger interpretation that the same fixed graph encoding must work for every arbitrary proof set. Allowing the model construction to choose a suitable marker (as the finite interpreter's ordinal-3 choice does), or explicitly supplying appropriate representation conditions, avoids this particular obstruction. The remaining executable proof obligations still exist under that intended interpretation.
