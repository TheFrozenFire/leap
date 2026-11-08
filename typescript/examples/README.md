# TypeScript examples

This Lean 4.35.0 Lake package contains TypeScript programs and correctness proofs for shallow models over the reference semantics' binary64 `JS.Number`. It requires [`../semantics`](../semantics) by path and uses Lean's standard library without Mathlib.

Run `lake build` in this directory to check all definitions and proofs.

The [`sorting/`](sorting) sources contain insertion sort and merge sort, with their correctness stated as [contracts](#contracts) in JSDoc tags. Insertion sort is two modules: [`insert.ts`](sorting/insert.ts) defines `insert` and the `@spec` predicate `isSorted`, and [`sort.ts`](sorting/sort.ts) imports both, `insert` for its body and `isSorted` for its contract. [`Sorting/Insert.lean`](Sorting/Insert.lean), [`Sorting/Insertion.lean`](Sorting/Insertion.lean) and [`Sorting/Merge.lean`](Sorting/Merge.lean) invoke `verify_ts` for the three modules, in the namespaces `Sorting.Insertion` and `Sorting.Merge`, and prove the obligations the automation leaves open; `Sorting/Insertion.lean` imports `Sorting/Insert.lean`, so `sort.ts`'s model calls `insert.ts`'s, its link uses `insert_link`, and its proofs use `insert_spec`, each checked once. The models are Lean functions over an explicit state with the programs' variable names ([the generator](../parse/README.md#generating-verified-models)): array lengths are naturals, counters are integers with checked arithmetic, and JavaScript's `a <= b` tests `JS.Number.lessThan b a = some false`. A model returns `some` of the program's result, or `none` where the program leaves the modelled fragment, for instance an allocation beyond the array capacity `2^32 - 1`.

The semantics package's [`JS.Verify.Lib`](../semantics/JS/Verify/Lib/README.md) defines `le`, `Sorted` (all earlier elements compare `<=` all later elements), and `NoNaN` (every element's `isNaN` is false), with the Number, array, sortedness, permutation and merge-invariant lemmas the hand proofs use, and bridges from the contracts' forms (`isSorted_some_iff`, `sorted_bang_iff`, `noNaN_bang_iff`, `bounds_bang_iff`).

The contracts of `insert`, `sort`, `merge` and `mergeSort` state that each returns a permutation of its input, for every input including NaN, and a sorted array when no element is NaN (and, for `insert` and `merge`, when the inputs are sorted). `insert` and `merge` require that their result fits in an array. The loop of `merge` has an invariant: what is in `result` and what remains of the inputs is a permutation of the inputs, and, under the same condition, `result` is sorted and no greater than anything that remains; its `@decreases` tag counts what remains of both inputs. `sort_spec`, `mergeSort_spec` and the other `_spec` theorems are generated from these contracts once their obligations are proved. For both sorts, the counterexample theorems prove that `[1, NaN, 0]` produces `[0, NaN, 1]` and that this output is not sorted, by kernel evaluation of the models.

[`Sorting/LinkSort.lean`](Sorting/LinkSort.lean) and [`Sorting/LinkMergeSort.lean`](Sorting/LinkMergeSort.lean) combine the generated link theorems with the `_spec` theorems: a call of the deep `sort` or `mergeSort`, from a world whose closure environment binds the module's functions, and for `sort` the imported `insert` with the environment of `insert.ts`, on an array of at most `2^32 - 1` elements without NaN, returns an array holding a sorted permutation of it, and keeps every other cell of the caller.

[`Sorting/Safety.lean`](Sorting/Safety.lean) applies the [type system](../semantics/JS/Types)'s safety theorem to `insert.ts` and `mergeSort.ts`, the sorting modules without imports; the type system checks a module without imports or re-exports, so `sort.ts` is outside it. The type checker, evaluated in the kernel, accepts them (`insert_hasModule`, `mergeSort_hasModule`). So evaluating either module from the initial realm, for any fuel, never reaches unsupported behavior, and when it completes it binds the exports to functions of their declared types.

[`Generated.lean`](Generated.lean) verifies the modules in [`generated/`](generated), including recursive array operations, loop accumulators, assignment expressions, counter-loop exits, `for-of` iteration, boolean and string arrays, UTF-16 strings and templates, flat records and record arrays, an argument-array effect, and mutually recursive functions. Contracts in the sources state a functional specification for each extension: copying returns its input, reversal its reverse, concatenation the two inputs in order, the accumulator result is three times the input length (with a loop invariant), string copying preserves code units, formatted labels have the expected UTF-16 length, swapping record fields is an involution, in-place append adds the value after the old contents, and the mutually recursive length predicates are complementary. The automation proves all of them except the last, whose proof by induction on the length is in `Generated.lean`.

Lake tracks the TypeScript sources and generator files as dependencies, so editing a program or the translator rechecks the generated links.

[`estoolkit/`](estoolkit) holds `sum` and `mean` from [es-toolkit](https://github.com/toss/es-toolkit) at commit `c70e15eab45a4b6e34a3c29041ded945266a20d7` ([LICENSE](estoolkit/LICENSE)), where `mean` imports `sum`. The sources are es-toolkit's `src/math/sum.ts` and `src/math/mean.ts` with contract tags added. Their contracts are the documented results for an empty array: `sum` returns `0`, which its loop invariant carries, and `mean` returns `NaN`. [`EsToolkit/Sum.lean`](EsToolkit/Sum.lean) verifies `sum.ts`; [`EsToolkit/Mean.lean`](EsToolkit/Mean.lean) imports it and verifies `mean.ts`, whose generated proof of termination and hand proof of the postcondition use `sum_spec`, and states `mean_empty`: a call of the deep `mean`, from a world binding `mean` and the imported `sum`, on an empty array returns NaN.

The [TheAlgorithms case study](thealgorithms/README.md) pins fifteen real search/sort implementations. [`TheAlgorithms/`](TheAlgorithms) verifies linear search and merge sort with contracts; [`TheAlgorithmsShallow/`](TheAlgorithmsShallow) generates the models and links of nine more algorithms with in-place writes, swaps, nested loops and calls between helpers, and states the correctness of bubble, insertion and selection sort and of both binary searches as contracts whose obligations their hand proofs discharge.

## TypeScript display and counterexamples

Import `JS.Verify` and use `set_option ts.pp true` to display the shallow model vocabulary in goals and hovers. `verify_ts` enables this option in its surrounding scope. Set `ts.pp false` to inspect the Lean representation. Proofs still use ordinary Lean syntax: the display translates comparisons to `<`, `<=`, `===` and `!==`, array sizes and extracts to `.length` and `.slice(...)`, immutable pushes to `[...xs, x]`, Number arithmetic to `+`, `-` and `*`, model applications to calls, and generated records to object literals. Number bit patterns print as round-tripping decimal literals, with `NaN`, infinities and `-0` preserved; UTF-16 strings preserve lone surrogates as `\uXXXX` escapes. Expressions outside this vocabulary retain their Lean notation.

[`Display.lean`](Display.lean) checks the presentation on the generated models and a sort-proof goal. It also demonstrates `#ts_check`:

```lean
#ts_check ∀ left right : Array JS.Number,
  JS.Verify.Lib.Sorted left → JS.Verify.Lib.Sorted right →
    (Sorting.Merge.merge left right).all (decide <| JS.Verify.Lib.Sorted ·)
```

The command evaluates executable models on 512 repeatable edge-case and pseudorandom inputs and reports the first falsifying assignment in TypeScript syntax. The merge conjecture fails because the singleton inputs can contain NaN, even though each input is sorted. `#ts_check ∀ xs : Array JS.Number, (Sorting.Merge.mergeSort xs).all (·.size = xs.size)` exercises a true property and reports that no counterexample was found. This is bounded testing, not a proof; the kernel-checked correctness theorems are the sorts' `_spec` theorems.

Inputs may be `JS.Number`, `Nat`, `Int`, `Bool`, `JS.JSString`, small arrays of these, or generated records. Number cases include both zeros, NaN payloads, infinities, subnormals and safe-integer boundaries; string cases include lone and paired surrogates. State the property with leading universally quantified inputs followed by decidable preconditions and a decidable conclusion. An executable `Decidable` instance is required; unsupported input types and non-executable propositions produce an error. Inside a proof, `ts_counterexample` tests the current goal with local hypotheses as preconditions, reports the same diagnostic, and leaves the proof goal untouched.

## Contracts

A function's contract is a set of JSDoc tags on its declaration, and a loop's invariant a JSDoc comment on the loop. Their expressions are TypeScript, which the frontend parses with the TypeScript parser at their position in the module and type-checks with `tsc` against [`spec.d.ts`](../parse/spec.d.ts), the ambient declaration of the contract vocabulary; the checker binds `result` to the function's return type and each quantified variable to `number`. `node ../parse/contracts.ts FILE.ts` prints the module's JSON with its contracts next to it, each with its kind, position, text and the expression in the module's syntax.

| tag | on | Lean |
| --- | --- | --- |
| `@requires e` | function | the hypothesis `requires_k : ⟦e⟧` of each of the function's obligations and of its `_spec` theorem, where `k` is the tag's index among the function's `@requires` tags; a call of the function obliges its caller to establish it (below) |
| `@ensures e` | function | the obligation `f.ensures_k : ∀ params, oks → requires → ∀ r, f params = some r → ⟦e⟧`, where `k` is the tag's index among the function's `@ensures` tags and `result` is `r`; with `f.returns : ∀ params, oks → requires → ∃ r, f params = some r`, the generated `f_spec` states that the model returns a result with every postcondition |
| `@invariant e` | `while` or `for` loop at the top level of its function | the definitions `f.loop_k.invariant`, the conjunction of the loop's invariant tags over the state, and `f.loop_k.frame`, what the loop keeps (the variables it does not write, the parameters among them equal to the arguments, the size bounds of arrays and integers and the counters' signs), where `k` is the loop's index in its function; the obligations `f.loop_k.init` (both hold of the state at the loop, `f.loop_k.entry`, after the declaration in a `for (let …)` head, whose variable the tags may mention) and `f.loop_k.preserved` (`SM.LoopStep`: from them an iteration whose test holds is not stuck, and keeps them and decreases the measure unless it leaves the loop); and the generated `f.loop_k.exit` (`SM.LoopExit`: the loop ends at a false test or by the body's `break` or `return`) |
| `@decreases e` | recursive function or loop | the measure of the model's well-founded recursion or loop, replacing the sizes of the array parameters or the counter's distance to its bound |
| `@spec` | function | the model stays reducible and has no obligations; contracts call it as a function |

Every obligation also has the implicit hypotheses `hok_i` of its parameters: arrays have at most `2^32 - 1` elements and integers are safe. The models' pieces for the automation and for hand proofs are named: a loop's `f.loop_k.cond`, `.body`, `.update` and `.measure`, and for a loop body without `break` or `return` the rewrites `f.loop_k.no_break` and `f.loop_k.no_return`.

The meaning of a contract expression is its translation over the models, so a contract means what the code means: comparisons and arithmetic on numbers are binary64. Lengths and quantified variables are naturals, counters and integer variables are `Int`; a comparison between a natural and an integer converts the natural.

| TypeScript | Lean |
| --- | --- |
| `xs.length`, `s.length` | `xs.size`, `s.length` (a natural) |
| `a + b`, `a - b`, `a * b` on naturals and integers | the same operations on `Int` |
| `a + b`, `a - b` on numbers | `JS.Number.add a b`, `JS.Number.sub a b` |
| `a < b`, `a <= b`, `a > b`, `a >= b` on numbers | `lessThan a b = some true`, `lessThan b a = some false`, `lessThan b a = some true`, `lessThan a b = some false` |
| `a === b`, `a !== b` on numbers | `JS.Number.equal a b = true`, `= false` |
| `===`, `!==`, `<`, `<=` on integers and strings | `=`, `≠`, `<`, `≤` |
| `a === b` on Booleans | `⟦a⟧ ↔ ⟦b⟧` |
| `!e`, `a && b`, `a \|\| b` | `¬⟦e⟧`, `⟦a⟧ ∧ ⟦b⟧`, `⟦a⟧ ∨ ⟦b⟧` |
| `!a \|\| b` | `⟦a⟧ → ⟦b⟧` |
| `xs[i]` | `xs[i]!` |
| `xs.slice(i, j)`, `[...a, x]`, `c ? a : b`, `p.x`, templates, string methods | as in code |
| `f(x)` | `f x = some ⟦…⟧` in a comparison with a value, `f x` otherwise |
| `result` | the model's result `r`; of a function returning `T \| null`, `r.getD 0` |
| `result === null`, `result !== null` | `r = none`, `r ≠ none` |
| `forall(i, range, body)` | `∀ i : Nat, ⟦range⟧ → ⟦body⟧` |
| `exists(i, range, body)` | `∃ i : Nat, ⟦range⟧ ∧ ⟦body⟧` |
| `same(a, b)` | `⟦a⟧ = ⟦b⟧`: the same numbers bit for bit, arrays element by element, records field by field |
| `permutation(a, b)` | `⟦a⟧.toList.Perm ⟦b⟧.toList` |
| `old(e)` | `⟦e⟧` over the arguments as passed; in `@ensures`, a parameter the function writes denotes its final contents |
| `Number.isNaN(x)` | `x.isNaN` |
| `String(n)` | `n.toJSString` |
| `xs.toReversed()` | `xs.reverse` |

### Obligations and their proofs

`verify_ts` elaborates each obligation's statement and tries its generated proof. An obligation it proves becomes a theorem by its name; one it does not is a residual obligation. A residual obligation is proved in the Lean file of the `verify_ts` command, after it, by its name alone: `theorem merge.ensures_2 := by …`, whose statement is the generated one with its binders introduced under their TypeScript names. An obligation that uses another obligation or theorem waits until it exists, and its generated proof is tried again then, so a callee's residual proof also closes its callers' obligations where the automation can. At the end of the file each obligation still open is an error at the `verify_ts` command, beginning with the TypeScript position of its contract and showing its statement; `#ts_obligations "file.ts"` lists the open ones with their statements, and `set_option ts.traceObligations true` before `verify_ts` reports why each generated proof fails. Names do not depend on line numbers: they are the function, the kind, and the tag's index in its function (`f.ensures_2`), the loop's index for loop obligations (`f.loop_1.preserved`), and the callee and the index of the call among the function's calls of it for preconditions (`f.«g_1».requires`).

A call of a function with `@requires` tags at the top level of its caller obliges the caller to establish them: `f.«g_k».requires` states the callee's preconditions, and the bounds of its array and integer arguments, for the arguments the model computes at the call, from the caller's state there (`f.at_j`, the state at the caller's top-level statement `j`). Callers see a callee only through its `_spec` theorem, also a callee imported from another verified module: after its contract the models are `@[irreducible]`, except those of `@spec` functions; recursive models are well-founded definitions, irreducible already. An obligation of a recursive function has, for every function of its component, the hypothesis `ih_g`: `g`'s contract for arguments with a smaller measure. The generated `f_spec_lt` combines them by induction on the measure.

### The automation

The generated proof of an obligation unfolds its function's model once and the model's statements with the simp set `ts_model`, runs each loop before the obligation's position from its entry state with `ts_loop`, which replaces the loop's outcome by what `f.loop_k.exit` says of it, runs the rest with `ts_exec`, and closes each remaining goal with `ts_auto`.

`ts_exec [facts]` executes a model on a symbolic state: it introduces leading binders, simplifies with `ts_model`, decides tests from hypotheses or arithmetic, takes hypotheses apart, substitutes equations of variables, and splits executable tests and values. It abstracts nested proof terms when looking for executable branches. Call contracts are selected by their model's name before their side conditions are proved, including calls exposed as equations in computed arguments; `ts_side` uses permutation lengths and slice arithmetic to establish capacities. A call whose contract preconditions cannot be proved remains open. An unprocessed loop stops execution with a diagnostic requesting an invariant and `ts_loop`. Search has at most 64 steps on each path and 512 steps across all branches.

`ts_auto [facts] [eqs]` tries hypotheses, arithmetic, permutation lengths and structural permutation composition before simplifying with `ts_simp` and `ts_measure`. It canonicalizes index-based no-NaN and sortedness predicates, and finishes with arithmetic or bounded `grind` saturation (three generations and four splits). The structural permutation stage runs before simplification expands array slices into list operations. `ts_spec_equations` caches each specification model's unfolding equation and its specialization to empty array arguments once per function, so obligations can simplify literal empty-array calls without repeatedly unfolding the model.

The generated stages are model normalization, loop handling, execution and closing. Model normalization, loop handling and closing have fixed budgets of 40,000 heartbeats; execution has 80,000, or 200,000 for a function with annotated loops. These limits are independent of heartbeat options in hand proofs. `ts.traceObligations` reports each stage's elapsed milliseconds and goal counts, the stage that fails, and total time for each automatic or residual obligation. Proof validation reports incomplete proof terms separately. Generated contract theorems are reported separately from obligations.

### A worked example

[`generated/accumulators.ts`](generated/accumulators.ts) states its result with a postcondition and its loop with an invariant:

```ts
/** @ensures result === xs.length * 3 */
export function accumulators(xs: number[]): number {
  const left: number[] = [];
  const right: number[] = [];
  let i = 0;
  let count = 0;
  let total: number = 0;
  /** @invariant i <= xs.length && left.length === i && right.length === i && count === i */
  while (i < xs.length) {
    left.push(xs[i]);
    right.push(xs[i]);
    total += xs[i];
    count += 1;
    i += 1;
  }
  return left.length + right.length + count;
}
```

The generator emits `accumulators.loop_1.invariant s`, the conjunction `s.i ≤ s.xs.size ∧ s.left.size = s.i ∧ s.right.size = s.i ∧ s.count = s.i` over the state `s`, its frame `accumulators.loop_1.frame xs s₀ s` (`s.xs = xs`, the arrays' sizes at most `2^32 - 1`, the integers safe, `0 ≤ s.i` and `0 ≤ s.count`), and four obligations. `accumulators.loop_1.init` and `accumulators.loop_1.preserved` are proved by running the declarations and the loop body: the pushes stay within capacity since `s.left.size = s.i < s.xs.size`, and the counters stay safe. `accumulators.returns` and `accumulators.ensures_1` run the declarations, replace the loop by its exit (the invariant with `s.i = s.xs.size`), and compute the result `3 * xs.size`. `accumulators_spec` follows.

In [`sorting/mergeSort.ts`](sorting/mergeSort.ts) the automation proves `merge`'s termination and its permutation postcondition from the invariant, but the invariant's preservation is residual. `#ts_obligations` shows its statement:

```lean
theorem Sorting.Merge.merge.loop_1.preserved -- sorting/mergeSort.ts:42:3: loop invariant preservation
  ∀ (left right : Array JS.Number),
    left.length ≤ 4294967295 →
      right.length ≤ 4294967295 →
        left.length + right.length ≤ 4294967295 →
          ∀ (s₀ s : merge.State),
            merge.loop_1.frame left right s₀ s →
              merge.loop_1.invariant s →
                JS.Shallow.SM.LoopStep merge.loop_1.cond merge.loop_1.body merge.loop_1.measure
                  (fun s => merge.loop_1.frame left right s₀ s ∧ merge.loop_1.invariant s) s
```

[`Sorting/Merge.lean`](Sorting/Merge.lean) proves it as `theorem merge.loop_1.preserved := by …`: `ts_exec` runs the body in each branch of the comparison, leaving the frame, the permutation and the sortedness of the new state, which the library's `invariant_left` and `invariant_right` give, and the capacity of `push`, which follows from the permutation's length and `merge`'s precondition.

### Coverage on the examples

The before/after benchmark covers the original 68 obligations, with `insert` and `sort` in one TypeScript module, measured at automation commit `a85e03b`. The imported insertion-sort modules have the same seven obligations; the es-toolkit examples are additional cases.

| Lean module | obligations | automatic, before → after | hand proofs, before → after | wall seconds, before → after | CPU seconds, after |
| --- | ---: | ---: | ---: | ---: | ---: |
| `Generated` | 21 | 20 → 20 | 1 → 1 | 498.4 → 172.8 | 240.0 |
| `Sorting/Insertion` | 7 | 1 → 4 | 6 → 3 | 137.3 → 57.3 | 60.2 |
| `Sorting/Merge` | 9 | 3 → 6 | 6 → 3 | 268.1 → 154.8 | 155.0 |
| `TheAlgorithms/LinearSearch` | 4 | 2 → 3 | 2 → 1 | 70.2 → 46.2 | 48.6 |
| `TheAlgorithms/MergeSort` | 9 | 4 → 5 | 5 → 4 | 330.9 → 169.4 | 172.4 |
| `TheAlgorithmsShallow/BinarySearch` | 6 | 0 → 0 | 6 → 6 | 641.8 → 46.1 | 49.9 |
| `TheAlgorithmsShallow/BubbleSort` | 4 | 0 → 0 | 4 → 4 | 92.1 → 11.7 | 15.1 |
| `TheAlgorithmsShallow/InsertionSort` | 4 | 0 → 0 | 4 → 4 | 60.9 → 12.0 | 15.3 |
| `TheAlgorithmsShallow/SelectionSort` | 4 | 0 → 0 | 4 → 4 | 60.5 → 12.2 | 15.5 |
| total | 68 | 30 (44.1%) → 38 (55.9%) | 38 → 30 | 2160.1 → 682.5 | 772.0 |

The integrated examples include the split insertion-sort modules and six additional es-toolkit obligations:

| cohort or module | obligations | automatic | hand proofs |
| --- | ---: | ---: | ---: |
| Original benchmark | 68 | 38 | 30 |
| `EsToolkit/Sum` | 4 | 4 | 0 |
| `EsToolkit/Mean` | 2 | 1 | 1 |
| total | 74 | 43 (58.1%) | 31 |

`sum`'s empty-array invariant uses the library's common positive-zero normal form for natural and integer literals. `mean`'s postcondition uses a hand proof connecting the imported sum contract to the NaN result of zero division.

Measurements use Lean 4.35.0 and `lake env lean -M15000 -j1 -Dts.traceObligations=true MODULE.lean`, with compiled dependencies. Each row includes TypeScript generation, link checking, automatic attempts and hand proofs. Tracing is enabled for the after samples; the baseline module samples use the original automation without tracing. These are single wall-time samples on a shared host with varying load; baseline CPU times were not recorded.

Binary-search automatic proof-stage times in milliseconds (`—` means the stage was not reached). The baseline stages are instrumented separately from the whole-module samples; loop handling is negligible:

| obligation | model, before → after | execution, before → after | closing, before → after |
| --- | ---: | ---: | ---: |
| `binarySearchIterative.returns` | 202 → 208 | 10139 → 1 | 2781 → — |
| `binarySearchIterative.ensures_1` | 122 → 169 | 19260 → 2 | — → — |
| `binarySearchIterative.ensures_2` | 122 → 153 | 18145 → 2 | — → — |
| `binarySearchRecursive.returns` | 154 → 228 | 14329 → 8161 | — → — |
| `binarySearchRecursive.ensures_1` | 165 → 210 | 19026 → 10305 | — → — |
| `binarySearchRecursive.ensures_2` | 163 → 227 | 18337 → 10062 | — → — |

Unannotated loops stop before symbolic execution explores their branches. Recursive binary search reaches the fixed execution budget: its induction hypothesis only covers the initial window, so the hand proof strengthens the statement to arbitrary windows.

The original 38 residual obligations fall into the following groups. Names are relative to the namespace of the module; each row lists every obligation in its group.

| module | obligations | cause |
| --- | --- | --- |
| `generated/mutual.ts` | `evenLength.ensures_1` | Mutual induction on the array length; saturation does not invent the parity invariant. |
| `sorting/sort.ts` | `insert.returns` | The recursive result's capacity requires the length of its permutation. |
| `sorting/sort.ts` | `insert.ensures_1`, `sort.ensures_1` | Permutation composition across a head/tail decomposition and an insertion, with the cast of the array length transferred to a natural-number nonemptiness fact. |
| `sorting/sort.ts` | `insert.ensures_2` | Relate the recursive `@spec` predicate to sortedness, then propagate comparisons and no-NaN through insertion. |
| `sorting/sort.ts` | `sort.insert_1.requires` | Rewrite the dependent computed-state equation before applying the recursive contract, then use its permutation length for capacity. |
| `sorting/sort.ts` | `sort.ensures_2` | Propagate no-NaN through the recursive permutation and apply the callee's conditional sortedness contract. |
| `sorting/mergeSort.ts` | `merge.loop_1.init` | Evaluate the `@spec` model on the empty accumulator. |
| `sorting/mergeSort.ts` | `merge.loop_1.preserved` | Maintain suffix bounds, sortedness and the accumulator permutation in both comparison branches. |
| `sorting/mergeSort.ts` | `merge.ensures_2` | Connect the `@spec` predicate and quantified suffix bounds to the merge invariant's finishing lemma. |
| `sorting/mergeSort.ts` | `mergeSort.merge_1.requires` | Introduce computed-argument binders, then combine permutation lengths of the two recursive results with slice arithmetic. |
| `sorting/mergeSort.ts` | `mergeSort.ensures_1` | Compose permutations of complementary slices. |
| `sorting/mergeSort.ts` | `mergeSort.ensures_2` | Propagate no-NaN through slices and recursive permutations, including the small-array case. |
| `thealgorithms/linear_search.ts` | `linearSearch.loop_1.preserved` | Split a quantified prefix index into an earlier index or the current cursor, and bridge checked and in-bounds reads. |
| `thealgorithms/linear_search.ts` | `linearSearch.ensures_1` | Distinguish normal loop exit from a matching `break`, preserving the first-match property. |
| `thealgorithms/merge_sort.ts` | `merge.loop_1.preserved`, `merge.ensures_2` | Maintain and finish the merge invariant with the strict comparison, including no-NaN order reasoning. |
| `thealgorithms/merge_sort.ts` | `mergeSort.merge_1.requires`, `mergeSort.ensures_1`, `mergeSort.ensures_2` | Permutation lengths, composition of complementary slices, and no-NaN propagation, respectively. |
| `thealgorithms/shallow/bubble_sort.ts` | `bubbleSort.returns`, `bubbleSort.ensures_1`, `bubbleSort.ensures_2`, `bubbleSort.ensures_3` | The unannotated loop needs the settled-suffix and running-maximum invariants; termination uses the inversion count. |
| `thealgorithms/shallow/insertion_sort.ts` | `insertionSort.returns`, `insertionSort.ensures_1`, `insertionSort.ensures_2`, `insertionSort.ensures_3` | The unannotated nested loops need the held-value hole and sorted-prefix invariants. |
| `thealgorithms/shallow/selection_sort.ts` | `selectionSort.returns`, `selectionSort.ensures_1`, `selectionSort.ensures_2`, `selectionSort.ensures_3` | The unannotated nested loops need the settled-prefix and remaining-minimum invariants. |
| `thealgorithms/shallow/binary_search.ts` | `binarySearchIterative.returns`, `binarySearchIterative.ensures_1`, `binarySearchIterative.ensures_2` | The unannotated loop needs a search-window invariant, with bounds for checked midpoint arithmetic and order reasoning for the excluded regions. |
| `thealgorithms/shallow/binary_search.ts` | `binarySearchRecursive.returns`, `binarySearchRecursive.ensures_1`, `binarySearchRecursive.ensures_2` | The contract fixes the initial window; its induction hypothesis therefore does not apply to recursive subwindows. The proof strengthens the contract to arbitrary windows. |

The remaining hand proofs supply invariants or strengthened induction hypotheses, connect recursive specification models to the library's order predicates, and prove the merge invariant's order properties. They use the same execution tactics and `JS.Verify.Lib` lemmas as the automatic stages.

The tags have these limits: a loop with `@invariant` is a `while` or `for` loop at the top level of its function, and a nested loop takes no tags; `for-of` loops take no tags; a call that obliges its caller is at the top level of the caller and outside its loops.
