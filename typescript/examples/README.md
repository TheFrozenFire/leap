# TypeScript examples

This Lean 4.35.0 Lake package contains TypeScript programs and correctness proofs for shallow models over the reference semantics' binary64 `JS.Number`. It requires [`../semantics`](../semantics) by path and uses Lean's standard library without Mathlib.

Run `lake build` in this directory to check all definitions and proofs.

The [`sorting/`](sorting) sources contain insertion sort and merge sort, with their correctness stated as [contracts](#contracts) in JSDoc tags. [`Sorting/Insertion.lean`](Sorting/Insertion.lean) and [`Sorting/Merge.lean`](Sorting/Merge.lean) invoke `verify_ts` for them, in the namespaces `Sorting.Insertion` and `Sorting.Merge`, and prove the obligations the automation leaves open. The models are Lean functions over an explicit state with the programs' variable names ([the generator](../parse/README.md#generating-verified-models)): array lengths are naturals, counters are integers with checked arithmetic, and JavaScript's `a <= b` tests `JS.Number.lessThan b a = some false`. A model returns `some` of the program's result, or `none` where the program leaves the modelled fragment, for instance an allocation beyond the array capacity `2^32 - 1`.

The semantics package's [`JS.Verify.Lib`](../semantics/JS/Verify/Lib/README.md) defines `le`, `Sorted` (all earlier elements compare `<=` all later elements), and `NoNaN` (every element's `isNaN` is false), with the Number, array, sortedness, permutation and merge-invariant lemmas the hand proofs use, and bridges from the contracts' forms (`isSorted_some_iff`, `sorted_bang_iff`, `noNaN_bang_iff`, `bounds_bang_iff`).

The contracts of `insert`, `sort`, `merge` and `mergeSort` state that each returns a permutation of its input, for every input including NaN, and a sorted array when no element is NaN (and, for `insert` and `merge`, when the inputs are sorted). `insert` and `merge` require that their result fits in an array. The loop of `merge` has an invariant: what is in `result` and what remains of the inputs is a permutation of the inputs, and, under the same condition, `result` is sorted and no greater than anything that remains; its `@decreases` tag counts what remains of both inputs. `sort_spec`, `mergeSort_spec` and the other `_spec` theorems are generated from these contracts once their obligations are proved. For both sorts, the counterexample theorems prove that `[1, NaN, 0]` produces `[0, NaN, 1]` and that this output is not sorted, by kernel evaluation of the models.

[`Sorting/LinkSort.lean`](Sorting/LinkSort.lean) and [`Sorting/LinkMergeSort.lean`](Sorting/LinkMergeSort.lean) combine the generated link theorems with the `_spec` theorems: a call of the deep `sort` or `mergeSort`, from a world whose closure environment binds the module's functions, on an array of at most `2^32 - 1` elements without NaN, returns an array holding a sorted permutation of it, and keeps every other cell of the caller.

[`Sorting/Safety.lean`](Sorting/Safety.lean) applies the [type system](../semantics/JS/Types)'s safety theorem to both sorting modules. The type checker, evaluated in the kernel, accepts them (`sort_hasModule`, `mergeSort_hasModule`). So evaluating either module from the initial realm, for any fuel, never reaches unsupported behavior, and when it completes it binds the exports to functions of their declared types.

[`Generated.lean`](Generated.lean) verifies the modules in [`generated/`](generated), including recursive array operations, loop accumulators, assignment expressions, counter-loop exits, `for-of` iteration, boolean and string arrays, UTF-16 strings and templates, flat records and record arrays, an argument-array effect, and mutually recursive functions. Contracts in the sources state a functional specification for each extension: copying returns its input, reversal its reverse, concatenation the two inputs in order, the accumulator result is three times the input length (with a loop invariant), string copying preserves code units, formatted labels have the expected UTF-16 length, swapping record fields is an involution, in-place append adds the value after the old contents, and the mutually recursive length predicates are complementary. The automation proves all of them except the last, whose proof by induction on the length is in `Generated.lean`.

Lake tracks the TypeScript sources and generator files as dependencies, so editing a program or the translator rechecks the generated links.

The [TheAlgorithms case study](thealgorithms/README.md) pins fifteen real search/sort implementations. [`TheAlgorithms/`](TheAlgorithms) verifies linear search and merge sort with contracts; [`TheAlgorithmsShallow/`](TheAlgorithmsShallow) generates the models and links of nine more algorithms with in-place writes, swaps, nested loops and calls between helpers, and states the correctness of bubble, insertion and selection sort and of both binary searches as contracts whose obligations their hand proofs discharge. Its [data structures](thealgorithms/README.md#data-structures) are classes: [`TheAlgorithms/Heap.lean`](TheAlgorithms/Heap.lean) verifies the min-heap, with the heap order as its class invariant and the multiset behavior of `insert` and `extract` as contracts, after fixing the [bug](thealgorithms/HEAP_BUG.md) that a zero-valued child stops `sinkDown`; [`TheAlgorithms/Stack.lean`](TheAlgorithms/Stack.lean) verifies the stack and the array queue.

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
| `@invariant e` | `while` or `for` loop at the top level of its function | the definitions `f.loop_k.invariant`, the conjunction of the loop's invariant tags over the state, and `f.loop_k.frame`, what the loop keeps (the variables it does not write, the parameters among them equal to the arguments, the size bounds of arrays and integers and the counters' signs), where `k` is the loop's index in its function; the obligations `f.loop_k.init` (both hold of the state at the loop, `f.loop_k.entry`) and `f.loop_k.preserved` (`SM.LoopStep`: from them an iteration whose test holds is not stuck, and keeps them and decreases the measure unless it leaves the loop); and the generated `f.loop_k.exit` (`SM.LoopExit`: the loop ends at a false test or by the body's `break` or `return`) |
| `@decreases e` | recursive function or loop | the measure of the model's well-founded recursion or loop, replacing the sizes of the array parameters or the counter's distance to its bound |
| `@spec` | function | the model stays reducible and has no obligations; contracts call it as a function |
| `@invariant e` | class | the definition `C.Inv this`, the conjunction of the class's invariant tags over the instance's state `this`; the constructor's obligation `C.constructor.invariant` establishes it, every method assumes it as the hypothesis `invariant`, and a method that writes its receiver has the obligation `C.m.invariant` that preserves it; an instance passed to a function satisfies it, and a function that writes an instance parameter `x` has the obligation `f.invariant_x` |
| `@noinvariant` | private or protected method | the method neither assumes nor preserves the class invariant, for helpers that run while it is broken |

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
| `old(e)` | `⟦e⟧` over the arguments as passed; in `@ensures`, a parameter the function writes denotes its final contents; in a loop invariant, the arguments as passed |
| `this`, `this.f` | the receiver's state `this : C` of a method and its field; in `@ensures`, the final state of a receiver the method writes, and of a constructor the constructed instance |
| `x.m(...)`, `x.g` | `C.m x …`, a call of a method or getter that writes nothing, compared like `f(x)` |
| `Number.isNaN(x)` | `x.isNaN` |
| `String(n)` | `n.toJSString` |
| `xs.toReversed()` | `xs.reverse` |

### Obligations and their proofs

`verify_ts` elaborates each obligation's statement and tries its generated proof. An obligation it proves becomes a theorem by its name; one it does not is a residual obligation. A residual obligation is proved in the Lean file of the `verify_ts` command, after it, by its name alone: `theorem merge.ensures_2 := by …`, whose statement is the generated one with its binders introduced under their TypeScript names. An obligation that uses another obligation or theorem waits until it exists, and its generated proof is tried again then, so a callee's residual proof also closes its callers' obligations where the automation can. At the end of the file each obligation still open is an error at the `verify_ts` command, beginning with the TypeScript position of its contract and showing its statement; `#ts_obligations "file.ts"` lists the open ones with their statements, and `set_option ts.traceObligations true` before `verify_ts` reports why each generated proof fails. Names do not depend on line numbers: they are the function, the kind, and the tag's index in its function (`f.ensures_2`), the loop's index for loop obligations (`f.loop_1.preserved`), and the callee and the index of the call among the function's calls of it for preconditions (`f.«g_1».requires`).

A call of a function with `@requires` tags at the top level of its caller obliges the caller to establish them: `f.«g_k».requires` states the callee's preconditions, and the bounds of its array and integer arguments, for the arguments the model computes at the call, from the caller's state there (`f.at_j`, the state at the caller's top-level statement `j`). Callers see a callee only through its `_spec` theorem: after its contract the models are `@[irreducible]`, except those of `@spec` functions; recursive models are well-founded definitions, irreducible already. An obligation of a recursive function has, for every function of its component, the hypothesis `ih_g`: `g`'s contract for arguments with a smaller measure. The generated `f_spec_lt` combines them by induction on the measure.

### The automation

The generated proof of an obligation unfolds its function's model once and the model's statements with the simp set `ts_model`, runs each loop before the obligation's position from its entry state with `ts_loop`, which replaces the loop's outcome by what `f.loop_k.exit` says of it, runs the rest with `ts_exec`, and closes each remaining goal with `ts_auto`.

`ts_exec [facts]` executes a model on a symbolic state: it simplifies with `ts_model`, deciding the tests of `if`s by a hypothesis or by `omega` (with the measures of recursive models, the simp set `ts_measure`), takes hypotheses apart, substitutes equations of variables, and case-splits on a test or a value that stays open. At a call `g args` it applies a fact `∀ xs, hyps → ∃ r, g xs = some r ∧ post` (a callee's `_spec` theorem, or `ih_g`), proving the hypotheses from the context and the lengths of permuted lists, and replaces the call by its result. `ts_auto [facts] [eqs]` is `simp_all` with the simp set `ts_simp` and the facts, then `omega` or `grind` with the facts, the equations of the recursive `@spec` models and the lengths of permuted lists, or `grind` alone. The facts are the callees' `_spec` theorems and the non-recursive `@spec` models. Residual proofs use the same tactics on the same goals.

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

| module | obligations | proved automatically | residual, proved in Lean |
| --- | --- | --- | --- |
| `generated/` (nine modules) | 21 | 20: termination of every function, the postconditions of `copy`, `reverse`, `append`, `stringCopy`, `label`, `swapped`, `appendInPlace` and `accumulators`, and the invariant's two obligations | 1: `evenLength.ensures_1`, by induction over the mutual recursion |
| `sorting/sort.ts` | 7 | 1: `sort`'s termination | 6: `insert`'s termination (its capacity follows from the permutation), the permutations and sortedness of `insert` and `sort`, and `insert`'s capacity at its call in `sort` |
| `sorting/mergeSort.ts` | 9 | 3: termination of both functions, and `merge`'s permutation | 6: the invariant on entry (it needs `isSorted` of the empty array) and its preservation, `merge`'s sortedness, its capacity at its call in `mergeSort`, and `mergeSort`'s permutation and sortedness |
| `thealgorithms/linear_search.ts` | 4 | 2: termination and the invariant on entry | 2: the invariant's preservation and the postcondition |
| `thealgorithms/merge_sort.ts` | 9 | 4: termination of both functions, the invariant on entry, `merge`'s permutation | 5: as for `sorting/mergeSort.ts`, without the entry |
| `thealgorithms/shallow/` (four modules) | 18 | 0 | 18: from the hand proofs of bubble, insertion and selection sort and of both binary searches |
| `generated/bag.ts` | 14 | 14: the class invariant, the methods' postconditions and termination, the instance function's and the client's | 0 |
| `thealgorithms/data_structures/heap.ts` | 25 | 4: the constructor's two, `bubbleUp`'s termination and its invariant on entry | 21: the sift loops' invariants, `bubbleUp`'s and `sinkDown`'s postconditions and `sinkDown`'s termination, from `TheAlgorithms.HeapOrder`; `insert`'s and `extract`'s postconditions, invariant and termination, and the preconditions at their calls, from the sift postconditions |
| `thealgorithms/data_structures/stack.ts` | 8 | 6: `pop`, `top` and the constructor | 2: `push`'s termination and postcondition, which compare the length plus one with the Number limit |
| `thealgorithms/data_structures/array_queue.ts` | 6 | 6 | 0 |
| total | 121 | 60 | 61 |

Restricted to the obligations the contracts of `generated/` and `sorting/` had before termination and call-site preconditions were obligations (the postconditions and the invariant's two obligations), the automation proves 11 of 21; the invariant's entry in `merge` became residual, since its frame states the array bounds and its sortedness part needs `isSorted` of the empty array.

The residual obligations are the inductive arguments about permutations and about order under the NaN condition, and capacities that follow from permutations' lengths. The hand proofs run the same tactics and finish with `JS.Verify.Lib`'s comparison, sortedness, permutation and invariant lemmas.

[`generated/bag.ts`](generated/bag.ts) has a class with an invariant relating its two fields, a getter, a function that writes an instance parameter and a client that constructs an instance and passes it; the automation proves all of their obligations. The `@spec` methods and getters that return an expression have an equation `C.m.eq` that the automation unfolds.

An obligation that is false is refuted by a proof of its negation, `ts_refute f.ensures_1 := …` after the `verify_ts` command: the theorem `f.ensures_1.refuted` records it, and the obligations and theorems that wait for it stay unproved without errors. The [heap bug](thealgorithms/HEAP_BUG.md) is refuted this way.

The tags have these limits: a loop with `@invariant` is a `while` or `for` loop at the top level of its function, and a nested loop takes no tags; `for-of` loops take no tags; a call that obliges its caller is at the top level of the caller and outside its loops.
