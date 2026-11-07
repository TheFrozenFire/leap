# TypeScript examples

This Lean 4.35.0 Lake package contains TypeScript programs and correctness proofs for shallow models over the reference semantics' binary64 `JS.Number`. It requires [`../semantics`](../semantics) by path and uses Lean's standard library without Mathlib.

Run `lake build` in this directory to check all definitions and proofs.

The [`sorting/`](sorting) sources contain insertion sort and merge sort, with their correctness stated as [contracts](#contracts) in JSDoc tags. [`Sorting/Insertion.lean`](Sorting/Insertion.lean) and [`Sorting/Merge.lean`](Sorting/Merge.lean) invoke `verify_ts` for them, in the namespaces `Sorting.Insertion` and `Sorting.Merge`, and prove the obligations the automation leaves open. The generated models mirror the statements with immutable Lean arrays: array lengths and counters are `Nat`, `Math.floor(xs.length / 2)` is `xs.size / 2`, and JavaScript's `a <= b` tests `JS.Number.lessThan b a = some false`. The recursive `mergeLoop left right result i j` models the `while` loop and returns its final `(result, i, j)`. For arrays of length at most one, `mergeSort` returns its input value; JavaScript returns the input array object.

[`Sorting/Order.lean`](Sorting/Order.lean) defines `le`, `Sorted` (all earlier elements compare `<=` all later elements), and `NoNaN` (every element's `isNaN` is false). It establishes reflexivity, transitivity, and totality through the Number library's [`order lemmas`](../semantics/JS/Number/Order.lean), including infinities and signed zeros. It also relates them to how the contracts state them: `noNaN_iff` for `forall(i, i < xs.length, !Number.isNaN(xs[i]))`, and `isSorted_iff` for the `@spec` helpers `isSorted` and `isSortedFrom`, which compare adjacent elements. [`Sorting/Proofs.lean`](Sorting/Proofs.lean) holds the merge loop's invariant in membership form and the list lemmas that `Sorting/Merge.lean` and `Lib/Merge.lean` share.

The contracts of `insert`, `sort`, `merge` and `mergeSort` state that each returns a permutation of its input, for every input including NaN, and a sorted array when no element is NaN (and, for `insert` and `merge`, when the inputs are sorted). The loop of `merge` has an invariant: what is in `result` and what remains of the inputs is a permutation of the inputs, and, under the same condition, `result` is sorted and no greater than anything that remains. `sort_spec`, `mergeSort_spec` and the other `_spec` theorems are generated from these contracts once their obligations are proved. For both sorts, the counterexample theorems prove that `[1, NaN, 0]` produces `[0, NaN, 1]` and that this output is not sorted. The counterexamples use kernel-checked reduction.

[`Sorting/LinkSort.lean`](Sorting/LinkSort.lean) and [`Sorting/LinkMergeSort.lean`](Sorting/LinkMergeSort.lean) link the programs, as the [reference semantics](../semantics) evaluates them, to the shallow models. Module evaluation in a world (a well-formed state whose realm has the built-ins the programs use; `world_initialState` proves the initial realm is one) binds the functions to closures of their declarations (`sort_module`, `mergeSort_module`, `sort_initial`, `mergeSort_initial`). In every world where they are so bound, a call on a dense array of Numbers returns, for all fuel above some bound, an array holding the shallow model's result, in a world that keeps every object and environment record of the caller's state; it neither throws, runs out of fuel nor reaches unsupported behavior (`sort_call`, `mergeSort_call`). `sort` returns a new array; `mergeSort` returns its input itself exactly when it has at most one element. `sort_sorts` and `mergeSort_sorts` combine this with the `_spec` theorems: the result is a sorted permutation of the input when no element is NaN.

A link proof is what the frontend generates for a program. Per program it consists of:

- the declarations and bodies of the module (`insertFn`, `insertBody`, …) with their equations by `rfl`, the lexical declarations of each body (`lexicalNames … = …` by `rfl`), and a `SimpleFunction` instance per function (identifier parameters, no `var` or function declarations, no name `arguments`), whose fields are `rfl` or `decide`;
- the module environment predicate (`SortEnv`, `MergeSortEnv`): the binding and the `ClosureAt` fact of each declared function and the realm values the bodies read (`Math.floor`), preserved by `Extends`, and the module theorem from `evalModule_functions`;
- per function a link theorem stating `Total (callFunction · f .undefined args) (ReturnsNumbers s (model …) fresh) s` with the program's alias contract as `fresh`, proved by strong induction on the shallow model's measure: `callFunction_frame` enters the body, after which there is one rule per statement or expression (`evalLabeled_if` and `evalLabeled_return` with `Total.evalPure`, `Frame.declIdent`, `Frame.declHeadRest`, `Frame.array` with `evalElems_expr` and `Frame.spread`, `evalExpr_call_ident` with the callee's link theorem through `Total.returnsNumbers_frame`, `Frame.push`, `Frame.slice`, `evalExpr_call_floor`, `Frame.blockStmt`, `Frame.update`, `Frame.returnsNumbers`);
- per loop the simulation invariant for `evalWhile_rule`: the bindings of the function environment record as a function of the arguments of the shallow loop, the contents of the arrays the loop writes, the equation between the shallow loop from this point and from its start, and the measure;
- the side conditions: name lookups (`Frame.var rfl`, `Frame.lookupVar_outer rfl`), `evalPure` computations by `simp` with the lookups, `getMemberP_length`, `getMemberP_index` and the Number lemmas for the program's literals and operators (`number_zero`, `lessThan_ofNat`, `add_ofNat`, `floor_div_ofNat_two`, …), the shallow model's unfolding equation in each branch, and the array size bounds by `omega`.

`verify_ts` generates the shallow models and the entire link layer described above; `Sorting/LinkSort.lean` and `Sorting/LinkMergeSort.lean` combine the generated call corollaries with the `_spec` theorems. The loop simulation invariant, its decreasing measure, array-size conservation and recursive size equations are generated and checked without per-program proof input.

[`Sorting/Safety.lean`](Sorting/Safety.lean) applies the [type system](../semantics/JS/Types)'s safety theorem to both sorting modules. The type checker, evaluated in the kernel, accepts them (`sort_hasModule`, `mergeSort_hasModule`). So evaluating either module from the initial realm, for any fuel, never reaches unsupported behavior, and when it completes it binds the exports to functions of their declared types (`sort_moduleSafety`, `mergeSort_moduleSafety`). Calling `sort` or `mergeSort` in the state the module leaves, on a number array, returns a number array, throws, or runs out of fuel or a resource limit, and never reaches unsupported behavior (`sort_callSafety`, `mergeSort_callSafety`).

[`Generated.lean`](Generated.lean) verifies the modules in [`generated/`](generated), including recursive array operations, several loop accumulators, assignment expressions, counter-loop exits, protocol-based array iteration, boolean/string arrays, UTF-16 strings and templates, flat records and record arrays, an explicit argument-array effect, and mutually recursive functions. Contracts in the sources state a functional specification for each extension: copying returns its input, reversal its reverse, concatenation the two inputs in order, the accumulator result is three times the input length (with a loop invariant), string copying preserves code units, formatted labels have the expected UTF-16 length, swapping record fields is an involution, in-place append adds the value after the old contents, and the mutually recursive length predicates are complementary. `ts_auto` proves all of them except the last, whose proof by strong induction is in `Generated.lean`. Semantic equivalence and the generated invariants are kernel checked without per-program proof input. Numeric algorithms retain binary64 arithmetic.

The record links state fresh-container or input-identity contracts and preserve caller cells. The argument-array effect instead preserves the caller state after replacing the designated array by the shallow result, retaining its original location. Its ownership hypotheses identify an earlier realm whose cells remain untouched. The generator documentation states the remaining syntax, ownership and invariant limits.

The [generator documentation](../parse/README.md#generating-verified-shallow-models) describes the accepted syntax, invariant and size analysis, source diagnostics and rejection tests. Lake tracks the TypeScript sources and generator files as dependencies, so editing a program or the translator rechecks the generated links.

The [TheAlgorithms case study](thealgorithms/README.md) pins fifteen real search/sort implementations, verifies adapted linear search and merge sort with `verify_ts`, and proves first-occurrence search and sorted-permutation correctness on their generated models. It retains thirteen blocked algorithms with reproducible diagnostics, records every source patch, and ranks proof/tool friction in [PAIN.md](thealgorithms/PAIN.md). Reusable comparison, search, and merge-invariant lemmas live in `Lib/`.

## TypeScript display and counterexamples

Import `JS.Verify` and use `set_option ts.pp true` to display the shallow model vocabulary in goals and hovers. `verify_ts` enables this option in its surrounding scope. Set `ts.pp false` to inspect the Lean representation. Proofs still use ordinary Lean syntax: the display translates comparisons to `<`, `<=`, `===` and `!==`, array sizes and extracts to `.length` and `.slice(...)`, immutable pushes to `[...xs, x]`, Number arithmetic to `+`, `-` and `*`, model applications to calls, and generated records to object literals. Number bit patterns print as round-tripping decimal literals, with `NaN`, infinities and `-0` preserved; UTF-16 strings preserve lone surrogates as `\uXXXX` escapes. Expressions outside this vocabulary retain their Lean notation.

[`Display.lean`](Display.lean) checks the presentation on the generated models and a sort-proof goal. It also demonstrates `#ts_check`:

```lean
#ts_check ∀ left right : Array JS.Number,
  Sorting.Sorted left → Sorting.Sorted right →
    Sorting.Sorted (Sorting.Merge.merge left right)
```

The command evaluates executable models on 512 repeatable edge-case and pseudorandom inputs and reports the first falsifying assignment in TypeScript syntax. The merge conjecture fails because the singleton inputs can contain NaN, even though each input is sorted. `#ts_check ∀ xs : Array JS.Number, (Sorting.Merge.mergeSort xs).size = xs.size` exercises a true property and reports that no counterexample was found. This is bounded testing, not a proof; the kernel-checked correctness theorems are the sorts' `_spec` theorems.

Inputs may be `JS.Number`, `Nat`, `Int`, `Bool`, `JS.JSString`, small arrays of these, or generated records. Number cases include both zeros, NaN payloads, infinities, subnormals and safe-integer boundaries; string cases include lone and paired surrogates. State the property with leading universally quantified inputs followed by decidable preconditions and a decidable conclusion. An executable `Decidable` instance is required; unsupported input types and non-executable propositions produce an error. Inside a proof, `ts_counterexample` tests the current goal with local hypotheses as preconditions, reports the same diagnostic, and leaves the proof goal untouched.

## Contracts

A function's contract is a set of JSDoc tags on its declaration, and a loop's invariant a JSDoc comment on the loop. Their expressions are TypeScript, which the frontend parses with the TypeScript parser at their position in the module and type-checks with `tsc` against [`spec.d.ts`](../parse/spec.d.ts), the ambient declaration of the contract vocabulary; the checker binds `result` to the function's return type and each quantified variable to `number`. `node ../parse/contracts.ts FILE.ts` prints the module's JSON with its contracts next to it, each with its kind, position, text and the expression in the module's syntax.

| tag | on | Lean |
| --- | --- | --- |
| `@requires e` | function | the hypothesis `requires_L : ⟦e⟧` of each of the function's obligations and of its `_spec` theorem, where `L` is the tag's line |
| `@ensures e` | function | the obligation `f.ensures_L : ∀ params, requires → ⟦e⟧`, with `result` the model applied to the parameters; `f_spec` is the conjunction of the function's postconditions under its preconditions |
| `@invariant e` | `while` or `for` loop | the definition `fLoop.invariant`, the conjunction of the loop's invariant tags over the loop's variables; the obligations `fLoop.invariant_init_L` (it holds when the loop starts, after the declarations before it) and `fLoop.invariant_preserved_L` (an iteration that passes the test keeps it), where `L` is the loop's line; and the generated theorems `fLoop_invariant` (the loop's result satisfies it, and fails the test unless the body breaks) and `fLoop_entry` (the same at the function's call of the loop) |
| `@decreases e` | recursive function or loop | the measure in the model's `termination_by` and in the link proof's induction, replacing the sum of the array arguments' sizes or the counters' distances to their bounds |
| `@spec` | function | the model stays reducible, and the automation unfolds it in callers' contracts: a non-recursive model with `simp`, a recursive one through its equation in `grind` |

The meaning of a contract expression is its shallow translation, the one the generator gives the code, so a contract means what the code means: comparisons and arithmetic on numbers are binary64. Lengths, nonnegative integer literals, counters and quantified variables are naturals, as in the models; a comparison between a natural and a number converts the natural with `JS.Number.ofNat`, which is exact below `2^53`.

| TypeScript | Lean |
| --- | --- |
| `xs.length`, `s.length` | `xs.size`, `s.length` (a natural) |
| `a + b`, `a * b` on naturals | `a + b`, `a * b` on `Nat` |
| `a - b` on naturals | `a - b` on `Nat`, in `@decreases` only; elsewhere write the sum on the other side |
| `a + b`, `a - b` on numbers | `JS.Number.add a b`, `JS.Number.sub a b` |
| `a < b`, `a <= b`, `a > b`, `a >= b` on numbers | `lessThan a b = some true`, `lessThan b a = some false`, `lessThan b a = some true`, `lessThan a b = some false` |
| `a === b`, `a !== b` on numbers | `JS.Number.equal a b = true`, `= false` |
| `===`, `!==`, `<`, `<=` on naturals, `===` on strings and booleans | `=`, `≠`, `<`, `≤` |
| `!e`, `a && b`, `a \|\| b` | `¬⟦e⟧`, `⟦a⟧ ∧ ⟦b⟧`, `⟦a⟧ ∨ ⟦b⟧` |
| `!a \|\| b` | `⟦a⟧ → ⟦b⟧` |
| `xs[i]` | `xs[i]'(by ts_omega …)`, in bounds by the quantifier's range or the preconditions |
| `xs.slice(i, j)`, `[...a, x]`, `c ? a : b`, `p.x`, `f(x)`, templates, string methods | as in code |
| `result` | `f x₁ … xₙ` |
| `forall(i, range, body)` | `∀ i : Nat, ∀ h_i : ⟦range⟧, ⟦body⟧` |
| `exists(i, range, body)` | `∃ i : Nat, ∃ h_i : ⟦range⟧, ⟦body⟧` |
| `same(a, b)` | `⟦a⟧ = ⟦b⟧`: the same numbers bit for bit, arrays element by element, records field by field |
| `permutation(a, b)` | `⟦a⟧.toList.Perm ⟦b⟧.toList` |
| `old(e)` | `⟦e⟧` over the arguments as passed; in `@ensures`, a parameter the function writes (an argument-array effect) denotes its final contents, the model's result |
| `Number.isNaN(x)` | `x.isNaN` |
| `String(n)` | `n.toJSString` |
| `xs.toReversed()` | `xs.reverse` |

### Obligations and their proofs

`verify_ts` elaborates each obligation's statement and tries its generated proof. An obligation it proves becomes a theorem by its name; one it does not is a residual obligation. A residual obligation is proved in the Lean file of the `verify_ts` command, after it, by its name alone: `theorem merge.ensures_30 := by …`, whose statement is the generated one with its binders introduced under their TypeScript names. An obligation whose proof uses another function's `_spec` theorem waits until that theorem exists, and its generated proof is tried again then, so a callee's residual proof also closes its callers' obligations where the automation can. At the end of the file each obligation still open is an error at the `verify_ts` command, beginning with the TypeScript position of its contract and showing its statement; `#ts_obligations "file.ts"` lists the open ones with their statements. An obligation's name is its function or loop, its kind and the line of its tag or loop, so it changes when that line moves.

After the link layer the models are `@[irreducible]`, except those of `@spec` functions: an obligation unfolds its own function's model, and sees its callees only through their `_spec` theorems and the generated size theorems.

### `ts_auto`

The generated proof of a postcondition introduces the facts of the function's loop invariant (`fLoop_entry`), unfolds the model (by functional induction when it is recursive) and replaces the loop's call by its final variables (`ts_loop_result`); an invariant obligation splits on the loop's branches. Each ends with `ts_auto [facts] [eqs]`: `simp_all` with the simp set `ts_simp` and the facts, then `omega` or `grind` with the facts and the equations, and otherwise `grind` alone. The facts are the callees' `_spec` theorems, the non-recursive `@spec` models and the loop invariant; the equations are those of the recursive `@spec` models. `ts_simp` holds the curated lemmas over the models' vocabulary in [`JS.Verify`](../semantics/JS/Verify.lean) (string literal lengths, `[head, ...tail]` reassembled) and the generated size theorems, on top of the default simp set's Array, List and Number lemmas; `grind` also uses `equal_ofNat_of_eq`, which identifies equal naturals as Numbers.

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

The generator emits `accumulatorsLoop.invariant xs left right i count total`, the conjunction `i ≤ xs.size ∧ left.size = i ∧ right.size = i ∧ count = i`, and three obligations. `accumulatorsLoop.invariant_init_9` states the invariant of `#[]`, `#[]`, `0`, `0`, `0`; `accumulatorsLoop.invariant_preserved_9` states that, when `i < xs.size`, it holds of the pushed arrays and incremented counters; and `accumulators.ensures_1` states `JS.Number.equal (accumulators xs) (JS.Number.ofNat (xs.size * 3)) = true`. `ts_auto` proves all three: the first two by `simp_all`, the last from `accumulatorsLoop_entry`, the invariant and the failed test at the loop's end, by `grind` with `equal_ofNat_of_eq`. `accumulators_spec` follows.

In [`sorting/mergeSort.ts`](sorting/mergeSort.ts) the invariant of `merge`'s loop holds on entry and implies `merge`'s permutation postcondition automatically, but its preservation, `mergeLoop.invariant_preserved_40`, is residual. `#ts_obligations` shows its statement, the loop body as a proposition, in the TypeScript display of the model vocabulary:

```lean
theorem Sorting.Merge.mergeLoop.invariant_preserved_40 -- sorting/mergeSort.ts:40:3: loop invariant preservation
  ∀ (left right result : Array JS.Number) (i j : Nat),
    mergeLoop.invariant left right result i j →
      if h : i < left.length ∧ j < right.length then
        if h_1 : left[i] <= right[j] then
          let result := [...result, left[i]];
          let i := i + 1;
          mergeLoop.invariant left right result i j
        else
          let result := [...result, right[j]];
          let j := j + 1;
          mergeLoop.invariant left right result i j
      else True
```

[`Sorting/Merge.lean`](Sorting/Merge.lean) proves it as `theorem mergeLoop.invariant_preserved_40 := by …`, with `hinv` the invariant before the iteration. Once it is proved, `mergeLoop_invariant` and `mergeLoop_entry` follow, `merge.ensures_29` (the permutation) is proved automatically, and the residual `merge.ensures_30` (sortedness) uses `mergeLoop_entry` and `ts_loop_result` like the generated proofs.

### Coverage on the examples

| module | obligations | proved by `ts_auto` | residual, proved in Lean |
| --- | --- | --- | --- |
| `generated/` (nine modules) | 11 | 10: `copy`, `reverse`, `append`, `stringCopy`, `label`, `swapped`, `appendInPlace`, and `accumulators` with its invariant's two obligations | 1: `evenLength.ensures_1`, by strong induction over the mutual recursion |
| `sorting/sort.ts` | 4 | 0 | 4: permutation and sortedness of `insert` and `sort` |
| `sorting/mergeSort.ts` | 6 | 2: the loop invariant on entry, and `merge`'s permutation from it | 4: the invariant's preservation, `merge`'s sortedness, permutation and sortedness of `mergeSort` |
| total | 21 | 12 | 9 |

The residual obligations are the inductive arguments about permutations and about order under the NaN condition: they need `List.Perm` reasoning across recursive calls and the transitivity and totality of `<=` on non-NaN Numbers, which neither `simp` nor `grind` finds. Their proofs are the hand proofs of the sorts and of the length predicates, restated over the contracts' statements. The hand-written Lean is about 360 lines (`Sorting/Insertion.lean`, `Sorting/Merge.lean` with the two list lemmas it uses from `Sorting/Proofs.lean`, the residual in `Generated.lean`, and the 71 lines of `Sorting/Order.lean` relating the contracts' index quantifiers and `isSorted` to `NoNaN` and `Sorted`), against 334 in the theorems about the models before: the generated examples' proofs other than the length predicates' are gone, and the sorts' proofs grew by that bridging. The obligations `ts_auto` closes are the array, string and record identities and the arithmetic of counters and sizes.

The tags have these limits: a loop with `@invariant` is a `while` or `for` loop at the top level of its function, after declarations and assignments only; `for-of` loops take no tags; a function's `@decreases` mentions only its array parameters, and a mutually recursive function takes none. A call does not oblige its caller to establish the callee's `@requires`: the models are total, and a caller's proof can use the callee's `_spec` theorem only where it establishes them.

[`TheAlgorithmsShallow/`](TheAlgorithmsShallow) runs [`verify_shallow`](../parse/README.md#shallow-models-over-explicit-state) on the case study's [`shallow/`](thealgorithms/shallow) sources: nine algorithms with in-place writes, swaps, nested loops and calls between helpers get models over an explicit state and link theorems. [`TheAlgorithmsShallowProofs/`](TheAlgorithmsShallowProofs) proves bubble, insertion and selection sort and both binary searches correct on their models.
