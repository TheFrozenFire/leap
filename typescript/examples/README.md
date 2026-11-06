# TypeScript examples

This Lean 4.35.0 Lake package contains TypeScript programs and correctness proofs for shallow models over the reference semantics' binary64 `JS.Number`. It requires [`../semantics`](../semantics) by path and uses Lean's standard library without Mathlib.

Run `lake build` in this directory to check all definitions and proofs.

The [`sorting/`](sorting) sources contain insertion sort and merge sort. [`Sorting/Model.lean`](Sorting/Model.lean) mirrors their statements with immutable Lean arrays: array lengths and counters are `Nat`, `Math.floor(xs.length / 2)` is `xs.size / 2`, and JavaScript's `a <= b` tests `JS.Number.lessThan b a = some false`. The recursive `mergeLoop left right result i j` models the `while` loop and returns its final `(result, i, j)`. For arrays of length at most one, `mergeSort` returns its input value; JavaScript returns the input array object.

[`Sorting/Order.lean`](Sorting/Order.lean) defines `le`, `Sorted` (all earlier elements compare `<=` all later elements), and `NoNaN` (every element's `isNaN` is false). It establishes reflexivity, transitivity, and totality through the Number library's [`order lemmas`](../semantics/JS/Number/Order.lean), including infinities and signed zeros.

[`Sorting/Proofs.lean`](Sorting/Proofs.lean) proves `sort_perm` and `mergeSort_perm` for every input, including NaN, and `sort_sorted` and `mergeSort_sorted` under `NoNaN`. Supporting theorems establish insertion and merge correctness, including permutation and sortedness invariants for the merge loop. For both sorts, the counterexample theorems prove that `[1, NaN, 0]` produces `[0, NaN, 1]` and that this output is not sorted. The counterexamples use kernel-checked reduction.

These theorems concern the shallow models. Proving that the TypeScript programs' deep semantics agrees with these models is a separate obligation in the [frontend architecture](../../ideas/typescript-frontend.md).
