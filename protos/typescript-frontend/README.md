# TypeScript as a Lean frontend: sorting

Question: can a Lean file import ordinary TypeScript and prove theorems about it, with the TypeScript left as it is? First step of [TypeScript as a Lean frontend](../../ideas/typescript-frontend.md).

[Examples/sort.ts](Examples/sort.ts) is a recursive insertion sort in plain TypeScript, runnable with Node. [Examples/Sort.lean](Examples/Sort.lean) imports it with `import_ts "sort.ts"` and proves:

- `sort_perm`: `sort(xs)` is a rearrangement of `xs`.
- `sort_sorted`: if no element of `xs` is NaN, `sort(xs)` is sorted by JavaScript's `<=`.
- `sort_with_nan_unsorted`: without that condition the theorem is false; `sort([1, NaN, 0])` is `[0, NaN, 1]`, which Node confirms.

## How it works

- [frontend/ts2lean.ts](frontend/ts2lean.ts) type-checks the module with the TypeScript compiler (strict mode), then translates the subset into Lean definitions, or reports the first construct outside the subset at its TypeScript position. The subset: top-level functions over `number`, `boolean` and arrays; `const`, including array destructuring; `if` whose branches return; `return`; comparisons, `&&`, `||`, `!`, `?:`; array literals with spread; `.length`; indexing; calls to earlier functions and to the function itself.
- `import_ts` ([TsFrontend/Import.lean](TsFrontend/Import.lean)) runs the translator and elaborates its output in a namespace named after the file, so `sort` in `sort.ts` is `sort.sort` in Lean.
- `number` is [JSNumber](TsFrontend/JSNumber.lean): NaN, the infinities and finite values as exact rationals, with JavaScript's comparisons; a literal like `0.1` becomes the exact value of the nearest double. Arithmetic is not modelled yet.
- An `if` becomes a dependent `if h : …`, so the condition is a hypothesis in each branch, as TypeScript's narrowing is. Array accesses carry a bounds proof found from those hypotheses; `xs[0]` with no length check is rejected (TypeScript accepts it and returns `undefined` at run time). Recursive functions get the total size of their array arguments as termination measure.

## Run

Needs Node 23.6 or later (the translator is TypeScript run directly by Node) and elan.

```sh
cd frontend && npm install && cd ..
lake build
node --input-type=module -e "import {sort} from './Examples/sort.ts'; console.log(sort([1, NaN, 0]))"
```
