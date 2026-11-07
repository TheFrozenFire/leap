# TheAlgorithms TypeScript case study

These sources come from [TheAlgorithms/TypeScript](https://github.com/TheAlgorithms/TypeScript) at commit [`19b4ced86c99815f142d4a46a028f55487b8038a`](https://github.com/TheAlgorithms/TypeScript/tree/19b4ced86c99815f142d4a46a028f55487b8038a), abbreviated **U** below. The upstream checkout is outside leap, at `/home/agent/code/thealgorithms-typescript`. [LICENSE](LICENSE) preserves its MIT notice. No upstream dependencies or tests are vendored.

The experiment keeps algorithm names, comparisons, and control structure wherever the generator permits them. It does not replace an imperative algorithm by an unrelated recursive sort to make verification easier. With `verify_ts`, two algorithms have generated, kernel-checked semantic links and full functional correctness proofs, and the other thirteen are explicit generator blockers, not verified examples. With `verify_shallow`, nine of the thirteen have generated links and five of them have correctness proofs ([Shallow models with explicit state](#shallow-models-with-explicit-state)). Their lightly adapted sources live in `blocked/` so their limitations are reproducible and do not prevent the Lean package from building.

## Patches and coverage

Every original-file link in this table pins U. “Named declaration” means replacing an arrow bound by `const` with a same-named `function` declaration; “result annotation” adds only the explicit return type required by the generator. The rejected candidates retain unsupported bodies instead of accumulating algorithmic rewrites. Formatting changes around signatures have no runtime effect.

| Algorithm and original file at U | Local source | Every source change | Reason and result |
| --- | --- | --- | --- |
| [`linearSearch`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/search/linear_search.ts) | [linear_search.ts](linear_search.ts) | Named declaration; specialize `any[]` and `any` to `number[]` and `number`; move `let i = 0` immediately before the `for`; introduce `const absent: number = 0` and `let result = absent - 1`; replace `return i` by `result = i; break`; return `result` after the loop. | First-order typed declarations and an enclosing counter are required. Negative literals and function returns from loop bodies lack generated rules. The typed zero/subtraction preserves the -1 sentinel without changing the generator. **Verified and proved**, including the first-occurrence promise. |
| [`binarySearchIterative`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/search/binary_search.ts) | [blocked/binary_search.ts](blocked/binary_search.ts) | Named declaration; remove the default initializers for `start` and `end`, leaving explicit numeric parameters. | Default parameters are outside the frontend subset; callers of this candidate must supply the interval. **Blocked** by `number \| null`, Number-valued indices, `>>`, and a shrinking interval rather than increasing length-bounded counters. |
| [`binarySearchRecursive`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/search/binary_search.ts) | [blocked/binary_search.ts](blocked/binary_search.ts) | Named declaration; remove defaults and explicitly annotate `start` and `end` as `number`. | **Blocked** by the same union/index/shift syntax, and recursive calls keep the array length unchanged. The recursive implementation is also tested independently, so the iterative declaration's earlier error cannot hide it. |
| [`jumpSearch`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/search/jump_search.ts) | [blocked/jump_search.ts](blocked/jump_search.ts) | Named declaration; introduce `const absent: number = 0` and express both -1 returns as `absent - 1`. | **Blocked** by `Math.floor(Math.sqrt(...))`: only division by two has a certified floor rule. Also multiple declarations in one statement, two loops, `==`, and a jump bound not derived from `i < array.length`. |
| [`interpolationSearch`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/search/interpolation_search.ts) | [blocked/interpolation_search.ts](blocked/interpolation_search.ts) | Named declaration. | **Blocked** first by Number-valued array indices; also `Math.round`, multiplication/division, signed interval updates, and interval termination. No numerical-exactness claim is made: safe integral inputs alone do not guarantee an exact interpolation product or quotient. |
| [`bubbleSort`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/sorts/bubble_sort.ts) | [blocked/bubble_sort.ts](blocked/bubble_sort.ts) | Named declaration; hoist the outer `let i = 0` before its `for`. | **Blocked** by `arr[j] = arr[j + 1]`: assignment requires a local identifier. Nested-loop invariants and argument-array effects are also unavailable. |
| [`insertionSort`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/sorts/insertion_sort.ts) | [blocked/insertion_sort.ts](blocked/insertion_sort.ts) | Named declaration; hoist the outer `let i = 1` before its `for`. | **Blocked** first by `arr[j + 1] = arr[j]`: assignment requires a local identifier. Also nested loops and a signed/decreasing inner counter. |
| [`selectionSort`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/sorts/selection_sort.ts) | [blocked/selection_sort.ts](blocked/selection_sort.ts) | Named declaration and `number[]` result annotation; hoist the outer `let i = 0` before its `for`. | **Blocked** first by the update of block-local `min`: the loop scan cannot track that mutable binding. Also nested loops, array-destructuring swaps, argument-array effects, and a minimum-index invariant. |
| [`gnomeSort`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/sorts/gnome_sort.ts) | [blocked/gnome_sort.ts](blocked/gnome_sort.ts) | Named declaration; remove the `number` annotation on `i` so the generator infers a natural counter. | **Blocked** first by the destructuring swap: assignment requires a local identifier. Also argument writes, `Math.max`, and backwards steps requiring an inversion-based measure. |
| [`cycleSort`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/sorts/cycle_sort.ts) | [blocked/cycle_sort.ts](blocked/cycle_sort.ts) | Named declaration and `number[]` result annotation on `cycleSort`; helper names and signatures retained. | **Blocked** first by the `void` helper result; also composed argument-array effects, loop headers, `==`, Number-valued indices, and cyclic permutation/duplicate-skipping invariants. |
| [`shellSort`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/sorts/shell_sort.ts) | [blocked/shell_sort.ts](blocked/shell_sort.ts) | Specialize `<T>(arr: T[]): T[]` to `(arr: number[]): number[]`; hoist the outer `let gap = arr.length >> 1` before its `for`. | Primitive types are required. **Blocked** first by `>>`; also nested loops, shift assignment, backwards gap steps, and argument-array writes. |
| [`countingSort`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/sorts/counting_sort.ts) | [blocked/counting_sort.ts](blocked/counting_sort.ts) | Named declaration and `number[]` result annotation. | **Blocked** first by `new Array(...).fill(0)`; also histogram writes, several loops, data-dependent indices, and initially sparse output. Correctness would require integral range/capacity and safe-arithmetic preconditions as well as richer invariants. |
| [`QuickSort`, `partition`, `choosePivot`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/sorts/quick_sort.ts) | [blocked/quick_sort.ts](blocked/quick_sort.ts) | Named declarations for all three functions; `number` result on `partition`, `number[]` on `QuickSort`; remove `left`/`right` defaults and their default-value documentation. | **Blocked** first by Number-valued pivot indexing; also `Math.random`, multiplication/general floor, destructuring swaps, effectful index updates, nested loops, argument effects, and recursion on intervals of the same array. No deterministic pivot is substituted. |
| [`HeapSort`, `buildMaxHeap`, `heapify`, `swap`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/sorts/heap_sort.ts) | [blocked/heap_sort.ts](blocked/heap_sort.ts) | Named declaration for `HeapSort`; helpers unchanged. | **Blocked** first by `void` results; also composed argument-array effects, heap-index arithmetic, descending loops, and recursive heapification whose array-size measure does not decrease. |
| [`mergeSort`, `merge`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/sorts/merge_sort.ts) | [merge_sort.ts](merge_sort.ts) | Use `array.slice(0)` in the base case and `array.slice(midIndex)` for the right half; replace `Array<number>(left.length + right.length)` with `const result: number[] = []`; remove `curIndex`; replace both indexed writes/postincrements by `push` followed by increment of the input index; replace the two tail-copy loops and `return result` by `return [...result, ...left.slice(leftIndex), ...right.slice(rightIndex)]`. | Empty-argument slice and preallocated indexed writes lack generated rules; the explicit full-length end argument triggers a generated proof bug; one loop per function is supported. Names, recursive subdivision, strict `<` comparison, and right-on-tie behavior are preserved. Both versions return a fresh array, including the base case. **Verified and proved**; allocation strategy changes, sequence semantics do not. |

The `blocked/` files are diagnostic fixtures, not alternative public APIs. Retaining an unsupported construct records a blocker rather than asserting that changing syntax alone would suffice. The generator is unchanged by this case study.

## Checked models and theorems

[`TheAlgorithms/Models.lean`](../TheAlgorithms/Models.lean) invokes `verify_ts` on the two accepted modules. The command generates the shallow functions, their termination/size facts, module initialization facts, loop simulation invariants, and semantic call theorems. No hand-written model replaces the generated definitions. Its `linearSearch_call`, `merge_call`, and `mergeSort_call` establish termination and semantic equivalence on dense numeric arrays in the required realm; array capacity hypotheses are explicit. Returned sort arrays are fresh and caller cells are preserved. The original upstream source is not itself the subject of a semantic link theorem; equivalence of the small patches is additionally checked by differential execution.

| Theorem | Specification and preconditions |
| --- | --- |
| `linearSearchLoop_spec` | An arbitrary in-bounds starting counter reaches the first JavaScript-equal index in its suffix, or reaches the end with its initial result. |
| `linearSearch_correct` | For every array and target, the result encodes its first JavaScript-equal element, or is exactly -1 and no element matches. |
| `linearSearch_notFound_iff` | On arrays of size at most `2^32 - 1`, the result is -1 iff no index matches. |
| `linearSearch_index_iff` | On arrays of size at most `2^32 - 1`, for every in-bounds `i`, the result equals `JS.Number.ofNat i` iff `i` is the first match. This excludes all other indices even with duplicates. |
| `mergeLoop_perm`, `merge_perm`, `mergeSort_perm` | Preserve all input Number encodings and multiplicities, without a no-NaN precondition. The loop theorem also accounts for unconsumed input suffixes. |
| `mergeLoop_invariant`, `merge_sorted` | Merge sorted inputs without NaN into a sorted result; each accumulated element is below all remaining elements. |
| `mergeSort_sorted`, `mergeSort_correct` | For every array without NaN, return a sorted permutation. Infinities and both signed zeros are allowed. |

Search matches use `JS.Number.equal`, the semantics of numeric `===`, not equality of Number bit patterns: `+0` matches `-0`; NaN never matches, including a NaN target. Linear search needs no sortedness or no-NaN precondition. The public iff theorems' size bound ensures that the returned index has an exact, injective binary64 encoding; the semantic array model already enforces the JavaScript capacity bound. Sort permutation uses bit equality, so it preserves signed zeros and even NaN payloads exactly. Sortedness uses JavaScript `<=` for every earlier/later pair, with the necessary no-NaN hypothesis.

Reusable Number, array, sortedness, permutation and loop-invariant facts live in the semantics package's [`JS.Verify.Lib`](../../semantics/JS/Verify/Lib/README.md), imported by both verification commands. The examples use its single `Sorted` definition. [`Lib/Search.lean`](../Lib/Search.lean) contains the algorithm-specific first-occurrence search predicates and uniqueness theorem. Proof/tool friction is catalogued in [PAIN.md](PAIN.md).

## Reproducing the checks

Use Node 26 and the repository's Lean toolchain. Install the parser dependency with `npm ci` in `typescript/parse`. Clone the upstream repository outside leap and check out U:

```sh
git clone https://github.com/TheAlgorithms/TypeScript.git /home/agent/code/thealgorithms-typescript
git -C /home/agent/code/thealgorithms-typescript checkout 19b4ced86c99815f142d4a46a028f55487b8038a
```

Build each package with warnings treated as failures. On the shared server, cap resident memory with a cgroup for the build or Lean's `-M15000` option for a single elaboration, and use one Lean worker. The cgroup below limits all processes of each build to 15 GiB.

```sh
cd typescript/semantics
systemd-run --user --scope -p MemoryMax=15G env LEAN_NUM_THREADS=1 lake --wfail build
LEAN_NUM_THREADS=1 lake env lean -M15000 -j1 test/verify/Lib.lean
cd ../examples
systemd-run --user --scope -p MemoryMax=15G env LEAN_NUM_THREADS=1 lake --wfail build
systemd-run --user --scope -p MemoryMax=15G env LEAN_NUM_THREADS=1 lake --wfail build TheAlgorithmsShallowProofs
node thealgorithms/check.mjs /home/agent/code/thealgorithms-typescript
```

The check script reruns both accepted `verify_ts` commands and imports the checked functional theorems. It invokes `verify_ts` separately on every blocked module, asserts its specific diagnostic, and checks recursive binary search independently. A rejected module is an expected failure, not a success counted as verification. Temporary source files are removed even if a check fails.

The script also compares both adapted algorithms against source read by `git show U:path` from the pinned external checkout. It enumerates every array of length zero through four over `[-Infinity, -1, -0, +0, 1, Infinity, NaN]`: 2,801 arrays, 19,607 search calls, and 2,801 sort calls. Comparisons use `Object.is` elementwise, so signed-zero order and NaN placement are checked. It also checks fresh output and preservation of the input for merge sort. These execution checks support patch fidelity; they do not replace the universally quantified Lean proofs.

Recorded single-worker checks on the shared host: generated model/link elaboration 23.90 s with 1,755,980 KiB peak RSS; `LinearSearch.lean` 8.80 s with 1,642,652 KiB peak RSS; `MergeSort.lean` 4.10 s with 1,646,796 KiB peak RSS. Both packages pass `lake --wfail build`. An axiom audit of the three public search theorems, `mergeSort_correct`, and both generated entry-point link theorems reports only Lean's standard `propext`, `Classical.choice`, and `Quot.sound`. The proofs use neither `sorry` nor `native_decide`.

The complete check script, including fresh link elaboration, thirteen expected `verify_ts` rejections, and differential execution, took 120.90 s with 1,765,020 KiB peak RSS in the recorded run.

## Shallow models with explicit state

[`shallow/`](shallow) holds the algorithms for [`verify_shallow`](../../parse/README.md#shallow-models-over-explicit-state), whose models are Lean functions over an explicit state with the TS variable names and whose link proofs apply one simulation lemma per construct. The sources keep in-place writes, swaps, nested loops, early returns and calls between helpers. Every source change, relative to U: arrow functions bound by `const` become same-named `function` declarations; `shellSort<T>(arr: T[]): T[]` is specialized to `number[]`; the default initializers of the binary searches' `start` and `end` are removed; `@decreases` JSDoc tags give the measures of `heapify` (`size - index`), `binarySearchRecursive` (`end - start + 1`) and jump search's first loop (`array.length - nextIdx`). [`TheAlgorithmsShallow/`](../TheAlgorithmsShallow) generates and checks the models and link theorems.

| Algorithm | Model and link | Hand proof on the model |
| --- | --- | --- |
| `bubbleSort` | checked | `bubbleSort_correct` |
| `insertionSort` | checked | `insertionSort_correct` |
| `selectionSort` | checked | `selectionSort_correct` |
| `gnomeSort` | checked; the derived measure `arr.length - i` does not decrease when the loop steps back, so the model is stuck on every input that needs a swap | none |
| `shellSort` | checked | none |
| `interpolationSearch` | checked | none |
| `HeapSort`, `buildMaxHeap`, `heapify`, `swap` | checked: four functions with `void` helpers, argument-array effects composed through calls, and recursion | none |
| `binarySearchIterative`, `binarySearchRecursive` | checked | `binarySearchIterative_correct`, `binarySearchRecursive_correct` |
| `jumpSearch` | checked | none |
| `QuickSort`, `partition`, `choosePivot` | not generated: `while (array[++i] < pivot);` updates the counter inside the loop condition, `array[--j]` reads key -1 when the pivot is the subarray's minimum, and `choosePivot` calls `Math.random` | none |
| `cycleSort` | not generated: the cycle-rotation loop `while (nextChangeIndex != startIndex)` has no measure over the program's variables | none |
| `countingSort` | not generated: it allocates arrays (`[]`, `new Array(n).fill(0)`), writes beyond the end of an array and iterates with `for-of` | none |

The link theorem `«f_link»` of a function holds whenever its model returns `some r`; a model that is stuck on an input says nothing about that input. The hand proofs in [`TheAlgorithmsShallowProofs/`](../TheAlgorithmsShallowProofs) show the models return a result and that it is correct.

The sort theorems state that for an array without NaN of at most `2^32 - 1` elements, the JavaScript array capacity, the model returns a result whose returned array and final argument contents are one sorted permutation of the input. The search theorems state that for a sorted array without NaN of at most `2^30` elements and a target other than NaN, the search over `0` to `array.length - 1` returns a result; an index holds an element strictly equal to the target, and `null` means no element is. The bound `2^30` is needed: `(start + end) >> 1` is the floor of the half only while the sum is below `2^31`, and the models are stuck beyond it. Each proof splits the generated body into named pieces with an equation by `rfl`, proves each loop by induction on its measure, and uses `JS.Verify.Lib` for order, array operations and sorting invariants. The link theorems and the five correctness theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

Measured on the shared host under load, single file with `lake env lean`, including 2.5–3.3 s of imports: the body proofs are 1.1–2.1k characters per TypeScript statement, the link proof 2.3–3.3k characters per function, and a module elaborates in 6–14 s. On the three examples both generators accept, `verify_shallow` against `verify_ts`: `counterFor` 174 against 264 lines (8.4 s against 10.0 s), `isEmpty` 116 against 115 lines (7.9 s against 5.9 s), `linearSearch` 196 against 252 lines (7.7 s against 10.1 s).
