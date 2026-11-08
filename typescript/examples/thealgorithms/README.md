# TheAlgorithms TypeScript case study

These sources come from [TheAlgorithms/TypeScript](https://github.com/TheAlgorithms/TypeScript) at commit [`19b4ced86c99815f142d4a46a028f55487b8038a`](https://github.com/TheAlgorithms/TypeScript/tree/19b4ced86c99815f142d4a46a028f55487b8038a), abbreviated **U** below. The upstream checkout is outside leap, at `/home/agent/code/thealgorithms-typescript`. [LICENSE](LICENSE) preserves its MIT notice. No upstream dependencies or tests are vendored.

The experiment keeps algorithm names, comparisons, and control structure wherever the generator permits them. It does not replace an imperative algorithm by an unrelated recursive sort to make verification easier. `verify_ts` generates kernel-checked models and semantic links for thirteen of the sixteen algorithms: linear search, merge sort and the mean ([Checked models and theorems](#checked-models-and-theorems)) and nine more with in-place writes, swaps, nested loops and calls between helpers ([The other algorithms](#the-other-algorithms)). Linear search, merge sort, the mean, bubble, insertion and selection sort and both binary searches have their correctness stated as contracts, with every obligation proved. The other three are explicit generator blockers; their lightly adapted sources live in `blocked/` so their limitations are reproducible and do not prevent the Lean package from building. Beyond the sixteen, the 0-1 knapsack table is verified down to optimality ([Dynamic programming](#dynamic-programming)), and Bellman-Ford is blocked like the other three.

## Patches and coverage

Every original-file link in this table pins U. “Named declaration” means replacing an arrow bound by `const` with a same-named `function` declaration; “result annotation” adds only the explicit return type required by the generator. The rejected candidates retain unsupported bodies instead of accumulating algorithmic rewrites. Formatting changes around signatures have no runtime effect.

| Algorithm and original file at U | Local source | Every source change | Reason and result |
| --- | --- | --- | --- |
| [`linearSearch`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/search/linear_search.ts) | [linear_search.ts](linear_search.ts) | Named declaration; specialize `any[]` and `any` to `number[]` and `number`; move `let i = 0` immediately before the `for`; introduce `const absent: number = 0` and `let result = absent - 1`; replace `return i` by `result = i; break`; return `result` after the loop; contract tags. | First-order typed declarations are required. The search leaves the loop by `break` and returns the result after it. **Verified; contract proved**, including the first-occurrence promise. |
| [`binarySearchIterative`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/search/binary_search.ts) | [shallow/binary_search.ts](shallow/binary_search.ts) | Named declaration; remove the default initializers for `start` and `end`, leaving explicit numeric parameters; contract tags. | Default parameters are outside the subset the contract's preconditions name; callers supply the interval. **Generated and linked; contract proved**. |
| [`binarySearchRecursive`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/search/binary_search.ts) | [shallow/binary_search.ts](shallow/binary_search.ts) | Named declaration; remove the default initializers; `@decreases end - start + 1`; contract tags. | **Generated and linked; contract proved**. |
| [`jumpSearch`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/search/jump_search.ts) | [shallow/jump_search.ts](shallow/jump_search.ts) | Named declaration; `@decreases array.length - nextIdx` on the first loop. | The first loop's jump bound is not a comparison with a counter, so it needs a measure. **Generated and linked**. |
| [`interpolationSearch`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/search/interpolation_search.ts) | [shallow/interpolation_search.ts](shallow/interpolation_search.ts) | Named declaration. | **Generated and linked**. No numerical-exactness claim is made: safe integral inputs alone do not guarantee an exact interpolation product or quotient. |
| [`bubbleSort`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/sorts/bubble_sort.ts) | [shallow/bubble_sort.ts](shallow/bubble_sort.ts) | Named declaration; contract tags. | **Generated and linked; contract proved**. |
| [`insertionSort`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/sorts/insertion_sort.ts) | [shallow/insertion_sort.ts](shallow/insertion_sort.ts) | Named declaration; contract tags. | **Generated and linked; contract proved**. |
| [`selectionSort`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/sorts/selection_sort.ts) | [shallow/selection_sort.ts](shallow/selection_sort.ts) | Named declaration; contract tags. | **Generated and linked; contract proved**. |
| [`gnomeSort`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/sorts/gnome_sort.ts) | [shallow/gnome_sort.ts](shallow/gnome_sort.ts) | Named declaration. | **Generated and linked**; the derived measure `arr.length - i` does not decrease when the loop steps back, so the model is stuck on every input that needs a swap. |
| [`cycleSort`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/sorts/cycle_sort.ts) | [blocked/cycle_sort.ts](blocked/cycle_sort.ts) | Named declaration and `number[]` result annotation on `cycleSort`; helper names and signatures retained. | **Blocked**: the cycle-rotation loop `while (pos == ...)` has no measure over the program's variables (`cannot find a measure for this loop`). |
| [`shellSort`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/sorts/shell_sort.ts) | [shallow/shell_sort.ts](shallow/shell_sort.ts) | Specialize `<T>(arr: T[]): T[]` to `(arr: number[]): number[]`. | Primitive types are required. **Generated and linked**. |
| [`countingSort`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/sorts/counting_sort.ts) | [blocked/counting_sort.ts](blocked/counting_sort.ts) | Named declaration and `number[]` result annotation. | **Blocked** first by `any`; also `new Array(n).fill(0)`, histogram writes and data-dependent indices. |
| [`QuickSort`, `partition`, `choosePivot`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/sorts/quick_sort.ts) | [blocked/quick_sort.ts](blocked/quick_sort.ts) | Named declarations for all three functions; `number` result on `partition`, `number[]` on `QuickSort`; remove `left`/`right` defaults and their default-value documentation. | **Blocked** by `Math.random` in `choosePivot`; no deterministic pivot is substituted. |
| [`HeapSort`, `buildMaxHeap`, `heapify`, `swap`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/sorts/heap_sort.ts) | [shallow/heap_sort.ts](shallow/heap_sort.ts) | Named declaration for `HeapSort`; `@decreases size - index` on `heapify`. | **Generated and linked**: four functions with `void` helpers, argument-array effects composed through calls, and recursion. |
| [`mergeSort`, `merge`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/sorts/merge_sort.ts) | [merge_sort.ts](merge_sort.ts) | Use `array.slice(0)` in the base case and `array.slice(midIndex)` for the right half; replace `Array<number>(left.length + right.length)` with `const result: number[] = []`; remove `curIndex`; replace both indexed writes/postincrements by `push` followed by increment of the input index; replace the two tail-copy loops and `return result` by `return [...result, ...left.slice(leftIndex), ...right.slice(rightIndex)]`; contract tags, with the loop's `@decreases`. | Preallocated arrays (`Array<number>(n)`) are outside the subset. Names, recursive subdivision, strict `<` comparison, and right-on-tie behavior are preserved. Both versions return a fresh array, including the base case. **Verified; contract proved**; allocation strategy changes, sequence semantics do not. |
| [`knapsack`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/dynamic_programming/knapsack.ts) | [dynamic_programming/knapsack.ts](dynamic_programming/knapsack.ts) | Named declaration; import of the `@spec` recurrence `best` of [dynamic_programming/knapsack_spec.ts](dynamic_programming/knapsack_spec.ts), which the contract tags name; contract tags. | **Verified; contract proved**, and optimality on integer inputs. |
| [`bellmanFord`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/graph/bellman_ford.ts) | [blocked/bellman_ford.ts](blocked/bellman_ford.ts) | Named declaration. | **Blocked** first by the tuple type `[number, number][][]`; then `Array(n)` without `new`, whose `fill` result is `any`, and `for (const [child, weight] of graph[node])`, a destructuring head over a row of tuples. |

| [`calculateMean`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/maths/calculate_mean.ts) | [calculate_mean.ts](calculate_mean.ts) | Named declaration; contract tags. | The `reduce` callback is an arrow function, created and called through the callback link of `reduce`; the `throw` leaves the model on an empty array, which the precondition excludes. **Verified; contract proved**: the result is the sum by `reduce` divided by the length. |
The `blocked/` files are diagnostic fixtures, not alternative public APIs. Retaining an unsupported construct records a blocker rather than asserting that changing syntax alone would suffice. Contract tags are JSDoc comments and change no behavior.

## Checked models and theorems

[`TheAlgorithms/LinearSearch.lean`](../TheAlgorithms/LinearSearch.lean), [`TheAlgorithms/MergeSort.lean`](../TheAlgorithms/MergeSort.lean) and [`TheAlgorithms/CalculateMean.lean`](../TheAlgorithms/CalculateMean.lean) invoke `verify_ts` on the three modules, which generates the models, their link theorems and the obligations of the contracts in the sources, and prove the obligations the automation leaves open. No hand-written model replaces the generated definitions. The link theorems establish semantic equivalence on arrays in the required realm wherever a model returns a result; the contracts show the models return one. Returned sort arrays are fresh and caller cells are preserved. The original upstream source is not itself the subject of a semantic link theorem; equivalence of the small patches is checked by execution below.

| Contract | Specification and preconditions |
| --- | --- |
| `linearSearch` | For every array and target, the result is `-1` and no element strictly equals the target, or it is an index of an element that does, and no earlier element does. The loop invariant: the counter is in bounds, the result is still `-1`, and no element before the counter matches. |
| `merge` | Given inputs whose lengths sum to at most `2^32 - 1`, the result is a permutation of their concatenation, and sorted when the inputs are sorted and contain no NaN. The loop invariant and measure are those of [`sorting/mergeSort.ts`](../sorting/mergeSort.ts); the strict comparison takes from the right input on ties. |
| `mergeSort` | The result is a permutation of the input, and sorted when the input contains no NaN. Infinities and both signed zeros are allowed. |
| `calculateMean` | For a nonempty array, the result is the same Number as `numbers.reduce((sum, x) => sum + x, 0) / numbers.length`: the sum in the order of the array, with Number addition and division. |

Search matches use `JS.Number.equal`, the semantics of numeric `===`, not equality of Number bit patterns: `+0` matches `-0`; NaN never matches, including a NaN target. Linear search needs no sortedness or no-NaN precondition. Sort permutation uses bit equality, so it preserves signed zeros and even NaN payloads exactly. Sortedness uses JavaScript `<=` for every earlier/later pair, with the necessary no-NaN hypothesis.

Reusable Number, array, sortedness, permutation and loop-invariant facts live in the semantics package's [`JS.Verify.Lib`](../../semantics/JS/Verify/Lib/README.md). Proof/tool friction is catalogued in [PAIN.md](PAIN.md).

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
systemd-run --user --scope -p MemoryMax=15G env LEAN_NUM_THREADS=1 lake --wfail build TheAlgorithmsShallow
node thealgorithms/check.mjs /home/agent/code/thealgorithms-typescript
```

The check script elaborates both accepted modules' Lean files afresh, with their contracts' obligations, and requires them to be warning-free. It invokes `verify_ts` separately on every blocked module and asserts its specific diagnostic. A rejected module is an expected failure, not a success counted as verification. Temporary source files are removed even if a check fails.

The script also compares both adapted algorithms against source read by `git show U:path` from the pinned external checkout. It enumerates every array of length zero through four over `[-Infinity, -1, -0, +0, 1, Infinity, NaN]`: 2,801 arrays, 19,607 search calls, and 2,801 sort calls. Comparisons use `Object.is` elementwise, so signed-zero order and NaN placement are checked. It also compares bubble, insertion and selection sort against their upstream bodies, checks their in-place returns, compares iterative binary search on sorted NaN-free inputs, checks fresh output and preservation of the input for merge sort, and compares the mean, its value or its error, on the same arrays. These execution checks support patch fidelity; they do not replace the universally quantified Lean proofs.

## The other algorithms

[`shallow/`](shallow) holds the sources of the nine other generated algorithms; [`TheAlgorithmsShallow/`](../TheAlgorithmsShallow) generates their models and link theorems. The sources keep in-place writes, swaps, nested loops, early returns and calls between helpers; every source change is in the table above.

| Algorithm | Model and link | Contract |
| --- | --- | --- |
| `bubbleSort` | checked | proved through generated loop contracts; hand preservation proofs |
| `insertionSort` | checked | proved through generated nested-loop contracts and loop-entry snapshots |
| `selectionSort` | checked | proved through generated loop contracts; hand preservation proofs |
| `gnomeSort` | checked; stuck on every input that needs a swap | none |
| `shellSort` | checked | none |
| `interpolationSearch` | checked | none |
| `HeapSort`, `buildMaxHeap`, `heapify`, `swap` | checked | none |
| `binarySearchIterative` | checked | proved through generated search-window contracts; hand entry, preservation and absence proofs |
| `binarySearchRecursive` | checked | proved, from `binarySearchRecursive_correct` |
| `jumpSearch` | checked | none |

The link theorem `«f_link»` of a function holds whenever its model returns `some r`; a model that is stuck on an input says nothing about that input. The contracts show the models return a result and that it is correct; their obligations are discharged by hand proofs on the models, in the same files.

The sort contracts state that for an array without NaN, the model returns a result whose returned array and final argument contents are one sorted permutation of the input. The search contracts state that for a sorted array without NaN of at most `2^30` elements, a target other than NaN and the interval `0` to `array.length - 1`, the result is `null` exactly when no element strictly equals the target, and otherwise an index of an element that does. The bound `2^30` is needed: `(start + end) >> 1` is the floor of the half only while the sum is below `2^31`, and the models are stuck beyond it. Bubble and selection sort put their nested loop invariants in the TypeScript sources; iterative binary search tags its bounded window and excluded regions. Their hand proofs establish one iteration of each generated preservation obligation, using `JS.Verify.Lib` for order, array operations and sorting invariants; generated exit theorems supply loop induction. Insertion sort carries its held-value hole in nested-loop contracts with loop-entry snapshots. The link theorems and the correctness theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Dynamic programming

[`TheAlgorithms/Knapsack.lean`](../TheAlgorithms/Knapsack.lean) verifies `knapsack`, which allocates the table `new Array(n + 1).fill(0).map(() => new Array(capacity + 1).fill(0))`, fills it row by row with `Math.max` of the two choices, and throws for arrays of different lengths. Its contract, for an integral capacity below `2^32 - 1` and weights that are safe integers at least `1`, says that it throws exactly when the lengths differ, and otherwise returns `best(capacity, weights, values, weights.length)`, the recurrence of [knapsack_spec.ts](dynamic_programming/knapsack_spec.ts) evaluated in binary64 like the table. The loop invariants say which cells hold `best`: the rows before the item index, the cells before the capacity counter in the current row, and column `0` of the rows after it. Every obligation has a hand proof (see [the examples' README](../README.md#coverage-on-the-examples)).

`knapsack_model_optimal` adds integer values whose magnitudes sum to at most `2^53` and weights below `2^53`: the model returns the Number of an integer `v`, some selection of items whose total weight is at most the capacity has total value `v`, and no such selection has more. `best_knap` shows that on these inputs `best` is the Number of `JS.Verify.Lib.knap`, the recurrence over integers, whose optimality `knap_achieved` and `knap_optimal` prove in [`JS.Verify.Lib.Knapsack`](../../semantics/JS/Verify/Lib/Knapsack.lean). `knapsack_optimal` is the same statement for a call of the deep `knapsack` from a world with the module's environment, through the generated link: the call returns that value and keeps every cell of the caller.

`check.mjs` elaborates the Lean file afresh and requires it to be warning-free, and runs the original and the patched `knapsack` on every capacity up to 6 with up to four items of weights in `1..3` and values in `{-1, 0, 3}`, and on arrays of different lengths: results and thrown messages agree, every result equals `best`, and every result is the best value of a selection that fits.

## Data structures

The classes of `data_structures/` that fit the verifier's class support live in [`data_structures/`](data_structures); [`TheAlgorithms/Heap.lean`](../TheAlgorithms/Heap.lean) and [`TheAlgorithms/Stack.lean`](../TheAlgorithms/Stack.lean) generate their models and contract obligations and prove the residual ones. Modules with classes have models and contracts but no link theorems to the deep semantics yet.

| Class and original file at U | Local source | Every source change | Result |
| --- | --- | --- | --- |
| [`MinHeap`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/data_structures/heap/heap.ts) | [data_structures/heap.ts](data_structures/heap.ts) | Merge `Heap<T>` and `MinHeap<T> extends Heap<T>` into one class `MinHeap` over `number`; replace the comparator field and the constructor's comparator parameter by the method `compare(a, b) { return a < b }`, `MinHeap`'s default comparator; remove `bubbleUp`'s default `index = this.size() - 1` and pass `this.heap.length - 1` in `insert`; initialize `let parentIndex` and `let childIndexToSwap` to `0`; remove `check` and `_check`; **fix** `sinkDown`'s loop condition to `leftChildIndex < this.size()`; contract tags, with `@decreases this.heap.length - index` on `sinkDown`'s loop. | Classes, default parameters with `this`, comparator closures and uninitialized declarations are outside the subset; `_check` has a default parameter and the bug's truthiness tests. **Verified; every obligation proved**: the constructor establishes the heap order, `insert` and `extract` preserve it, `insert` adds its value to the multiset, and `extract` removes and returns a smallest element. |
| the same | [data_structures/heap_unfixed.ts](data_structures/heap_unfixed.ts) | The changes above except the fix. | The [bug](HEAP_BUG.md): `#ts_check` finds `{heap: [1, 0]}` against `sinkDown`'s postcondition and `ts_refute` proves it false there; inserting 0, 0, 1 extracts 0, 1, 0. |
| [`Stack`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/data_structures/stack/stack.ts) | [data_structures/stack.ts](data_structures/stack.ts) | Specialize `T` to `number`; remove the constructor's default `limit = Number.MAX_VALUE`; contract tags. | **Verified**: `push` appends within the limit, `pop` removes and returns the last element, `top` returns it or `null`; two residual proofs. |
| [`ArrayQueue`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/data_structures/queue/array_queue.ts) | [data_structures/array_queue.ts](data_structures/array_queue.ts) | Specialize `T` to `number`, `implements Queue<number>`; [queue.ts](data_structures/queue.ts), the interface of the type-only import, is unchanged; contract tags. | **Verified**: `enqueue` appends, `dequeue` removes and returns the first element, `peek` returns it or `null`; one residual proof. |
| `MaxHeap` | none | | The same code as `MinHeap` with `a > b`; it has the same bug (inserting 1, 0, −1 extracts 1, −1, 0). Its proofs would mirror `MinHeap`'s for the reversed order. |
| `PriorityQueue` | none | | **Blocked**: it extends `MinHeap` and calls the closure field `keys_index`. |
| `DisjointSet` | none | | **Blocked**: `Array.from` with a callback and `Array(n).fill(1)`; `find`'s recursion ends by the structure of the forest, not by a measure of its arguments. |
| `CircularQueue` | none | | **Blocked**: `new Array(size)` has holes, and `%` is outside the subset. |
| `StackQueue` | none | | **Blocked**: it imports `Stack` and holds instances in fields. |

The linked lists, the binary search tree, the tries and the hash map and set are object graphs, which the ownership discipline of the verifier excludes.

`check.mjs` elaborates both Lean files afresh and requires them to be warning-free, elaborates the unfixed heap with the refutation and the counterexample search, and compares every sequence of up to five operations on the patched classes, results and thrown errors alike, with the original classes: the unfixed `MinHeap` agrees with the original on every sequence; the fixed one extracts a smallest present element at every step and returns different values (other than the other one of `0` and `-0`) only on sequences where the original extracts an element that is not the smallest; `Stack` (with limits 0, 2 and the default) and `ArrayQueue` agree on every sequence.
