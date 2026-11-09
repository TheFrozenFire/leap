# TypeScript verification coverage survey

This report measures the pinned corpora in `corpora.json` against the pipeline recorded in `run.json`. `functions.jsonl` records every callable's original module result and its separate dependency-closure probe. A checked link establishes semantic equivalence to a shallow model; functional correctness remains a separate theorem.

## Corpus pins and scope

| Corpus | Pinned commit | Modules | Direct functions | Callable members / instance methods |
| --- | --- | --- | --- | --- |
| thealgorithms | [19b4ced86c99](https://github.com/TheAlgorithms/TypeScript/tree/19b4ced86c99815f142d4a46a028f55487b8038a) | 105 | 95 | 153 |
| es-toolkit | [c70e15eab45a](https://github.com/toss/es-toolkit/tree/c70e15eab45a4b6e34a3c29041ded945266a20d7) | 856 | 745 | 56 |
| scure-base | [aa43a49a52de](https://github.com/paulmillr/scure-base/tree/aa43a49a52dee13a9f431096cfba9b4f3b345dbc) | 1 | 2 | 56 |

Tests, declarations, benchmarks and package-manager directories are excluded. es-toolkit includes all of `src/`, including compat, internal, iterator, fp and server modules. Re-export barrels count as modules; their function exports are counted at the defining module, avoiding multiplication through barrels. Callable members include codec methods and instance methods visible in an exported class type, including inherited and TypeScript-private members; these member records are separated by `kind`. Static class methods and nested callable members beyond one level are outside the member inventory.

scure-base supplies a production, pure TypeScript byte/text encoding workload whose round-trip, canonicality and checksum properties differ from the sorting and collection workloads. Its exported `__TESTS` helpers remain in scope because they are exports of `index.ts`.

## Measured stage reach

Every cell gives accepted original modules / accepted exported callables in their original module / accepted callable dependency probes. A probe retaining every statement reuses the identical module measurement. Probe counts are callable-weighted; multiple methods of the same exported object can share one measurement. Blocked stages are not failures and have not run. The typed frontend is shown separately so its rejection is not attributed to `jstypecheck`. Generator and Lean link checking run independently of sound-typing acceptance, because `verify_ts` does not call `jstypecheck`.

| Corpus | Frontend | Typed frontend | jstypecheck | Link generated | verify_ts checked |
| --- | --- | --- | --- | --- | --- |
| thealgorithms | 88 / 160 / 160 | 66 / 67 / 71 | 12 / 8 / 9 | 15 / 15 / 15 | 15 / 15 / 15 |
| es-toolkit | 644 / 555 / 549 | 193 / 156 / 156 | 82 / 49 / 49 | 12 / 12 / 12 | 12 / 12 / 12 |
| scure-base | 0 / 0 / 36 | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |

## Ranked first blockers

Ranking uses the first measured failure per callable dependency probe, in frontend → typed frontend → jstypecheck → generator → Lean order. Each callable contributes once. Independent generator failures after a typing failure appear in the stage-specific table. Counts describe the pinned source and the classifier in `report.py`; the raw positioned diagnostics are the evidence.

| Rank | Category | thealgorithms | es-toolkit | scure-base | Total | Example |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | Type features and typing restrictions | 15 | 307 | 36 | 358 | thealgorithms:generateParentheses, es-toolkit:compareValues |
| 2 | Rejected source syntax | 2 | 243 | 22 | 267 | thealgorithms:XORCipher, es-toolkit:bigIntRangeLength |
| 3 | Built-ins and method contracts | 40 | 147 | 0 | 187 | thealgorithms:addBinary, es-toolkit:at |
| 4 | Classes and object invariants | 144 | 0 | 0 | 144 | thealgorithms:DisjointSet.find, thealgorithms:DisjointSet.join |
| 5 | Map and Set | 3 | 42 | 0 | 45 | thealgorithms:findFactors, es-toolkit:difference |
| 6 | Bounds, narrowing and safe typing | 21 | 11 | 0 | 32 | thealgorithms:generateCombinations, es-toolkit:chunkBy |
| 7 | Strict TypeScript/compiler environment | 14 | 9 | 0 | 23 | thealgorithms:HashMapSet.initMap, es-toolkit:bind |
| 8 | Declaration forms and explicit signatures | 1 | 17 | 0 | 18 | thealgorithms:nthFibonacciRecursively, es-toolkit:head |
| 9 | Callbacks and closures | 0 | 6 | 0 | 6 | es-toolkit:stubFour, es-toolkit:stubNull |
| 10 | Numeric operators and binary64 obligations | 5 | 1 | 0 | 6 | thealgorithms:isPowerOfTwo, es-toolkit:compareValues |
| 11 | Generics and constraints | 0 | 5 | 0 | 5 | es-toolkit:countBy, es-toolkit:groupBy |
| 12 | Typed arrays and byte codecs | 0 | 3 | 0 | 3 | es-toolkit:isArrayBuffer, es-toolkit:isTypedArray |
| 13 | Loop scope, measures and invariants | 1 | 0 | 0 | 1 | thealgorithms:logTwo |
| 14 | Mutation, ownership and effects | 0 | 0 | 0 | 0 |  |
| 15 | Imports and re-exports | 0 | 0 | 0 | 0 |  |
| 16 | Generated Lean proof obligations | 0 | 0 | 0 | 0 |  |
| 17 | Resource budget | 0 | 0 | 0 | 0 |  |

### Most frequent first diagnostics

These are the actual first reasons before grouping into categories. Long messages are abbreviated here; the JSONL records preserve the diagnostic text.

| Stage | First reason | thealgorithms | es-toolkit | scure-base |
| --- | --- | --- | --- | --- |
| frontend | unsupported expression RegularExpressionLiteral | 1 | 191 | 22 |
| typedFrontend | 'any' is unsupported in typed code | 12 | 190 | 0 |
| typedFrontend | classes are unsupported in typed code | 72 | 0 | 0 |
| typedFrontend | type assertions ('as') are unsupported in typed code | 0 | 53 | 0 |
| frontend | assignment-style class field initialization is unsupported | 47 | 0 | 0 |
| typedFrontend | conditional types are unsupported in typed code | 0 | 6 | 36 |
| typechecker | type 'string' has no method 'replaceAll' | 0 | 28 | 0 |
| frontend | unsupported modifier public | 25 | 0 | 0 |
| typedFrontend | type 'Iterator<T, any, any>' from the standard library is unsupported in typed code | 0 | 25 | 0 |
| typedFrontend | type 'ArrayLike<T>' from the standard library is unsupported in typed code | 0 | 20 | 0 |
| typechecker | type '(this: unknown, number) => number' has no method 'isInteger' | 15 | 4 | 0 |
| typedFrontend | type 'Set<T>' from the standard library is unsupported in typed code | 0 | 19 | 0 |
| frontend | private names are unsupported | 0 | 17 | 0 |
| generator | verification supports numbers, Booleans, strings, records, pairs of primitives, arrays of these and arrays of arrays | 0 | 16 | 0 |
| frontend | unsupported statement ForInStatement | 0 | 15 | 0 |
| frontend | Cannot find module './map' or its corresponding type declarations. | 14 | 0 | 0 |
| generator | verification requires named function declarations, const arrows, classes, imports, interfaces and type aliases | 0 | 14 | 0 |
| typechecker | 'new' is unsupported in typed code | 10 | 3 | 0 |
| frontend | unsupported expression DeleteExpression | 0 | 12 | 0 |
| typechecker | loose equality is unsupported in typed code; use === or !== | 1 | 11 | 0 |

### Original-module first blockers

These count complete original modules, including barrels and modules without exported callables. They are independent of the callable-weighted dependency-probe ranking.

| Category | thealgorithms | es-toolkit | scure-base |
| --- | --- | --- | --- |
| Type features and typing restrictions | 19 | 354 | 0 |
| Rejected source syntax | 2 | 209 | 1 |
| Built-ins and method contracts | 34 | 155 | 0 |
| Map and Set | 3 | 46 | 0 |
| Bounds, narrowing and safe typing | 19 | 11 | 0 |
| Classes and object invariants | 18 | 3 | 0 |
| Declaration forms and explicit signatures | 0 | 19 | 0 |
| Mutation, ownership and effects | 0 | 19 | 0 |
| Callbacks and closures | 0 | 16 | 0 |
| Generics and constraints | 0 | 6 | 0 |
| Numeric operators and binary64 obligations | 5 | 1 | 0 |
| Strict TypeScript/compiler environment | 2 | 3 | 0 |
| Typed arrays and byte codecs | 0 | 3 | 0 |
| Loop scope, measures and invariants | 1 | 0 | 0 |
| Imports and re-exports | 0 | 1 | 0 |

## Stage-specific rejection counts

Counts are callable-weighted dependency probes. A callable can contribute at both a typing stage and the independent generator stage; columns must not be added to estimate additional verifiable functions.

| Category | frontend | typedFrontend | typechecker | generator | verify |
| --- | --- | --- | --- | --- | --- |
| Type features and typing restrictions | 0 | 328 | 13 | 370 | 0 |
| Rejected source syntax | 267 | 0 | 0 | 0 | 0 |
| Built-ins and method contracts | 0 | 68 | 119 | 0 | 0 |
| Classes and object invariants | 72 | 72 | 0 | 65 | 0 |
| Map and Set | 0 | 44 | 1 | 1 | 0 |
| Bounds, narrowing and safe typing | 0 | 0 | 32 | 1 | 0 |
| Strict TypeScript/compiler environment | 23 | 0 | 0 | 0 | 0 |
| Declaration forms and explicit signatures | 0 | 0 | 0 | 224 | 0 |
| Callbacks and closures | 0 | 0 | 0 | 22 | 0 |
| Numeric operators and binary64 obligations | 0 | 0 | 2 | 9 | 0 |
| Generics and constraints | 0 | 5 | 0 | 0 | 0 |
| Typed arrays and byte codecs | 0 | 1 | 2 | 0 | 0 |
| Loop scope, measures and invariants | 0 | 0 | 0 | 9 | 0 |
| Mutation, ownership and effects | 0 | 0 | 0 | 17 | 0 |

## Estimated unlock and implementation work

For every category and corpus, `next / exposure` means measured functions whose first blocker is this category / functions whose declaration closure contains this feature or an observed rejection in the category. `next` estimates opportunities to reach another stage, not successful verification. `exposure` estimates the broader affected surface of an extension, not its guaranteed yield. Feature detection is syntactic, imported implementations are not expanded, and spelling-based dependency closure can retain unrelated declarations. Full-verification yield is unknown until the censored downstream stages run. Counts overlap and must not be summed. Numeric exposure counts arithmetic and bitwise syntax; it does not assert that those functions actually leave the safe-integer range. `*.method` call names are syntactic receiver-agnostic candidates and may be user methods.

| Category | thealgorithms next / exposure | es-toolkit next / exposure | scure-base next / exposure |
| --- | --- | --- | --- |
| Type features and typing restrictions | 15 / 66 (27%) | 307 / 583 (73%) | 36 / 58 (100%) |
| Rejected source syntax | 2 / 2 (1%) | 243 / 246 (31%) | 22 / 22 (38%) |
| Built-ins and method contracts | 40 / 224 (90%) | 147 / 538 (67%) | 0 / 58 (100%) |
| Classes and object invariants | 144 / 159 (64%) | 0 / 10 (1%) | 0 / 0 (0%) |
| Map and Set | 3 / 30 (12%) | 42 / 89 (11%) | 0 / 0 (0%) |
| Bounds, narrowing and safe typing | 21 / 21 (8%) | 11 / 11 (1%) | 0 / 0 (0%) |
| Strict TypeScript/compiler environment | 14 / 14 (6%) | 9 / 9 (1%) | 0 / 0 (0%) |
| Declaration forms and explicit signatures | 1 / 40 (16%) | 17 / 184 (23%) | 0 / 0 (0%) |
| Callbacks and closures | 0 / 153 (62%) | 6 / 405 (51%) | 0 / 58 (100%) |
| Numeric operators and binary64 obligations | 5 / 128 (52%) | 1 / 41 (5%) | 0 / 56 (97%) |
| Generics and constraints | 0 / 148 (60%) | 5 / 453 (57%) | 0 / 58 (100%) |
| Typed arrays and byte codecs | 0 / 0 (0%) | 3 / 14 (2%) | 0 / 58 (100%) |
| Loop scope, measures and invariants | 1 / 179 (72%) | 0 / 238 (30%) | 0 / 58 (100%) |
| Mutation, ownership and effects | 0 / 0 (0%) | 0 / 17 (2%) | 0 / 0 (0%) |
| Imports and re-exports | 0 / 82 (33%) | 0 / 526 (66%) | 0 / 0 (0%) |
| Generated Lean proof obligations | 0 / 0 (0%) | 0 / 0 (0%) | 0 / 0 (0%) |
| Resource budget | 0 / 0 (0%) | 0 / 0 (0%) | 0 / 0 (0%) |

### Type features and typing restrictions

Semantics: Most types erase; recursive records and accessors still require the corresponding heap/lookup behavior.

Typing: Handle observed any/assertions, predicates, mapped/conditional/indexed-access types, recursive shapes, index signatures, overloads, coercive comparisons and checking of unreachable code without importing TypeScript's unsound rules.

Generator: Elaborate types to supported representations, including nested arrays/records, unions, readonly shapes and partial results; generate explicit proof obligations for assertions.

Example: [thealgorithms `generateParentheses`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/backtracking/generateparentheses.ts#L8), generator: `verification supports numbers, Booleans, strings, records, pairs of primitives, arrays of these and arrays of arrays, not (chars: string, openParentheses: number, closedParentheses: number) => void`.

Example: [es-toolkit `compareValues`](https://github.com/toss/es-toolkit/blob/c70e15eab45a4b6e34a3c29041ded945266a20d7/src/_internal/compareValues.ts#L41), typedFrontend: `'any' is unsupported in typed code`.

Example: [scure-base `base16.encode`](https://github.com/paulmillr/scure-base/blob/aa43a49a52dee13a9f431096cfba9b4f3b345dbc/index.ts#L493), typedFrontend: `conditional types are unsupported in typed code`.

### Rejected source syntax

Semantics: Default exports require export mapping; regular expressions, BigInt, private fields, enums and for-in each need faithful semantics before admission. Ambient declarations erase but require sound contracts for the external globals they claim.

Typing: Add sound rules for the particular admitted syntax/runtime type; syntax erasure is sufficient only for genuinely erased forms.

Generator: Generate links for the admitted forms; default-export declaration normalization must preserve binding, naming and initialization behavior.

Example: [thealgorithms `XORCipher`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/ciphers/xor_cipher.ts#L12), frontend: `unsupported expression RegularExpressionLiteral`.

Example: [es-toolkit `bigIntRangeLength`](https://github.com/toss/es-toolkit/blob/c70e15eab45a4b6e34a3c29041ded945266a20d7/src/_internal/bigIntRangeLength.ts#L12), frontend: `unsupported expression BigIntLiteral`.

Example: [scure-base `base32crockford.encode`](https://github.com/paulmillr/scure-base/blob/aa43a49a52dee13a9f431096cfba9b4f3b345dbc/index.ts#L574), frontend: `unsupported expression RegularExpressionLiteral`.

### Built-ins and method contracts

Semantics: Check each named operation against JS/Builtins and its unsupported branches; add missing host/ECMAScript behavior and certified reusable specifications.

Typing: Extend JS.Types.Library with proved constructor/global/method contracts; shrinking arrays and callbacks must invalidate affected refinements.

Generator: Add shallow operations and total-correctness rules per observed name, receiver, arity and effect; a built-in's existence in the interpreter is insufficient.

Example: [thealgorithms `addBinary`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/bit_manipulation/add_binary.ts#L8), typechecker: `cannot find name 'parseInt'`.

Example: [es-toolkit `at`](https://github.com/toss/es-toolkit/blob/c70e15eab45a4b6e34a3c29041ded945266a20d7/src/array/at.ts#L16), typechecker: `'new' is unsupported in typed code`.

Example: [thealgorithms `coinChange`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/dynamic_programming/coin_change.ts#L13), typechecker: `cannot find name 'Array'`.

### Classes and object invariants

Semantics: Public classes, inheritance and receivers already have interpreter support; extend only the rejected private/decorator forms actually needed.

Typing: Admit constructors, instance stores, receiver types and invariant-preserving field updates with a sound alias discipline.

Generator: Represent object state, constructor/method links, dynamic lookup and user-supplied representation invariants; handle inherited implementations.

Example: [thealgorithms `DisjointSet.find`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/data_structures/disjoint_set/disjoint_set.ts#L33), typedFrontend: `classes are unsupported in typed code`.

Example: [thealgorithms `DisjointSet.join`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/data_structures/disjoint_set/disjoint_set.ts#L44), typedFrontend: `classes are unsupported in typed code`.

### Map and Set

Semantics: Map/Set built-ins already exist; prove reusable lookup, update, iteration and SameValueZero specifications, including mutation during iteration.

Typing: Add nominal collection types, constructors and method/iterator contracts, preserving key/value types and sound effects.

Generator: Add ordered finite collection models, ownership and separation predicates, iteration measures, and membership/cardinality invariants.

Example: [thealgorithms `findFactors`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/maths/factors.ts#L11), typedFrontend: `type 'Set<number>' from the standard library is unsupported in typed code`.

Example: [es-toolkit `difference`](https://github.com/toss/es-toolkit/blob/c70e15eab45a4b6e34a3c29041ded945266a20d7/src/array/difference.ts#L23), typedFrontend: `type 'Set<T>' from the standard library is unsupported in typed code`.

Example: [thealgorithms `factorize`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/maths/prime_factorization.ts#L9), typedFrontend: `type 'Map<number, number>' from the standard library is unsupported in typed code`.

### Bounds, narrowing and safe typing

Semantics: Out-of-bounds reads return undefined; preserve this behavior in specifications.

Typing: Strengthen numeric/index relations, loop joins and initialized-array reasoning, and maintain the existing invariant mutable-array policy.

Generator: Generate conditional bounds, interval/length facts and initialized-prefix invariants, including empty-input and partial-result branches.

Example: [thealgorithms `generateCombinations`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/backtracking/all_combinations_of_size_k.ts#L12), typechecker: `the declaration of 'n' shadows a binding in scope; typed code does not shadow bindings`.

Example: [es-toolkit `chunkBy`](https://github.com/toss/es-toolkit/blob/c70e15eab45a4b6e34a3c29041ded945266a20d7/src/array/chunkBy.ts#L29), typechecker: `type 'T[] | undefined' has no method 'push'`.

Example: [thealgorithms `isBipartite`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/graph/bipartite_graph.ts#L33), typechecker: `the index may be out of bounds; write elements within 'colors.length' or use push`.

### Strict TypeScript/compiler environment

Semantics: No semantics change fixes a compiler diagnostic; establish a supported source/library/compiler baseline first.

Typing: The frontend runs pinned TypeScript 5.9.3 strict checking with no ambient packages and no corpus tsconfig; source annotations or a justified compiler/library update may be needed.

Generator: Only run on source accepted by the actual frontend; retain imported-dependency diagnostics and distinguish compiler errors from sound-checker errors.

Example: [thealgorithms `HashMapSet.initMap`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/data_structures/set/hash_map_set.ts#L21), frontend: `Cannot find module './map' or its corresponding type declarations.`.

Example: [es-toolkit `bind`](https://github.com/toss/es-toolkit/blob/c70e15eab45a4b6e34a3c29041ded945266a20d7/src/compat/function/bind.ts#L26), frontend: `Property 'placeholder' does not exist on type '(func: (...args: any[]) => any, thisObj: any, ...partialArgs: any[]) => (...args: any[]) => any'.`.

Example: [thealgorithms `HashMapSet.add`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/data_structures/set/hash_map_set.ts#L11), frontend: `Cannot find module './map' or its corresponding type declarations.`.

### Declaration forms and explicit signatures

Semantics: Variable-bound functions, local export lists and top-level initialization already have single-module syntax/semantics except default exports.

Typing: Keep exact inferred signatures and overload implementation checks rather than accepting unsound annotation erasure.

Generator: Handle inferred results, arrow/function-expression bindings, local exports, module constants, optional/default/rest parameters and non-function initialization with matching module proofs.

Example: [thealgorithms `nthFibonacciRecursively`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/maths/fibonacci.ts#L53), generator: `a recursive function without array parameters needs a @decreases tag`.

Example: [es-toolkit `head`](https://github.com/toss/es-toolkit/blob/c70e15eab45a4b6e34a3c29041ded945266a20d7/src/array/head.ts#L50), generator: `verification requires named function declarations, const arrows, classes, imports, interfaces and type aliases`.

Example: [es-toolkit `initial`](https://github.com/toss/es-toolkit/blob/c70e15eab45a4b6e34a3c29041ded945266a20d7/src/array/initial.ts#L70), generator: `verification requires named function declarations, const arrows, classes, imports, interfaces and type aliases`.

### Callbacks and closures

Semantics: Functions and closures already execute; add reusable call specifications that quantify over captured state and effects.

Typing: The checker already supports some function types; extend callback built-in contracts, overloads and effect-aware narrowing invalidation as needed.

Generator: Module-bound const arrows and scalar-returning callback arrows have generated closure environments and deep links. Extend higher-order models to callbacks returning arrays, richer captures, and callback pre/postconditions and termination/effect obligations.

Example: [es-toolkit `stubFour`](https://github.com/toss/es-toolkit/blob/c70e15eab45a4b6e34a3c29041ded945266a20d7/src/compat/_internal/stubFour.ts#L1), generator: `module constants initialize named arrow functions`.

Example: [es-toolkit `stubNull`](https://github.com/toss/es-toolkit/blob/c70e15eab45a4b6e34a3c29041ded945266a20d7/src/compat/_internal/stubNull.ts#L1), generator: `module constants initialize named arrow functions`.

### Numeric operators and binary64 obligations

Semantics: Binary64 arithmetic and bitwise operations already exist; exponentiation has an explicit exactness gap. Avoid replacing Number arithmetic by unbounded integer arithmetic.

Typing: Preserve Number behavior, reject unmodelled arithmetic, and express refinements for integer ranges and bit operations where needed.

Generator: Add multiplication, division/remainder, unary/bitwise and general Math rules; prove rounding, overflow and safe-integer bounds or reason directly about binary64.

Example: [thealgorithms `isPowerOfTwo`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/bit_manipulation/is_power_of_2.ts#L25), generator: `unsupported operator &`.

Example: [es-toolkit `compareValues`](https://github.com/toss/es-toolkit/blob/c70e15eab45a4b6e34a3c29041ded945266a20d7/src/compat/_internal/compareValues.ts#L21), typechecker: `operator cannot be applied to types 'V' and 'V'`.

Example: [thealgorithms `isPowerOfFour`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/bit_manipulation/is_power_of_4.ts#L15), generator: `unsupported operator &`.

### Generics and constraints

Semantics: Type parameters erase; no new runtime arithmetic or object behavior follows merely from generics.

Typing: Unconstrained type variables have support; add constrained quantification and sound instantiation for the observed constraints.

Generator: Generate parametric models and representation predicates, or a justified explicit monomorphization scheme, with polymorphic call links.

Example: [es-toolkit `countBy`](https://github.com/toss/es-toolkit/blob/c70e15eab45a4b6e34a3c29041ded945266a20d7/src/fp/array/countBy.ts#L20), typedFrontend: `constrained type parameters are unsupported in typed code`.

Example: [es-toolkit `groupBy`](https://github.com/toss/es-toolkit/blob/c70e15eab45a4b6e34a3c29041ded945266a20d7/src/fp/array/groupBy.ts#L20), typedFrontend: `constrained type parameters are unsupported in typed code`.

### Typed arrays and byte codecs

Semantics: Add ArrayBuffer/typed-array storage, conversion/wrapping, view aliasing, bounds and the TextEncoder/TextDecoder host contracts used by the source.

Typing: Admit the observed typed-array types, generic buffer parameters and their constructors/methods with view-aware effects.

Generator: Link byte-vector models to typed-array views, track byte ranges and bit-buffer widths, and prove encoding/decoding loop invariants.

Example: [es-toolkit `isArrayBuffer`](https://github.com/toss/es-toolkit/blob/c70e15eab45a4b6e34a3c29041ded945266a20d7/src/predicate/isArrayBuffer.ts#L19), typechecker: `cannot find name 'ArrayBuffer'`.

Example: [es-toolkit `isTypedArray`](https://github.com/toss/es-toolkit/blob/c70e15eab45a4b6e34a3c29041ded945266a20d7/src/predicate/isTypedArray.ts#L16), typechecker: `cannot find name 'ArrayBuffer'`.

### Loop scope, measures and invariants

Semantics: Ordinary loop forms already execute; retain exact header scope, updates and break/continue behavior.

Typing: Maintain initialization, bounds and store refinements through loop joins; preserve alias soundness.

Generator: Support header declarations, nested/multiple loops, non-length guards, lexicographic/potential measures, recursion on numbers, and user-supplied data-structure invariants.

Example: [thealgorithms `logTwo`](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/bit_manipulation/log_two.ts#L8), generator: `cannot find a measure for this loop; add a @decreases tag`.

### Mutation, ownership and effects

Semantics: Arrays and ordinary objects already mutate; prove reusable indexed-write, swap, shrink and nested-object specifications.

Typing: Track writes and aliases so element types, object shapes and bounds facts remain sound across calls.

Generator: Infer borrowed/fresh ownership, indexed writes, swaps and compositional effects on several containers; supply separation and frame proofs.

### Imports and re-exports

Semantics: Module graphs already link and evaluate in the spec's order, with live import bindings, namespace objects, re-exports, cycles and top-level await.

Typing: Check imported signatures against proved module summaries and preserve safety across graph evaluation.

Generator: Named imports of functions of verified modules already compose: models call the imported models, links use the imported link theorems under the imported modules' environments, and contracts use their `_spec` theorems. Add namespace imports, imports through re-exports, and imports of constants.

### Generated Lean proof obligations

Semantics: Reuse the independently imported deep AST and program-logic rules; investigate whether a failed goal exposes a missing rule or a false claimed precondition.

Typing: Typing acceptance does not prove termination, functional correctness or absence of exceptions; add only justified refinements.

Generator: Repair arithmetic, decrease, alias, capacity or invariant proofs at the reported source position; never insert sorry or native_decide.

### Resource budget

Semantics: A timeout or memory cap gives no evidence of unsupported source behavior.

Typing: Profile checker costs and separate resource exhaustion from rejection.

Generator: Reduce proof/elaboration cost or make a separately budgeted rerun; this survey keeps each elaboration below 16 GiB.

## Named call surface

The following calls occur in callable declaration closures, whether or not translation reaches them. Already supported calls such as `slice` are included for context. Each callable contributes at most once per call name; this is exposure evidence rather than a claim that every occurrence is unsupported.

| Call | thealgorithms | es-toolkit | scure-base |
| --- | --- | --- | --- |
| `Error` | 145 | 25 | 54 |
| `*.push` | 58 | 44 | 54 |
| `Math.floor` | 77 | 14 | 54 |
| `Object.freeze` | 0 | 48 | 58 |
| `Object.keys` | 0 | 49 | 54 |
| `*.slice` | 4 | 55 | 32 |
| `TypeError` | 3 | 14 | 58 |
| `Array.isArray` | 0 | 57 | 16 |
| `*.map` | 1 | 40 | 28 |
| `Math.ceil` | 1 | 9 | 54 |
| `Uint8Array` | 0 | 5 | 58 |
| `*.charCodeAt` | 1 | 3 | 58 |
| `*.isView` | 0 | 1 | 58 |
| `*.subarray` | 0 | 1 | 58 |
| `TextDecoder` | 0 | 0 | 58 |
| `this._check` | 58 | 0 | 0 |
| `this.bubbleUp` | 58 | 0 | 0 |
| `this.compare` | 58 | 0 | 0 |
| `this.getChildIndexToSwap` | 58 | 0 | 0 |
| `this.getLeftChildIndex` | 58 | 0 | 0 |
| `this.getRightChildIndex` | 58 | 0 | 0 |
| `this.heap.pop` | 58 | 0 | 0 |
| `this.heap.push` | 58 | 0 | 0 |
| `this.isRightlyPlaced` | 58 | 0 | 0 |
| `this.sinkDown` | 58 | 0 | 0 |
| `this.size` | 58 | 0 | 0 |
| `this.swap` | 58 | 0 | 0 |
| `*.codePointAt` | 0 | 2 | 54 |
| `*.decode` | 0 | 0 | 56 |
| `String.fromCharCode.apply` | 0 | 0 | 56 |
| `Uint8Array.of` | 0 | 0 | 56 |
| `aliases[alias]!.charCodeAt` | 0 | 0 | 54 |
| `new Int8Array(128).fill` | 0 | 0 | 54 |
| `RangeError` | 1 | 6 | 46 |
| `Number.isSafeInteger` | 0 | 4 | 44 |
| `Array.from` | 5 | 42 | 0 |
| `*.apply` | 0 | 29 | 16 |
| `*.test` | 0 | 14 | 22 |
| `Number.isInteger` | 19 | 16 | 0 |
| `*.has` | 1 | 33 | 0 |
| `Set` | 2 | 32 | 0 |
| `*.set` | 2 | 23 | 6 |
| `Math.max` | 4 | 27 | 0 |
| `*.encode` | 0 | 0 | 28 |
| `args.map((x) => x.decode).reduce` | 0 | 0 | 28 |
| `args.map((x) => x.encode).reduceRight` | 0 | 0 | 28 |
| `this.isEmpty` | 27 | 0 | 0 |
| `*.toLowerCase` | 0 | 9 | 16 |
| `Map` | 2 | 23 | 0 |
| `Number.isNaN` | 0 | 25 | 0 |
| `*.every` | 1 | 6 | 16 |
| `this.append` | 23 | 0 | 0 |
| `this.pop` | 23 | 0 | 0 |
| `this.push` | 23 | 0 | 0 |
| `this.removeTail` | 23 | 0 | 0 |
| `*.get` | 2 | 17 | 0 |
| `Math.min` | 5 | 14 | 0 |
| `*.endsWith` | 0 | 2 | 16 |
| `*.filter` | 0 | 18 | 0 |
| `*.lastIndexOf` | 0 | 2 | 16 |
