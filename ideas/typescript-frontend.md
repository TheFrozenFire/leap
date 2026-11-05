# TypeScript as a Lean frontend

## Goals

6 (verification beyond Lean), 3 (scaling Lean for software verification), 4 (tooling).

## Sketch

Give a subset of TypeScript a meaning in Lean's type theory, and let leap's checker stack accept `.ts` files as modules. A program stays ordinary TypeScript, type-checked by `tsc` and run by any JavaScript engine. A Lean file next to it imports the `.ts` module and states and proves theorems about its functions by name. The proofs live next to the code; there is no generated Lean source to keep in sync, and the TypeScript is not rewritten for verification, as it is for tools that extract one language into another, such as [Aeneas](../refs/aeneas.md).

**Meaning.** The translation targets Lean's `do` notation, which already has the imperative control flow of a useful subset: local mutable variables, `for` and `while` loops, early `return`, `break`, `continue`, and exceptions through `Except`. Proofs about such code can use Lean's Hoare logic for `do` programs (`Std.Do` and the `mvcgen` tactic, in Lean 4.35). Types map as follows:

- Object types become structures; discriminated unions become inductive types with one constructor per literal discriminant.
- Literal types outside discriminants become subtypes.
- Control-flow narrowing becomes `if h : …` and `match`, which carry the narrowing fact as a hypothesis.
- Generics become type parameters; conditional and mapped types, where needed, are functions computing types.
- `boolean` becomes `Bool`, `bigint` becomes `Int`, `string` becomes a model of UTF-16 code-unit strings, and `number` becomes IEEE 754 binary64 (see the open questions).

TypeScript's own type system is deliberately unsound (`any`, `as`, bivariant method parameters) and is structural, with subtyping, where Lean is nominal without subtyping. So the frontend does not reuse TypeScript's types as Lean types: it elaborates the subset with its own sound typing and rejects code outside it with a precise reason. Goals and terms can be displayed in TypeScript syntax through delaborators, so a user reasons about code that looks like the source.

**Difficulty grows with the subset:**

1. Pure functions over immutable data: `const`, arrow functions, recursion, read-only records and arrays, discriminated unions, `switch`, generics. A direct translation.
2. Local mutation and control flow: mutable locals, loops, early exits, `try`/`catch`. Translates to `do` notation in `Id` or `Except`. Loops that do not terminate structurally need `partial_fixpoint` or a loop combinator with invariant-based proof rules.
3. Shared mutable objects: aliasing, classes with mutable fields, closures that capture mutable variables. These need a heap model and separation-logic reasoning. Aeneas avoids a heap for Rust because ownership rules out aliasing; JavaScript has no such discipline, so the frontend either restricts objects to value semantics (never mutated while shared, checked by the frontend) or adopts a heap monad.
4. Out of scope: `any`, `as`, `eval`, prototype manipulation, effectful getters, `==`. Promises could later map to a task monad.

**DypeScript (`.ds`)**, the second stage: a TypeScript-like syntax for all of Lean, adding dependent types, propositions and proofs, type classes, inductive types and tactics, with runtime code and theorems interleaved in one file as in Lean. `.ds` modules import `.ts` modules of the subset. DypeScript relates to TypeScript as TypeScript relates to JavaScript: erasing propositions, proofs and type-level computation yields TypeScript of the subset, which runs on the usual JavaScript toolchain. Lean's compiler already erases propositions, so runtime code cannot depend on proofs. A first DypeScript can be a syntax category with macros in stock Lean, expanding into Lean terms.

**APIs outside the program** (web APIs, Node, the JavaScript standard library) are modelled the way Lean treats `@[extern]` functions: each gets a Lean model, a reference implementation or a specification, that proofs reason about, while the real implementation runs. Code parameterized by such an interface is verified for every implementation that meets the specification.

**Exhibit: React** ([facebook/react](https://github.com/facebook/react)). React's source is JavaScript with Flow types, not TypeScript: 995 of its 1,272 non-test source files are `@flow`; the React Compiler (`compiler/`, 71k lines) is TypeScript. Flow's annotation syntax is close to TypeScript's, so the frontend either parses Flow too or starts from a mechanical conversion. Targets, by tier:

- Lanes (`react-reconciler/src/ReactFiberLane.js`): render priorities as 31-bit masks with pure functions such as `getHighestPriorityLane(lanes) = lanes & -lanes`, `isSubsetOfLanes` and `mergeLanes`. Tier 1; JavaScript's bitwise operators work on 32-bit integers, so `number` is exact here. Invariants: the highest-priority lane is the lowest set bit and is a member of the set; the lane-set operations form a Boolean algebra.
- The scheduler's task queue (`scheduler/src/SchedulerMinHeap.js`, 95 lines): an array-based binary min-heap with in-place `push`, `pop` and sift loops, ordered by `sortIndex` and then `id`. Tier 2, the array being the only mutated object. Invariants: the heap property is preserved and `pop` returns a minimal task.
- Update queues (`react-reconciler/src/ReactFiberClassUpdateQueue.js`, and the hook queues in `ReactFiberHooks.js`): updates are applied in insertion order, and those skipped for insufficient priority are later rebased together with all updates after them. The source states the theorem in a comment: "the final result is deterministic regardless of priority". Tier 3: the current and work-in-progress queues share one linked list.
- The reconciler against its host: `react-reconciler` is parameterized by a host configuration (about 185 exports in `forks/ReactFiberConfig.custom.js`: creating instances, appending children, committing updates, scheduling timeouts), which `react-dom` implements with the DOM. That interface is where the `@[extern]`-style models go, so a theorem about reconciliation holds for every renderer whose host functions meet the specification. Tier 3, with fibers linked in both directions and an alternate per fiber.

## Builds on

[Aeneas](../refs/aeneas.md) for proving properties of a mechanical functional model of real code. Verus, Creusot and Dafny for verification in the source language's own syntax. Refined TypeScript (Vekris, Cosman and Jhala, PLDI 2016) for refinement types on a TypeScript subset. JSCert (Bodin et al., POPL 2014) and KJS (Park, Stefănescu and Roşu, PLDI 2015) for mechanized JavaScript semantics. Lean's extensible syntax, which ProofWidgets already uses to embed JSX in Lean. The [content-addressed store](content-addressed-store.md), so that editing a `.ts` file rechecks only the proofs about declarations whose meaning changed.

## Open questions

- **What share of real TypeScript fits tiers 1 and 2?** Cheapest experiment: a classifier over the TypeScript compiler API, run on a few popular libraries, counting functions per tier and the most common reason for falling outside.
- **`number`.** JavaScript's only number type is binary64, so a faithful translation makes every arithmetic proof a floating-point proof. Alternatives: lemmas that make integer arithmetic below 2^53 behave exactly, or requiring integer code to use `bigint` or a branded integer type. Cheapest experiment: prove one property each of ten small real functions on numbers under both models.
- **Strings and the standard library.** JavaScript strings are UTF-16 code units, including lone surrogates; Lean's `String` is Unicode scalar values. Which parts of `String`, `Array`, `Map`, `Set` and `JSON` must be modelled, with lemmas, before typical code can be verified?
- **Structural typing.** TypeScript accepts an object with extra fields where fewer are expected. The frontend can generate a structure per type and insert conversions where width subtyping happens; does the translation stay readable for proofs?
- **Fidelity.** Proofs are about the Lean meaning; the code runs on a JavaScript engine. Differential testing, running the compiled Lean meaning and Node on the same random inputs, guards the translation. How much of the translation can instead be proved correct against a mechanized semantics?
- **DypeScript's syntax.** Can TypeScript's syntax take binders for dependent types, implicit arguments, universe levels and tactic blocks without ambiguity with existing TypeScript, so that the subset of DypeScript without proofs is exactly TypeScript?
