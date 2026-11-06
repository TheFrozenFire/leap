# TypeScript as a Lean frontend

## Goals

6 (verification beyond Lean), 3 (scaling Lean for software verification), 4 (tooling).

## Sketch

Give a subset of TypeScript a meaning in Lean's type theory, and let leap's checker stack accept `.ts` files as modules. A program stays ordinary TypeScript, type-checked by `tsc` and run by any JavaScript engine. A Lean file next to it imports the `.ts` module and states and proves theorems about its functions by name. The proofs live next to the code; there is no generated Lean source to keep in sync, and the TypeScript is not rewritten for verification, as it is for tools that extract one language into another, such as [Aeneas](../refs/aeneas.md).

**Architecture.** Two layers in Lean, joined by proofs, and a frontend that only produces syntax:

- **Reference semantics: a deep embedding of JavaScript.** The runtime meaning of TypeScript is JavaScript's, since TypeScript's types are erased before execution. A JavaScript AST for the supported subset is a Lean inductive type, with a semantics written in Lean: values, environments, control flow, exceptions, a binary64 number model with rounding, a heap of objects and arrays, and specifications of the APIs the program calls. This is what the code means, and what the trusted base consists of, with the parser.
- **Shallow models for proofs.** Each function also becomes an ordinary Lean function, the form proofs work well with (functional induction, `simp`, `grind`); [the prototype](../protos/typescript-frontend/README.md) generates only this layer.
- **The link.** For each program, the frontend emits a proof that the shallow model agrees with the reference semantics, and a program whose proof fails is rejected; a general theorem for the subset can later replace the per-program proofs. Facts the shallow model relies on, such as a counter being an exact integer below 2^53 (from JavaScript's bound of 2^32 − 1 on array lengths and the loop condition), are proof obligations, not assumptions.
- **The frontend** parses `.ts` files into the AST and generates the shallow models and link proofs. It belongs to leap's Rust stack (existing Rust TypeScript parsers include oxc and swc); the AST format is the contract between it and the Lean side, so the two are built independently, with the prototype's translator standing in until the Rust frontend exists.

TypeScript's own type annotations become a separate typing layer: a sound type system for the subset, proved sound against the reference semantics. The shallow models map types as follows:

- Object types become structures; discriminated unions become inductive types with one constructor per literal discriminant.
- Literal types outside discriminants become subtypes.
- Control-flow narrowing becomes `if h : …` and `match`, which carry the narrowing fact as a hypothesis.
- Generics become type parameters; conditional and mapped types, where needed, are functions computing types.
- `boolean` becomes `Bool`, `bigint` becomes `Int`, `string` becomes a model of UTF-16 code-unit strings, and `number` becomes IEEE 754 binary64 (see the open questions).

TypeScript's own type system is deliberately unsound (`any`, `as`, bivariant method parameters) and is structural, with subtyping, where Lean is nominal without subtyping. So the frontend does not reuse TypeScript's types as Lean types: it elaborates the subset with its own sound typing and rejects code outside it with a precise reason. Goals and terms can be displayed in TypeScript syntax through delaborators, so a user reasons about code that looks like the source.

**Difficulty grows with the subset:**

1. Pure functions over immutable data: `const`, arrow functions, recursion, read-only records and arrays, discriminated unions, `switch`, generics. A direct translation.
2. Local mutation and control flow: mutable locals, loops, early exits, `try`/`catch`. Assignments rebind variables, and each loop becomes a recursive helper over the variables it reads and assigns, with a termination measure derived from its condition; Lean's own `while` is opaque to proofs. Loops without such a measure need `partial_fixpoint` or invariant-based proof rules.
3. Shared mutable objects: aliasing, classes with mutable fields, closures that capture mutable variables. These need a heap model and separation-logic reasoning. Aeneas avoids a heap for Rust because ownership rules out aliasing; JavaScript has no such discipline, so the frontend either restricts objects to value semantics (never mutated while shared, checked by the frontend) or adopts a heap monad.
4. Out of scope: `any`, `as`, `eval`, prototype manipulation, effectful getters, `==`. Promises could later map to a task monad.

**DypeScript (`.ds`)**, the second stage: a TypeScript-like syntax for all of Lean, adding dependent types, propositions and proofs, type classes, inductive types and tactics, with runtime code and theorems interleaved in one file as in Lean. `.ds` modules import `.ts` modules of the subset. DypeScript relates to TypeScript as TypeScript relates to JavaScript: erasing propositions, proofs and type-level computation yields TypeScript of the subset, which runs on the usual JavaScript toolchain. Lean's compiler already erases propositions, so runtime code cannot depend on proofs. A first DypeScript can be a syntax category with macros in stock Lean, expanding into Lean terms.

**APIs outside the program** (web APIs, Node, the JavaScript standard library) are modelled the way Lean treats `@[extern]` functions: each gets a Lean model, a reference implementation or a specification, that proofs reason about, while the real implementation runs. Code parameterized by such an interface is verified for every implementation that meets the specification.

## Builds on

[Aeneas](../refs/aeneas.md) for proving properties of a mechanical functional model of real code. Verus, Creusot and Dafny for verification in the source language's own syntax. Refined TypeScript (Vekris, Cosman and Jhala, PLDI 2016) for refinement types on a TypeScript subset. JSCert (Bodin et al., POPL 2014) and KJS (Park, Stefănescu and Roşu, PLDI 2015) for mechanized JavaScript semantics; ESMeta (KAIST), which mechanizes the ECMA-262 specification's algorithms, as a route to generating the reference semantics from the specification, as [Sail](../refs/sail.md) does for instruction sets; test262, the ECMAScript conformance suite, to test the reference semantics. Lean's extensible syntax, which ProofWidgets already uses to embed JSX in Lean. The [content-addressed store](content-addressed-store.md), so that editing a `.ts` file rechecks only the proofs about declarations whose meaning changed.

## Open questions

- **What share of real TypeScript fits tiers 1 and 2?** Cheapest experiment: a classifier over the TypeScript compiler API, run on a few popular libraries, counting functions per tier and the most common reason for falling outside.
- **`number`.** JavaScript's only number type is binary64, so a faithful translation makes every arithmetic proof a floating-point proof. Alternatives: lemmas that make integer arithmetic below 2^53 behave exactly, or requiring integer code to use `bigint` or a branded integer type. Cheapest experiment: prove one property each of ten small real functions on numbers under both models.
- **Strings and the standard library.** JavaScript strings are UTF-16 code units, including lone surrogates; Lean's `String` is Unicode scalar values. Which parts of `String`, `Array`, `Map`, `Set` and `JSON` must be modelled, with lemmas, before typical code can be verified?
- **Structural typing.** TypeScript accepts an object with extra fields where fewer are expected. The frontend can generate a structure per type and insert conversions where width subtyping happens; does the translation stay readable for proofs?
- **Fidelity of the reference semantics.** Proofs are about the Lean semantics; the code runs on a JavaScript engine. Which part of test262 does the subset cover, and does the Lean interpreter pass it? Can the semantics be generated from the specification (ESMeta) rather than written by hand?
- **The first link proofs.** Cheapest experiment: the reference semantics for exactly the prototype's subset, and per-program proofs that the prototype's two sorts agree with it, before the semantics grows.
- **DypeScript's syntax.** Can TypeScript's syntax take binders for dependent types, implicit arguments, universe levels and tactic blocks without ambiguity with existing TypeScript, so that the subset of DypeScript without proofs is exactly TypeScript?
