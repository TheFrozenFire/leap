# TypeScript as a Lean frontend

## Goals

6 (verification beyond Lean), 3 (scaling Lean for software verification), 4 (tooling).

## Sketch

Importing a `.ts` module gives each of its functions as a clean, ordinary Lean function: `do` notation where the code is imperative, a pure function where it is pure. Theorems are stated and proved about that function with Lean's standard tools. The program stays ordinary TypeScript, type-checked by `tsc` and run by any JavaScript engine.

What ties the Lean function to the code is a compiler in the other direction. A compiler from a fragment of Lean to JavaScript, the lowering, is proved correct once. Importing a function checks that lowering its Lean function gives back the source, the round trip. So the translation from TypeScript to Lean, the lifter, needs no proof, and no proof is generated per program.

[`typescript/core`](../typescript/core) pilots this on binary search: the function, its syntax in the fragment, a lowering specification that reproduces the source's syntax tree, the statement of compiler correctness, and a correctness proof of the function.

### Why the compiler goes from Lean to JavaScript

- JavaScript is the target language, not the source. Proofs are only ever about programs the compiler emits, and a compiler that knows its types never emits code that reaches implicit conversions or prototype lookups on unknown objects. The correctness proof meets the well-behaved part of the JavaScript semantics.
- Lean's type system does the work a sound type system for TypeScript would have to do. TypeScript's annotations and type-checking options are hints for the lifter; the model depends on the project's tsconfig only through the options that change which JavaScript runs.
- Generics are Lean polymorphism and closures are Lean functions, lowered to JavaScript closures.
- The lifter is checked by the round trip, so it can be as clever as it likes, and a function written by hand or by a language model can stand in for its result.
- The same compiler is a backend for code written in Lean first (DypeScript, below).

### The imported function

```lean
def binarySearch (array : Array Int) (target : Int) : M Int := do
  let mut lo := 0
  let mut hi := length array - 1
  while lo ≤ hi do
    let mid := (← chk (lo + hi)) / 2
    let x := array[mid]?
    if x = some target then return mid
    if target < (← defined x) then hi := mid - 1 else lo := mid + 1
  return -1
```

Functions live in one monad `M` with four outcomes: a value, a thrown JavaScript error, `stuck`, and non-termination. The guarantee is one-directional: when the Lean function returns a value or throws, the JavaScript does the same; when it is stuck or does not terminate, nothing is claimed. The model is stuck wherever it does not describe the JavaScript faithfully, so it can be simpler than JavaScript:

- A `number` used as an index, counter or length is an `Int`; `chk` makes the model stuck when a result leaves the range JavaScript represents exactly. A `number` used as data is an exact binary64 value with total operations. The lifter chooses per variable.
- `T | undefined` is `Option T`, and reading an array is the pure `array[i]?`, as in JavaScript. `Option` is over types whose values are never `undefined`, so reading an array of optional elements gives the element type.
- `defined` takes an `Option T` to a `T`, is stuck on `none` and lowers to nothing: the model does not describe arithmetic and comparisons on `undefined`. The lifter puts it where an `Option T` is used as a `T`: at a `!`, and wherever `tsc` under its strictest settings reports a possibly `undefined` value.- A write outside an array is stuck, where JavaScript appends, leaves holes or sets an ordinary property; a second primitive that appends at the length lowers to the same assignment.
- Several primitives may lower to the same JavaScript and differ in where they are stuck. The lifter picks the simplest one the code needs; a wrong choice costs provability, not soundness.
- A user who wants a guarantee proves that the model returns a value under their preconditions, as one proves the absence of overflow and panics for Rust in [Aeneas](../refs/aeneas.md).

An array or record that the JavaScript updates in place is a value the Lean function takes and returns; the lowering emits the in-place update when the Lean term uses the value linearly, and rejects the term otherwise. Objects that are mutated while shared are state of the monad: a store that maps references to objects, where a reference is an opaque identity as JavaScript's own, created with its object and compared with `===` (see the open questions).

`while` in `M` is a least fixed point with an unfolding equation, through an instance for the type stock `while` elaborates to; Lean's own `while` is opaque to proofs. Recursive functions use structural or well-founded recursion or `partial_fixpoint`, which `M` supports.

### The fragment and the link

The fragment the compiler accepts is a datatype in Lean: typed syntax for values, tests and computations in `M`, with calls between the functions of a program. It mirrors the elaborated Lean term node by node, state tuples of loops and the encoding of early `return` included. Its meaning `denote` maps each node to the Lean term it stands for, so it holds no cleverness: it is the trusted reading of the syntax.

An imported function equals the meaning of its syntax by reflexivity, checked by the kernel alone: 80 ms for binary search. A recursive function is first rewritten with its unfolding equation. The syntax is read off the elaborated definition by a reifier, which is untrusted because the kernel checks its output.

### Lowering

The lowering specification is a Lean function from the fragment to the JavaScript syntax tree, in three steps:

- A direct translation into a small imperative language: numbered variables, pure expressions, `while`, `break`, `return`. Pairs, options and loop steps are split into separate variables, and each computation writes to a target (a return, an assignment, or the loop state).
- Clean-up passes on that language, run to a fixed point: constant folding of tests, removal of self-assignments, fusing a declaration with its first assignment, copy propagation, dead code removal, forwarding into `return`, turning the after-loop test of an early-return flag into `return` inside the loop, turning `while (true)` with a leading exit test into a loop condition, and flattening `else` after `return`.
- Emission of JavaScript, with names from hints. Hints choose among outputs that are correct for any hints: names, `const` or `let`, the form of a function declaration.

For binary search this gives the syntax tree `tsc`'s parser gives for the source, compared by equality. In general the round trip compares modulo a normalizer of syntactic choices that is itself proved to preserve meaning; when the two still differ, the lowered code is offered as a change to the source.

### Correctness and trust

Compiler correctness is one statement in plain Lean ([`TS/Correct.lean`](../typescript/core/TS/Correct.lean)). A relation, defined by recursion on the fragment's types, says when a JavaScript value implements a Lean value in a state of the [reference semantics](../typescript/semantics/README.md): an integer is its number, an array is a dense array object whose elements implement its elements. A compiled program implements a program when a call of an exported function, on arguments that implement the Lean arguments with no two of them the same array, terminates with what the Lean function returns, delivered as a return value or as the final content of an argument updated in place. The compiler is correct when every program it accepts is implemented by its output. A read outside an array and a call of a built-in method reach the prototypes, so the statement assumes a realm whose built-in prototypes are unmodified.

The proof has two parts. Each clean-up pass is an equivalence of programs of the imperative language, whose meaning is in `M`: Lean against Lean, without JavaScript. Only emission is proved against the JavaScript semantics.

The compiler that runs at import is part of [leap's Rust stack](rust-stack.md) and works natively on the elaborated term. It is verified as leap-kernel is: translated to Lean with Charon and the extended Aeneas, and proved to refine the specification.

Trusted: the kernel, the JavaScript semantics (validated against test262, Node and fuzzing), the statement of correctness with `denote`, and the TypeScript parser. Not trusted: the lifter, the reifier and the hints.

APIs outside the program (web APIs, Node, the parts of the standard library not modelled) are externs with a Lean model, in the stack's extern table: proofs reason about the model, and code parameterized by such an interface is verified for every implementation that meets it.

### Proving

Proofs are about the imported function and use `Std.Do`: Hoare triples, `mvcgen`, a specification per primitive of `M`, and a rule for `while` with an invariant and a decreasing measure, which gives termination with a value. For binary search the theorem reads:

```lean
theorem binarySearch_correct (array : Array Int) (target : Int) (hsize : 2 * array.size ≤ maxSafe) :
    ∃ r, binarySearch array target = pure r ∧
      (0 ≤ r → array[r.toNat]? = some target) ∧ (Sorted array → r = -1 → target ∉ array)
```

Its proof is 22 lines on a 65-line library and checks in 1.5 s. What the library still has to provide, from this proof: verification conditions whose variables carry the TypeScript names instead of projections of the loop state; a loop rule that treats an early `return` as returning, so invariants do not mention the encoding; specifications whose side conditions become separate goals; and data-structure predicates (sortedness, permutations, heap order) with lemmas registered for the automation.

### In the stack

The frontend is Rust: a TypeScript parser (oxc and swc exist), the lifter, the lowering compiler and the round-trip check, at declaration granularity on the [content-addressed store](content-addressed-store.md), so editing a `.ts` file rechecks only the proofs about functions whose Lean function changed. The lifter is deterministic, so the Lean function of an imported function is derived from the source and not stored. Where its result does not round-trip, or is not the function one wants to prove about, a Lean function written by hand or by a language model is stored next to the TypeScript and takes its place; the round trip checks it the same way.

### DypeScript (`.ds`)

A TypeScript-like syntax for all of Lean: dependent types, propositions and proofs, type classes, inductive types and tactics, with runtime code and theorems in one file. Its runtime code is in the fragment, and the lowering is its backend: erasing propositions, proofs and type-level computation yields TypeScript, which runs on the usual JavaScript toolchain. `.ds` modules import `.ts` modules.

### Alternatives considered

- Per-program link proofs: translate TypeScript into a model shaped by the translation and generate, for each program, a proof against the JavaScript semantics. Built far enough to verify heaps, Dijkstra's algorithm and quick sort end to end, it reached 27 of 1,107 functions of three real libraries. Every kind of value added clauses to one representation relation that all other features' lemmas had to respect, proofs about the models re-ran symbolic execution per obligation (two minutes for a two-function file), and the models were not functions a Lean user would write.
- A sound type system for a TypeScript subset, proved against the JavaScript semantics: needed only when JavaScript is the source language.
- A program logic with a heap directly over the JavaScript semantics: handles aliasing, but every proof then works on JavaScript objects instead of Lean values. It remains the model for the shared-state tier, at the level of the fragment.
- A trusted translation, as Aeneas is for Rust: the least work, and no machine-checked link between the Lean function and the code.

## Builds on

[Aeneas](../refs/aeneas.md) for functional models of imperative code in a result monad, and its extension here for verifying the Rust compiler as the [kernel](../kernel/README.md) is verified. CompCert and CakeML for compilers proved correct pass by pass. Proof by reflection, for an untrusted reifier with a kernel-checked equation. Lean's `Std.Do` for verification conditions of monadic programs. JSCert (Bodin et al., POPL 2014), KJS (Park, Stefănescu and Roşu, PLDI 2015) and ESMeta for mechanized JavaScript semantics, and test262 to validate ours. JaVerT and Gillian (Gardner et al.) for separation logic over JavaScript. [The Rust stack](rust-stack.md), whose elaborator, extern table and verified backend this joins.

## Open questions

- **How much real code fits values and linearly used arrays and records?** Cheapest experiment: a classifier over the survey corpora ([`typescript/survey`](../typescript/survey/README.md)) that counts functions whose mutable objects are never aliased, and the most common reason for the rest.
- **Shared mutable state.** A store in `M` with typed references, the implements relation extended to stores, and proofs in separation style over Lean values. Shared state whose cells are known statically (a module-level variable, a variable captured by closures) can be a named component of the state without references. Which discipline keeps most functions out of this tier, and how do functions of both tiers call each other? Effect-style runtimes and class-heavy code depend on it.
- **Recursion in the statement.** Correctness gives a program meaning through call depth; a Lean function defined by `partial_fixpoint` must be linked to it through its fixed-point induction, which needs `denote` monotone in the function environment. Cheapest experiment: merge sort.
- **Checked arithmetic.** `(← chk (lo + hi)) / 2` is the price of soundness for integers. Can the elaborator insert the checks and the display hide them, with range conditions that follow from array bounds discharged automatically? Division is only faithful for positive literal divisors.
- **Polymorphism and closures in the fragment.** The implements relation at type variables and function types, and whether numbers as data are better lifted to an abstract ordered type where the code only compares them.
- **Round-trip fidelity.** How much of the source's syntactic variety do hints and the normalizer need to cover before most functions of the survey round-trip without a change to the source?
- **The early-return pass.** It is the hardest clean-up and exists only because `do` encodes `return` in the loop state. Since the stack elaborates `do` natively, can it annotate the term so that lowering reads the structure instead of recovering it?
- **Reading elaborated terms.** The fragment mirrors what `do` elaboration produces. How stable is that across Lean versions, and which definitions does the reifier meet in idiomatic code that the fragment should not grow to cover?
- **The Rust compiler's proof.** The specification works on the fragment as data and the Rust code on the stack's terms; the refinement needs a reading of stored terms as the kernel proof has. How much of that proof's machinery carries over?
- **Exceptions, promises and generators.** `throw` is an outcome of `M`; `try`/`catch`, `async` functions and generators need their own models and lowering.
- **Strings and the standard library.** Which parts of `String`, `Array`, `Map`, `Set` and `JSON` need Lean models and implements lemmas before typical code imports?
- **The lifter.** For which share of functions do its rules give the function one would write by hand, and what does it need to see (types from `tsc`, usage of each variable) to choose integers, immutability and ownership well? Proofs depend on the shape of its output, so a change to the lifter can break them.
- **DypeScript's syntax.** Can TypeScript's syntax take binders for dependent types, implicit arguments, universe levels and tactic blocks without ambiguity, so that DypeScript without proofs is exactly TypeScript?
