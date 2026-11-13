# TypeScript as a Lean frontend

## Goals

6 (verification beyond Lean), 3 (scaling Lean for software verification), 4 (tooling).

## Sketch

Importing a `.ts` module gives each of its functions as a clean, ordinary Lean function: `do` notation where the code is imperative, a pure function where it is pure. Theorems are stated and proved about that function with Lean's standard tools. The program stays ordinary TypeScript, type-checked by `tsc` and run by any JavaScript engine.

What ties the Lean function to the code is a compiler in the other direction:

- The lifter translates a TypeScript function to a Lean function. It needs no proof.
- The lowering compiles a Lean function back to JavaScript. It handles the part of Lean that imported functions are written in, the supported subset (integers, arrays, records, `if`, loops, calls), and is proved correct once.
- The round trip checks, at each import, that lowering the Lean function gives back the source.

So no proof is generated per program.

[`typescript/core`](../typescript/core) pilots this on binary search: the function, a first version of the lowering that reproduces the source exactly, the statement of what it means for the lowering to be correct, and a correctness proof of the function.

### Why the compiler goes from Lean to JavaScript

- JavaScript is the target language, not the source. Proofs are only ever about programs the compiler emits, and a compiler that knows its types never emits code that relies on JavaScript's implicit conversions or on properties of unknown objects. The correctness proof only meets the well-behaved part of JavaScript.
- Lean's type system does the work that a type system for TypeScript with a soundness proof would have to do. TypeScript's annotations and type-checking options are hints for the lifter; the model depends on the project's tsconfig only through the options that change which JavaScript runs.
- Generics are Lean's polymorphic functions and closures are Lean functions, lowered to JavaScript closures.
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

Functions live in one monad `M` with four outcomes: a value, a thrown JavaScript error, `stuck`, and running forever. The guarantee goes one way: when the Lean function returns a value or throws, the JavaScript does the same; when it is stuck or runs forever, nothing is claimed. The model is stuck wherever it does not describe what JavaScript does, so it can be simpler than JavaScript:

- A `number` used as an index, counter or length is an `Int`; `chk` makes the model stuck when a result leaves the range JavaScript represents exactly. A `number` used as data is a 64-bit float with JavaScript's operations. The lifter chooses per variable.
- `T | undefined` is `Option T`, and reading an array is the pure `array[i]?`, as in JavaScript. JavaScript has one `undefined`, so there is no optional of an optional, and reading an array of optional elements gives the element type.
- `defined` takes an `Option T` to a `T`, is stuck on `none` and produces no JavaScript: the model does not describe arithmetic and comparisons on `undefined`. The lifter puts it where an `Option T` is used as a `T`: at a `!`, and wherever `tsc` under its strictest settings reports a possibly `undefined` value.
- A write outside an array is stuck, where JavaScript appends, leaves holes or sets an ordinary property; a second operation that appends at the length lowers to the same assignment.
- Several operations may lower to the same JavaScript and differ in where they are stuck. The lifter picks the simplest one the code needs; a wrong choice can make a true property unprovable and never makes a false one provable.
- A user who wants a guarantee proves that the model returns a value under their preconditions, as one proves the absence of overflow and panics for Rust in [Aeneas](../refs/aeneas.md).

An array or record that the JavaScript updates in place is a value the Lean function takes and returns. The lowering emits the in-place update when the function never uses the old value after the update, and rejects the function otherwise. Objects that are mutated while shared are state of the monad: a store that maps references to objects, where a reference is an opaque identity as JavaScript's own, created with its object and compared with `===` (see the open questions).

The Lean function says `while` as usual, and `M` gives it a meaning that comes with an equation for unfolding one iteration; Lean's own `while` cannot be reasoned about. Recursive functions are ordinary recursive Lean functions, with `partial_fixpoint` for those that may run forever.

### The supported subset as data

The correctness theorem has to speak about every Lean function the compiler accepts, and a theorem cannot range over Lean source code. So the supported subset is a datatype in Lean: syntax trees with one constructor per supported construct (an addition, an array read, an `if`, a loop, a call of another function of the program). A function `denote` gives a tree its meaning, the ordinary Lean function it stands for. `denote` holds no cleverness: each constructor maps to the Lean construct of the same name.

Every imported function gets its tree, and the kernel checks that `denote` of the tree is the function. The two are the same after unfolding definitions, so this needs no proof: 80 ms for binary search. For a recursive function the check goes through the equation that unfolds it once. The tree has the shape of the function after Lean has expanded `do` notation, including how Lean packs a loop's variables into a tuple and turns an early `return` into a flag. The tool that computes the tree from the definition is not trusted, because the kernel checks its result.

### Lowering

The lowering is specified as a Lean function from these trees to JavaScript syntax trees, in three steps:

- A direct translation into a small imperative language: numbered variables, expressions without side effects, `while`, `break`, `return`. Pairs, optional values and loop results are split into separate variables, and each computation is told where its result goes (a return, an assignment, or the loop's variables).
- Clean-up passes on that language, repeated until nothing changes: evaluating tests on constants, removing `x = x`, merging a declaration with its first assignment, replacing a variable that is a copy of another, removing unused code, moving a value into the `return` that returns it, turning the early-return flag tested after a loop back into a `return` inside the loop, turning `while (true)` with a leading exit test into a loop condition, and dropping `else` after `return`.
- Output of JavaScript. What the Lean function does not determine comes from hints: variable names, `const` or `let`, the form of a function declaration. The output is correct whatever the hints say.

For binary search this gives exactly the syntax tree that `tsc`'s parser gives for the source. In general both sides are first brought to one form for choices that do not change meaning, such as braces around a single statement, by a step that is itself proved to preserve meaning. When the two still differ, the lowered code is offered as a change to the source.

### Correctness and trust

What it means for the lowering to be correct is one statement in plain Lean ([`TS/Correct.lean`](../typescript/core/TS/Correct.lean)). It builds on a relation that says when a JavaScript value implements a Lean value, in a state of the [reference semantics](../typescript/semantics/README.md): a number implements the integer it equals, and an array object without holes implements a Lean array when its elements implement that array's elements. A compiled program is correct when calling an exported function, on arguments that implement the Lean arguments with no two of them the same array, finishes with what the Lean function returns, as a return value or as the final content of an argument updated in place. The compiler is correct when this holds for every program it accepts. A read outside an array and a call of a built-in method look at the built-in prototypes (`Array.prototype`, `Object.prototype`), so the statement assumes that nobody has modified them.

The proof has two parts. Each clean-up pass is proved to preserve the meaning of programs of the imperative language. That meaning is a Lean function in `M`, so these proofs compare Lean with Lean and never mention JavaScript. Only the output step is proved against the JavaScript semantics.

The compiler that runs at import is part of [leap's Rust stack](rust-stack.md) and works directly on the stack's terms. It is verified as leap-kernel is: translated to Lean with Charon and the extended Aeneas, and proved to compute what the Lean specification computes.

Trusted: the kernel, the JavaScript semantics (validated against test262, Node and fuzzing), the statement of correctness together with `denote`, and the TypeScript parser. Not trusted: the lifter, the tool that computes syntax trees, and the hints.

APIs outside the program (web APIs, Node, the parts of the standard library not modelled) are declared with a Lean model, in the stack's table of external functions: proofs reason about the model, and code that takes such an interface as a parameter is verified for every implementation that meets the model.

### Proving

Proofs are about the imported function and use Lean's `Std.Do` library: statements of the form "if P holds before, the function returns a value and Q holds after", the tactic `mvcgen` that walks through the function and leaves the facts that need a real argument, a lemma of that form for each operation of `M`, and a rule for `while` that takes an invariant and a quantity that decreases with each iteration, which shows that the loop finishes with a value. For binary search the theorem reads:

```lean
theorem binarySearch_correct (array : Array Int) (target : Int) (hsize : 2 * array.size ≤ maxSafe) :
    ∃ r, binarySearch array target = pure r ∧
      (0 ≤ r → array[r.toNat]? = some target) ∧ (Sorted array → r = -1 → target ∉ array)
```

Its proof is 22 lines on a 65-line library and checks in 1.5 s. What the library still has to provide, from this proof: goals whose variables carry the TypeScript names instead of positions in the loop's tuple; a loop rule that treats an early `return` as returning, so invariants do not mention the flag; lemmas whose preconditions come out as separate goals; and predicates on data structures (sortedness, permutations, the order in a binary heap) with lemmas registered for the automation.

### In the stack

The frontend is Rust: a TypeScript parser (oxc and swc exist), the lifter, the lowering compiler and the round-trip check, working one declaration at a time on the [content-addressed store](content-addressed-store.md), so editing a `.ts` file rechecks only the proofs about functions whose Lean function changed. The lifter is deterministic, so the Lean function of an imported function is derived from the source and not stored. Where its result does not round-trip, or is not the function one wants to prove about, a Lean function written by hand or by a language model is stored next to the TypeScript and takes its place; the round trip checks it the same way.

### DypeScript (`.ds`)

A TypeScript-like syntax for all of Lean: dependent types, propositions and proofs, type classes, inductive types and tactics, with runtime code and theorems in one file. Its runtime code is in the supported subset, and the lowering is its backend: erasing propositions, proofs and type-level computation yields TypeScript, which runs on the usual JavaScript toolchain. `.ds` modules import `.ts` modules.

### Alternatives considered

- A proof per program: translate TypeScript into a Lean model whose shape the translation dictates, and generate, for each program, a proof that the model matches the JavaScript semantics. Built far enough to verify binary heaps, Dijkstra's algorithm and quick sort end to end, it reached 27 of 1,107 functions of three real libraries. Every kind of value added cases to one relation between model values and JavaScript values, which the lemmas of every other feature had to respect; proofs about the models re-ran the program step by step for every goal (two minutes for a two-function file); and the models were not functions a Lean user would write.
- A type system for a TypeScript subset with a soundness proof against the JavaScript semantics: needed only when JavaScript is the source language.
- A logic for reasoning about JavaScript objects in memory, directly on the JavaScript semantics (separation logic, as in JaVerT): handles shared objects, but every proof then works on JavaScript objects instead of Lean values. Its ideas remain useful for shared mutable state, applied to Lean values.
- A trusted translation, as Aeneas is for Rust: the least work, and no machine-checked link between the Lean function and the code.

## Builds on

[Aeneas](../refs/aeneas.md) for functional models of imperative code, and its extension here for verifying the Rust compiler as the [kernel](../kernel/README.md) is verified. CompCert and CakeML for compilers proved correct pass by pass. Proof by reflection, the technique of representing terms as data and letting the kernel check that the data matches the term. Lean's `Std.Do` for proofs about monadic programs. JSCert (Bodin et al., POPL 2014), KJS (Park, Stefănescu and Roşu, PLDI 2015) and ESMeta for formal JavaScript semantics, and test262 to validate ours. JaVerT and Gillian (Gardner et al.) for separation logic over JavaScript. [The Rust stack](rust-stack.md), whose elaborator, table of external functions and verified backend this joins.

## Open questions

- **How much real code never shares a mutable object?** Cheapest experiment: a classifier over the survey corpora ([`typescript/survey`](../typescript/survey/README.md)) that counts functions whose mutable objects are only ever reachable through one name, and the most common reason for the rest.
- **Shared mutable state.** A store in `M` with typed references, the implements relation extended to stores, and proofs that say which objects a function touches, so that all others are known to be unchanged. Shared state whose cells are known in advance (a module-level variable, a variable captured by closures) can be a named field of the state without references. Which rules keep most functions free of the store, and how do functions with and without it call each other? Effect-style runtimes and class-heavy code depend on it.
- **Recursion in the correctness statement.** The statement gives a program of functions that call each other its meaning by bounding how deep calls nest. A Lean function defined with `partial_fixpoint` is defined another way, and tying the two together needs the induction principle `partial_fixpoint` provides and a proof that `denote` fits it. Cheapest experiment: merge sort.
- **Checked arithmetic.** `(← chk (lo + hi)) / 2` is the price of modelling integers exactly. Can the elaborator insert the checks and the display hide them, with the range conditions that follow from array bounds proved automatically? Division is only modelled exactly for positive constant divisors.
- **Generic functions and closures in the supported subset.** What implementing means for a value of a type parameter and for a function, and whether numbers as data are better lifted to an abstract ordered type where the code only compares them.
- **How often the round trip matches.** How much of the source's syntactic variety do the hints and the comparison need to cover before most functions of the survey round-trip without a change to the source?
- **The early-return pass.** It is the hardest clean-up and exists only because `do` notation turns `return` into a flag in the loop's variables. Since the stack expands `do` notation itself, can it annotate the result so that lowering reads the structure instead of recovering it?
- **Reading expanded `do` notation.** The syntax trees mirror what Lean expands `do` notation into. How stable is that across Lean versions, and which library definitions show up in idiomatic code that the supported subset should not grow to cover?
- **The Rust compiler's proof.** The specification works on syntax trees as Lean data and the Rust code on the stack's terms; the proof needs a way to read stored terms as trees, as the kernel proof has. How much of that proof's machinery carries over?
- **Exceptions, promises and generators.** `throw` is an outcome of `M`; `try`/`catch`, `async` functions and generators need their own models and lowering.
- **Strings and the standard library.** Which parts of `String`, `Array`, `Map`, `Set` and `JSON` need Lean models, with lemmas about what implements them, before typical code imports?
- **The lifter.** For which share of functions do its rules give the function one would write by hand, and what does it need to see (types from `tsc`, usage of each variable) to choose integers, immutability and ownership well? Proofs depend on the shape of its output, so a change to the lifter can break them.
- **DypeScript's syntax.** Can TypeScript's syntax take notation for dependent types, implicit arguments, universe levels and tactic blocks without ambiguity, so that DypeScript without proofs is exactly TypeScript?
