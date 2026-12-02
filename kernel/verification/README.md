# Kernel correctness proof

The goal is a machine-checked theorem about the Rust code of leap-kernel as leap calls it: every safe declaration it accepts through its entry points is derivable in Lean's typing rules, relative to explicitly stated premises for what the process did not check itself (imports, snapshots). Separately, those rules are consistent. The kernel is written to fit the proof, not the other way round: the proof says what a kernel must check, and checks it shows to be unnecessary are removed from the kernel.

[PROOF-STATUS.md](PROOF-STATUS.md) describes an earlier attempt on the `kernel-proof` branch, which simulated the existing kernel against a set model and is paused. Nothing here builds on its Lean code.

## Layers

| Layer | What it is | Where |
| --- | --- | --- |
| Rules | Lean's idealised typing rules, as formalised by metalean, with nested inductive blocks | [`metalean/Metalean/{Syntax,Typing}`](metalean/Metalean) |
| Metatheory | definitional inversion, unique typing and subject reduction for the rules, proved for all of them; consistency and relative model soundness through a set model, proved for extensions of a modeled classical base (`propext`, `Quot.sound`, `Classical.choice` recognized up to definitional equality, plus `Nat ≃ ℕ` transfer) whose inductive blocks satisfy `SetSupported`, covering non-nested blocks and nested blocks at both positive universe levels and `Prop`/level 0 (`NestedSupported₀`); connecting real environments that contain `sorryAx` via a theorem's dependency closure awaits the Rust refinement and footprint theorem | [`metalean/Metalean/{Metatheory,Semantics,SetSemantics}`](metalean/Metalean) |
| Lean kernel | a value-based kernel written in Lean against the contract the metatheory gives, each check carrying its obligation, and proved sound; it uses the Rust kernel's algorithms (evaluation by values, closures, reuse of results) without its memory representation, and shows that the contract suffices | [`metalean/Metalean/Checker/Value`](metalean/Metalean/Checker/Value) |
| Refinement | the Aeneas extraction of the Rust kernel, at leap's entry points: each extracted function of the evaluator and checker gets a postcondition stated in the rules (a successful check constructs a typing of the submitted syntax), operations with a total reference function are proved equal to it, and the call shell is simulated on a journal of its events | [blueprint](../../ideas/kernel-soundness/kernel-refinement.md) |

The Lean kernel is a proof device, not a checker to run: it needs no speed and no input format of its own. It follows the Rust kernel's evaluation strategy, so its contract and its lemmas about values have the shape the postconditions of the Rust functions need. The Rust kernel is not proved to simulate it: the two may choose different reductions, and the Rust kernel's caches have no counterpart in it. Its reader for lean4export files (`Raw.lean`, `RawSound.lean`, `Admission.lean`) served to test the admission rules against real declarations and is not part of the goal.

## Designs

Paper proofs and designs are idea pages in [`ideas/kernel-soundness/`](../../ideas/kernel-soundness):

- [Metatheory of nested inductives](../../ideas/kernel-soundness/nested-inductive-metatheory.md): the extension of metalean's rules and domain model to nested inductive blocks, and what a kernel must establish about a nested declaration.
- [The calculus boundary](../../ideas/kernel-soundness/calculus-boundary.md): which Lean features are rules of the calculus and which the kernel translates away, with the core syntax changes that follow.
- [The kernel contract](../../ideas/kernel-soundness/kernel-contract.md): what each kernel operation must establish for a derivation to exist, the invariant on stored values and caches, the disciplines a kernel must enforce, and which checks they make removable.
- [A set model for nested inductive blocks](../../ideas/kernel-soundness/nested-inductive-consistency.md): consistency for nested blocks, the positivity and universe conditions it needs, and what a kernel's declaration checks establish towards them.
- [The entry-point contract](../../ideas/kernel-soundness/kernel-entry-points.md): the kernel's incremental interface as a state machine, the invariant and theorem over arbitrary call sequences, what each parallel check may read, the premises for results of other processes, and the changes to the Rust entry points the proof depends on.
- [Admission of inductive blocks and quotients](../../ideas/kernel-soundness/inductive-admission.md): the specification both kernels implement, step by step on the submitted terms, with the term each rule examines, what it supplies to the soundness argument, the real input that prevents a stricter rule, and what each kernel must change.
- [The end statement](../../ideas/kernel-soundness/kernel-end-statement.md): the theorem to be proved about the Rust kernel at leap's entry points, as definitions and one proposition: which executions and returns count, how a Rust term and declaration are read as terms of the calculus, the premises by kind, the four milestones as growing call alphabets, and the consistency corollary.
- [The refinement blueprint](../../ideas/kernel-soundness/kernel-refinement.md): the route from the extracted Rust entry points to the end statement: exact decoding of storage, typed postconditions for single executions of the evaluator and checker, certificates for the installed inductive and native operations, settlement of worker certificates in predecessor order; with the cache obligations, six evaluator lemmas, the extraction trust boundary, the size estimate by work package, the two steps of the first slice and the observations that trigger a change of route.
