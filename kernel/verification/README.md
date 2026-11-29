# Kernel correctness proof

The goal is a machine-checked proof that leap-kernel is sound: every declaration it accepts is derivable in Lean's typing rules, and those rules are consistent. The kernel is written to fit the proof, not the other way round: the proof says what a kernel must check, and checks it shows to be unnecessary are removed from the kernel.

[PROOF-STATUS.md](PROOF-STATUS.md) describes an earlier attempt on the `kernel-proof` branch, which simulated the existing kernel against a set model and is paused. Nothing here builds on its Lean code.

## Layers

| Layer | What it is | Where |
| --- | --- | --- |
| Rules | Lean's idealised typing rules, as formalised by metalean, with nested inductive blocks | [`metalean/Metalean/{Syntax,Typing}`](metalean/Metalean) |
| Metatheory | definitional inversion, unique typing and subject reduction for the rules, proved for all of them; consistency through a set model, proved for environments without nested blocks | [`metalean/Metalean/{Metatheory,Semantics,SetSemantics}`](metalean/Metalean) |
| Lean kernel | a value-based kernel written in Lean against the contract the metatheory gives, each check carrying its obligation; it uses the Rust kernel's algorithms (evaluation by values, closures, reuse of results) without its memory representation | [`metalean/Metalean/Checker/Value`](metalean/Metalean/Checker/Value) |
| Refinement | the Aeneas extraction of the Rust kernel computes what the Lean kernel computes | not started |

The Lean kernel and the Rust kernel share one evaluation strategy, so that refinement relates two runs of the same computation.

## Designs

Paper proofs and designs are idea pages in [`ideas/`](../../ideas):

- [Metatheory of nested inductives](../../ideas/nested-inductive-metatheory.md): the extension of metalean's rules and domain model to nested inductive blocks, and what a kernel must establish about a nested declaration.
- [The calculus boundary](../../ideas/calculus-boundary.md): which Lean features are rules of the calculus and which the kernel translates away, with the core syntax changes that follow.
- [The kernel contract](../../ideas/kernel-contract.md): what each kernel operation must establish for a derivation to exist, the invariant on stored values and caches, the disciplines a kernel must enforce, and which checks they make removable.
- [A set model for nested inductive blocks](../../ideas/nested-inductive-consistency.md): consistency for nested blocks, the positivity and universe conditions it needs, and what a kernel's declaration checks establish towards them.
- [The entry-point contract](../../ideas/kernel-entry-points.md): the kernel's incremental interface as a state machine, the invariant and theorem over arbitrary call sequences, what each parallel check may read, the premises for results of other processes, and the changes to the Rust entry points the proof depends on.
- [Admission of inductive blocks and quotients](../../ideas/inductive-admission.md): the specification both kernels implement, step by step on the submitted terms, with the term each rule examines, what it supplies to the soundness argument, the real input that prevents a stricter rule, and what each kernel must change.
