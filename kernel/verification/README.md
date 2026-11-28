# Kernel correctness proof

The goal is a machine-checked proof that leap-kernel is sound: every declaration it accepts is derivable in Lean's typing rules, and those rules are consistent. The kernel is written to fit the proof, not the other way round: the proof says what a kernel must check, and checks it shows to be unnecessary are removed from the kernel.

[PROOF-STATUS.md](PROOF-STATUS.md) describes an earlier attempt on the `kernel-proof` branch, which simulated the existing kernel against a set model and is paused. Nothing here builds on its Lean code.

## Layers

| Layer | What it is | Where |
| --- | --- | --- |
| Rules | Lean's idealised typing rules, as formalised by metalean, with nested inductive blocks | [`metalean/Metalean/{Syntax,Typing}`](metalean/Metalean) |
| Metatheory | definitional inversion, unique typing and subject reduction for the rules, proved for all of them; consistency through a set model, proved for environments without nested blocks | [`metalean/Metalean/{Metatheory,Semantics,SetSemantics}`](metalean/Metalean) |
| Lean kernel | a kernel written in Lean against the contract the metatheory gives, each check carrying its obligation; it uses the Rust kernel's algorithms (evaluation by values, closures, reuse of results) without its memory representation | not started |
| Refinement | the Aeneas extraction of the Rust kernel computes what the Lean kernel computes | not started |

The Lean kernel and the Rust kernel share one evaluation strategy, so that refinement relates two runs of the same computation.

## Designs

Paper proofs and designs are idea pages in [`ideas/`](../../ideas):

- [Metatheory of nested inductives](../../ideas/nested-inductive-metatheory.md): the extension of metalean's rules and domain model to nested inductive blocks, and what a kernel must establish about a nested declaration.
- [The calculus boundary](../../ideas/calculus-boundary.md): which Lean features are rules of the calculus and which the kernel translates away, with the core syntax changes that follow.
- [The kernel contract](../../ideas/kernel-contract.md): what each kernel operation must establish for a derivation to exist, the invariant on stored values and caches, the disciplines a kernel must enforce, and which checks they make removable.
- [A set model for nested inductive blocks](../../ideas/nested-inductive-consistency.md): consistency for nested blocks, the positivity and universe conditions it needs, and what a kernel's declaration checks establish towards them.

## Changes to the Rust kernel

Every change under `kernel/` is decided by the proof's coordinator before it lands, in place of a general soundness review. The question is whether the change is compatible with the soundness argument: the operation obligations, the invariant on stored values and caches, and the disciplines of [the kernel contract](../../ideas/kernel-contract.md), with [the calculus boundary](../../ideas/calculus-boundary.md) for features translated by the kernel and the admission conditions of the two nested-inductive pages for declarations. A change is accepted when it keeps them, or when the argument and the Lean kernel can be adapted to cover it; then the adaptation is part of the change's cost and is scheduled with it. A change that needs a premise the argument cannot supply is declined, with the premise named.

A request names the branch and its commits, what the change does, which kernel operations and caches it touches, and why the author believes each affected obligation still holds. Changes that cannot affect what the kernel accepts (diagnostics, the export reader's error messages, benchmarks, tests) say so and are accepted on that basis once confirmed.

## Working rules

- The metalean copy here is the development: change it in place. Its `README.md` and licence stay.
- All builds run on the worker's Boat VM, never on the host.
- `main` always builds the whole library with no `sorry` and no axioms beyond metalean's own (Lean's three, the inaccessible-cardinal axiom for consistency, and the two `bv_decide` axioms of its checker). Where a later layer does not yet cover a new feature, restrict it with an explicit hypothesis, not a hole.
- Push to `main` when the build is green: merge `origin/main`, never rebase. The landing script `bench/remote/land` is for the Rust and elaborator code and is not used for changes confined to this directory. Unfinished work is pushed to the branch `kernel-metatheory`.
- Progress is a headline theorem that holds for more of Lean, proved from fewer hypotheses. Lines of proof, lemma counts and intermediate interfaces are not progress. Do not introduce structures of proposition-valued hypotheses to hand obligations between parts of the proof.
- When a statement turns out false or a paper proof is wrong, fix the mathematics first and update the idea page; do not work around it case by case.
- Prefer short proofs with high automation. Delete what the headline theorems cannot reach.
- No status reports, certificates or progress logs in the repository. Docs describe what is, not how it got there.
