# A Lean stack in Rust

## Goals

1 (fast building and checking), 2 (zk), 4 (tooling), 5 (formal theory of Lean).

## Sketch

A new elaborator for Lean's surface language, written in Rust around one engine that it shares with [leap-kernel](../kernel/README.md). Time-critical work runs natively in the engine; metaprogramming stays in Lean, as a slower path that calls into the engine.

### Why a new elaborator

Swapping Lean's C++ layer (runtime, kernel, interpreter) while keeping the elaborator's Lean code and its metaprogramming API is bounded: on Mathlib files, an API-compatible stack gains about 3×, at most 5×, unless it does less work ([elaboration profile](../bench/elaboration-profile.md)). The larger gains, smalltt's 11 to 50× on elaboration-heavy code ([smalltt](../refs/smalltt.md)), need a different term representation and different algorithms inside unification and reduction, which Lean's `Expr` and `MetaM` fix. Forking Lean's elaborator in Lean itself would pay the same porting cost and stay limited by Lean's runtime, where reference counting and allocation take 27% of elaboration time.

### Why Rust

- The kernel is already Rust, and its normalization-by-evaluation engine is the starting point for the elaborator's.
- The kernel is being translated into Lean with an extended Aeneas for its correctness proof; the rest of a Rust stack can be verified the same way.
- Rust compiles to RISC-V, so the kernel and checker run inside zkVMs such as SP1 and RISC Zero without a port.
- Control over memory layout, allocation and parallelism, which Lean's runtime does not give.

### The engine (fast path, Rust)

- Hash-consed terms in a shared store, evaluated by normalization by evaluation with glued values (a constant application kept together with its lazy unfolding), as in smalltt.
- Unification with bounded speculation, `whnf`, type inference and metavariable instantiation.
- Instance search, with results cached across files and builds.
- `simp`: the rewriting loop, the lemma index and congruence.
- Decision procedures: `omega`, `ring`, `linarith` and the core of `norm_num`.
- The kernel, the [content-addressed declaration store](content-addressed-store.md), and an incremental query engine at declaration granularity, in the style of rust-analyzer's `salsa`, in a long-running process instead of one process per file.

On Mathlib files the term core alone is 28% of CPU and sits under at least 47% of non-import time, and instance search under at least 32% ([elaboration profile](../bench/elaboration-profile.md)).

### Metaprogramming (slow path, Lean)

Tactics, term and command elaborators, macros, notations, linters and commands are written in Lean against a meta API and call into the engine. Today this layer costs about 14% of Mathlib's CPU, mostly because it is interpreted; compiled, with fast engine calls underneath, it is a small share.

Extensions that are data, such as `@[simp]` lemmas, instances and attributes, stay on the fast path. Extensions that are code, such as simprocs, `norm_num` and `positivity` extensions and unification hints, become Lean callbacks that the engine invokes: slower per call, but rare.

`Expr` is handled the way Lean handles `Nat`, an inductive type in the logic with a different runtime representation. To Lean code it remains the inductive type with `.app f a` and `.const n us`; at runtime it is a handle into the engine's term store, and the compiler turns constructor matches and applications into engine calls. Metavariables, local contexts and the environment live in the engine and are reached through the functions Lean code already uses (`MVarId.assign`, `getLocalDecl`, `isDefEq`). The slow path can therefore be Lean's own `MetaM` API implemented on the engine, so that Mathlib's tactics run from source with no conversion at the boundary. What can still differ is behavior: changing one unification heuristic breaks 13 of 96 Mathlib files ([elaborator sensitivity](../bench/elaborator-sensitivity.md)), so compatibility is a list of fixes rather than a rewrite.

Meta code is Lean code, so the elaborator also handles Lean as a programming language (`do` notation, structures, typeclasses, `match`), which the mathematics needs anyway. Initially it runs from the IR stock Lean already produces, Mathlib's `.ir` files included, in an IR interpreter or JIT in the engine; later from the stack's own compiler.

### Mathlib

The stack imports Mathlib's elaborated results rather than re-elaborating its source: stock Lean exports the kernel terms and the data tactics depend on (simp sets, instances, notations, attributes), and leap-kernel checks the export. New code elaborates against all of Mathlib's mathematics from the start, and Mathlib's macros and notations run from its IR because they use only the small syntax API. Re-elaborating Mathlib itself on the new stack comes later, as the `MetaM` layer and behavioral fixes mature.

### Alternatives considered

- Re-hosting Lean's elaborator unchanged on a new runtime, kernel and backend: compatible, but bounded at about 3 to 5× per file. Its edit-loop gains come from the long-running process and the declaration store, which this design includes.
- Forking Lean's elaborator in Lean: porting cost without the speed.
- A core in Haskell or OCaml, smalltt's languages: the same design without the zkVM and Aeneas paths or the shared kernel.

## Builds on

[smalltt](../refs/smalltt.md), [leap-kernel](../kernel/README.md), [Lean's build pipeline](../refs/lean-build-pipeline.md) (including what is not written in Lean), [the `.olean` format](../refs/olean.md), [content-addressed declaration store](content-addressed-store.md), [zk proofs of kernel checking](zk-kernel.md), [elaboration profile](../bench/elaboration-profile.md), [elaborator sensitivity](../bench/elaborator-sensitivity.md), [Mathlib slices](../bench/mathlib-slices.md).

## Open questions

- How large is the `MetaM` surface the slow path must implement? Count the distinct `Lean.Meta`, `Lean.Elab` and `Lean.Core` functions referenced by Mathlib, Batteries and Aesop.
- How much of Lean's surface language does the first milestone need: a term-mode elaborator with typeclass resolution on the imported Mathlib environment, checked by leap-kernel? Elaborate CompPoly's or ArkLib's term-mode declarations and record what fails.
- What does the export of Mathlib's elaborated environment need beyond lean4export's kernel terms: which environment extensions do tactics read, and in what form?
- Does smalltt's speedup survive typeclass-heavy mathematics, where much of the time is search rather than conversion? Compare instruction counts on the same declarations once the first milestone runs.
- How should the hill-climbing benchmarks change for a stack that does not re-elaborate Mathlib's source? New files on top of Mathlib, such as CompPoly's or ArkLib's, measured in instructions and in edit-loop cost.
