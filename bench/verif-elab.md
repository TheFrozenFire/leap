# Verification elaboration

The benchmark for elaborating software-verification code, the workload leap's [stack in Rust](../ideas/rust-stack.md) targets: declarations from three Lean 4.35 verification projects, term-mode and tactic proofs alike, elaborated from their syntax against their project's environment. It extends the [term-mode benchmark](term-elab.md) (same corpus format, replay and gate) from Mathlib to verification code, where the [elaboration profile](elaboration-profile.md#verification-code) finds conversion and substitution under tactics, not instance search, to dominate. Scripts are in [verif-elab/](verif-elab).

## The numbers

| number | what | stock Lean 4.35 |
| --- | --- | ---: |
| pass rate | share of the 1,032 corpus declarations that pass the [gate](term-elab.md#the-gate) | 100% |
| instructions | user instructions to elaborate the corpus, environments already loaded | 350.9 G |
| speedup | geometric mean over passing declarations of stock instructions over the stack's | 1 |

A few computation-heavy declarations carry much of the total (one CompPoly declaration takes 78 G), so the geometric mean, which no single declaration can swing, is the speed number to climb, with the total reported beside it.

## The corpus

| project | what it verifies | commit | declarations | with tactic proofs | stock instructions |
| --- | --- | --- | ---: | ---: | ---: |
| CompPoly | computable polynomial operations over finite fields | `fd569e6` | 390 | 231 | 174.2 G |
| [CompStark](https://github.com/zksecurity/CompStark) | STARK provers and verifiers | `f8c85cc0` | 279 | 129 | 228.7 G |
| [Aeneas](https://github.com/zksecurity/aeneas-pp) Lean library | the models of Rust's integers, arrays and slices that Aeneas-translated programs are verified against | `dbe2d8bd` | 363 | 167 | 92.0 G |

1,032 declarations ([corpus-names.txt](verif-elab/corpus-names.txt)): 576 theorems, 388 definitions, 44 abbreviations and 24 instances; 527 have tactic proofs. Each project's built files are split at random into halves ([`NAME-files.txt`](verif-elab) and `NAME-heldout-files.txt`); the corpus samples 400 declarations from the first half of each project, at most 12 per file, and keeps those whose stock replay reproduces the original and passes the kernel. The held-out corpus, 1,063 declarations built the same way from the other halves (stock: 282.1 G), stays out of the development loop.

The declarations above are tier 1: they exclude `match`, `do`, `let rec`, `where` and termination hints, as in the term-mode benchmark ([tier 2](#tier-2) takes those), but keep `by` blocks, whose terms have their macros expanded while tactic syntax stays as written (Lean tries a tactic's macro alternatives in turn); each corpus line also lists the syntax kinds inside its `by` blocks. The most used tactics, by number of declarations, are `simp` (274), `rw` (266), `exact` (192), `have` (188), `omega` (98), `intro`, `unfold`, `apply`, `rfl`, `cases`, `induction`, `refine`, `simpa`, `rcases`/`obtain`, `decide` and `grind`.

Each corpus line carries `project` and `module`. A declaration of module M is elaborated against what a build of M sees, as Lean's module system defines it: M itself, and the modules reached from M along imports that are each public or under `import all`; of those, only the ones reached by `import all` all the way show their private part (the bodies of the definitions they do not expose, which the others show as axioms, and their private declarations). The stock baseline replays each module's declarations in a process of its own with `import all M` at the exported level (`TermElab.lean replay-module`), then checks the replayed declaration and the auxiliary declarations its elaboration made with the kernel, outside the counted instructions, and drops declarations whose replay the kernel rejects; leap-elab elaborates them with `run --module-env`, which hides the constants and the entries (instances, simp theorems, reducibility, coercions, aliases, namespaces, …) of the other modules, and shows constants as the module's exported part does (`leapexport` writes each module's import flags and the constants its exported part leaves out or shows as axioms). Elaborating against all of a project's modules instead let later modules' simp lemmas into earlier declarations, and some proofs then did not type-check. One deviation from a real build remains, on both sides alike: a declaration also sees the declarations after it in its own module.

A project's environment, which both sides restrict per declaration, is all its built modules, as listed in the `imports.txt` that corpus.sh writes; [env.sh](verif-elab/env.sh) exports it as lean4export NDJSON with binder information kept, the same records per module in binary for leap-elab (with each module's imports), and the elaboration data of `TermElab.lean meta`, one file per module. clean and evm-asm, profiled with the others, are on Lean 4.33 and not in the corpus. Every script reads the projects from pinned copies built at the commits in the table (~/code/leap-scratch/projects/CompPoly and CompStark, ~/code/leap-scratch/aeneas-lib for Aeneas), never from a working checkout that may move: every `lean-path.txt`, export, replay and census reads the pinned build.

## Tier 2

Tier 2 takes what tier 1 leaves out: theorems, definitions, abbreviations and instances written with `match`, `do`, `where`, `let rec` or termination hints, and `mutual` blocks of them. It is drawn with tier 1's sampler, seed and file split, 400 declarations per project at most 12 per file, taken in turns over the combinations of features so that each combination gets an equal share as far as it has declarations; the held-out side is built the same way from the held-out files.

Each line lists its `features`: the syntax it is written with (`match`, `do`, `where` for auxiliary definitions, `instance where` for a structure instance written with `where`, `let rec`, `termination hint`), `mutual`, and how its constants recurse (`structural`, `wf`, `partial fixpoint`, `partial`). The board adds a row per project and feature, a declaration counting in the row of each of its features. Lines of both tiers list `aux`, the other constants their command added (matchers, `where` helpers, `_unary`, `_sunfold`, abstracted proofs, and equation lemmas, congruence and simp lemmas the command realized for other constants), each after those of them it mentions, and `matchers`, the matchers the module's earlier commands added, in command order: Lean reuses an earlier matcher of the same module with the same value (its matcher cache holds only the module's own). The auxiliary constants are hidden along with the declaration, and the gate checks each one the stack emits against the stock constant of the same name.

The stock replay renames each identifier the declaration command declares throughout the command, so that recursive references follow, compares the result with the original with the replay's constants in place of the original's of the same names (or by definitional equality), and kernel-checks every constant the replay added. One more deviation from a build: the replay process starts with an empty matcher cache, so where a build reuses an earlier matcher of the module, the replay makes a new one.

## Building it

[corpus.sh](verif-elab/corpus.sh) builds one tier of one project's corpus or held-out corpus and its stock baseline from a built checkout; [env.sh](verif-elab/env.sh) exports the project's environment. Both call stock `lean` directly with the project's `LEAN_PATH`.

`bench/file-build/diverge.sh verification PROJECT {term|tac} INDEX` compares one guard with stock on a Boat VM, using the board's zero-based partition index. It reports tactic goals, declaration term differences and matching elaboration checkpoints; [file builds](file-build.md) describes its reports and exit codes.
