# Lean's build pipeline: Lake, caches, parallel and incremental elaboration

## What it is

How stock Lean builds and checks code, and where upstream is taking it. Sources: the Lean FRO's talk "A deep dive into Lean's processing pipeline" ([April 2026](https://lean-lang.org/presentations/20260424_INRIA/)), the [module system](https://lean-lang.org/doc/reference/latest/The-Module-System/) chapter of the reference manual, and the release notes.

- **Lake** builds files make-style, in parallel, one `lean` process per module, tracking inputs by hash. Imported `.olean` files are trusted, not re-checked by the kernel.
- **Caches**: Mathlib's `lake exe cache get` downloads prebuilt `.olean` files for a pinned commit; Lake's own artifact cache stores outputs by content hash and can upload and download them (`lake cache get`/`put`, `LAKE_CACHE_ARTIFACT_ENDPOINT`). Lake is being extended into a content-addressed local and remote cache that can hit even when transitive inputs differ.
- **Module system** (opt-in, `module` keyword): declarations and imports are private by default, `def` bodies are private unless `@[expose]`d, proofs are always private, and metaprograms are marked `meta`. Changes to private data stop at the end of the file, so editing a proof does not rebuild downstream modules.
- **Declaration-level parallelism**: proofs, kernel checking, linting and compilation of a declaration run in parallel with the elaboration of the rest of the file (kernel checking in parallel with elaboration since Lean 4.17).
- **Incrementality**, in the language server: purely syntactic; parser and elaborator results are reused strictly above a change, and tactic combinators can opt into nested incrementality inside a proof. Saving the incremental state to disk is in progress.
- **Independent checking**: Lean 4.35 adds `lake check` (build in a `bubblewrap` sandbox, export, replay through the kernel, fail on non-standard axioms) and `--paranoid`, which also runs four external checkers ([Kernel Arena](lean-kernel-arena.md)), plus `lake comparator` for challenge/solution statement matching.

### From `.lean` to `.olean`

What one `lean` process does for one module, in Lean 4.35 (`src/lean/Lean/Elab/Frontend.lean`, `Lean/Elab/PreDefinition`, `Lean/AddDecl.lean`, `Lean/Environment.lean`); the names in parentheses are the categories of Lean's profiler, as in [kernel share](../bench/kernel-share.md) and [edit loop](../bench/edit-loop.md).

1. **Header and import** (`import`). Read the `import` lines, map the `.olean` files of the whole import closure, insert all their constants into the environment's maps and replay every environment extension's entries into its state ([`.olean` format](olean.md)).
2. **Parse one command** (`parsing`). The parser is extensible: the tables of syntax, notation and macros come from the imported environment and from earlier commands in the file, so parsing and elaboration alternate command by command.
3. **Expand macros and elaborate the command** (`elaboration`). For a `def` or `theorem`: elaborate the binders and the type, then the body. Term elaboration is bidirectional and creates metavariables for unknown terms, solved by unification (`isDefEq`, which reduces terms with the elaborator's own `whnf`, separate from the kernel's), typeclass resolution (`typeclass inference`), coercions and postponed problems. `by` blocks run tactics, which are Lean programs: built-in ones run as compiled code, Mathlib's run in the interpreter from their `.ir` (`interpretation`), and the heavy ones call `simp`, `omega`, `norm_num` and the like (`tactic execution`, `simp`). All of this is Lean code in `Lean.Meta` and `Lean.Elab` (unification alone is 2,585 lines in `ExprDefEq.lean`); `instantiateMVars` is one of the few parts in C++.
4. **Turn the pre-definition into a declaration** (`process pre-definitions`). Instantiate metavariables, fix universe parameters, and compile recursive definitions into the kernel's primitives: structural recursion into recursors, well-founded recursion into `WellFounded.fix`, with equation lemmas generated on demand.
5. **Kernel check** (`type checking`). `addDecl` hands the declaration to the kernel in a task chained after the previous declaration's check, concurrently with later commands.
6. **Compile** (`compilation (LCNF …)`, `compilation (IR)`). Definitions (not theorems) go through the code generator: LCNF base, mono and impure phases, then IR, which the interpreter runs and from which C is emitted. This is what makes definitions executable by `#eval`, `decide +native` and as tactics.
7. **Attributes, extensions and linters** (`attribute application`, `linting`). Record `@[simp]`, `@[instance]` and other attributes in their environment extensions, store docstrings and positions, and run linters on the command.
8. **Write outputs**. When the file is done and all tasks have finished, export each extension's entries, then write `.olean`, `.olean.server` and `.olean.private` in one compaction, plus `.ilean`, `.ir` and `.c`.

## Claims

- Mathlib's 9,000+ files build in 9 min 30 s at 2300% CPU on an AMD EPYC 9455 (FRO talk).
- 64% of Mathlib's data is private, and the module system cuts the RAM of `import Mathlib` by 48% (FRO talk).

## Relevance

Goals 1 and 4: the baseline every leap speed claim must beat, and the direction upstream is already moving (content-addressed caching, rebuild avoidance, persistent incremental state). Our [kernel share](../bench/kernel-share.md) measurement puts import at 38 to 54% of per-file CPU, which the module system's private data and a persistent process holding the imported environment both attack. Upstream's incrementality stops at "everything above the change"; declaration-level content addressing ([content-addressed store](../ideas/content-addressed-store.md)) would also reuse work below it when it does not depend on the change.
