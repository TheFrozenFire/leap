# File builds

The end-to-end milestone of leap's [stack in Rust](../ideas/rust-stack.md): our stack builds whole files of real software-verification projects from their source text, every module of a project from its own output, with nothing from stock Lean in the path except the environments of the project's dependencies. The [term-mode](term-elab.md) and [verification](verif-elab.md) elaboration benchmarks stay as regression guards for the elaborator; this benchmark is the goal they serve.

## The projects

CompPoly (`fd569e6`), [CompStark](https://github.com/zksecurity/CompStark) (`f8c85cc0`) and the [Aeneas](https://github.com/zksecurity/aeneas-pp) Lean library (`dbe2d8bd`), all on Lean 4.35: every module of each project, in import order. A further project, chosen and kept out of the development loop by the orchestrating session, checks that the result generalizes. Every script reads the projects from pinned copies built at these commits (~/code/leap-scratch/projects/CompPoly and CompStark, ~/code/leap-scratch/aeneas-lib for Aeneas), never from a working checkout that may move.

## The build

A project's dependencies (Lean core, Std, Batteries, Mathlib and the other packages it requires) enter as their stock export, as in the verification benchmark. Each project module M is built from its source file and the outputs of its imports:

1. parse the file with our parser, including the notations, syntax and macros declared in M and its imports;
2. elaborate every command of the file;
3. check every constant M adds with leap-kernel;
4. write M's output, its constants and the elaboration data its importers read (instances, simp sets, reducibility, attributes, notations, macros, extension entries).

A project module's output is only ever produced by our stack: stock's version of a project module is never loaded, and no command falls back to stock Lean. Lean code that a file runs (tactics, macros, elaborators and initializers written in Lean) runs on our stack's meta layer.

## The numbers

| number | what |
| --- | --- |
| modules built | share of a project's modules whose every command elaborates without error and whose output matches stock |
| equivalence | for every built module: the same constants as stock's (auxiliary constants included), the same universe parameters, types definitionally equal, values of non-theorems definitionally equal, and the same elaboration-data entries; any mismatch counts the module as failed. Names compare exactly, except hygienic names (those carrying macro scopes, `…._@.…._hyg.N`: universe parameters from `mkFreshUserName`, hygienic binder names and constant names), which compare up to one injective renaming per module; no file can write such a name, and the kernel and every importer's elaboration are invariant under it. Modules equal exactly and modules equal only up to that renaming are counted separately |
| instructions | user instructions per module for our build (load, parse, elaborate, check, write) against stock `lean` building the same file (import, elaborate, check, write), linters off on both sides; per project totals and the geometric mean over built modules |

Wall time is not recorded. A module that is not built is reported with the first command that failed and why, and the counts of blocking command kinds and features across a project are the list of what to build next.

## The parser

`elab/src/parse/` ports Lean 4.35's parser: the combinators natively, and every parser, builtin or declared by a module, read from its definition in the environment. The builtin categories and tables are rebuilt by replaying the registrations of Lean's builtin initializers in initialization order. Its reference is stock's parse of every file of the three projects: `file-build/parse.sh PROJECT OUT` writes `ParseExport.lean`'s builtin state and imported parser entries, and per file `ParseDump.lean`'s trees with their source information and the user instructions `parseCommand` took. `leap-elab parse-diff OUT PROJECT=ROOT=ENV...` parses every file with leap's parser in the environment snapshot ENV and compares each command's tree with stock's, the rebuilt builtin tables with stock's, and the instructions with stock's parse. With `--stock-state-scaffold` it applies the parser-state change stock's elaboration of each command made, measurement scaffolding until the elaborator registers a file's own syntax.

A parser written in Lean (a `Parser` around a function of its own, like Mathlib's superscripts, or one whose definition is beyond the evaluator) runs on the meta layer from its dependency's IR, applied to our parsers where it takes parsers. `leap-elab parse-stage PROJECT EXPORT META STOCK OUT` measures the parse stage as the build runs it, with no stock state: the environment and the parser state start from the dependencies alone, each project module is parsed with the parser state its imports (our outputs) and its commands so far leave, every command is elaborated and its parser effects applied, and each command's tree and parser-state change are compared with stock's. `OUT/parse-stage.jsonl` has a line per module: identical, different, or blocked by the first command whose parser-state change the elaborator does not make yet (in the module or upstream).
