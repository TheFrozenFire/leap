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

`bench/file-build/board.sh OUT` is the board: it builds every module of the three projects with `leap-elab build` (the pinned checkouts, their environment exports, stock's parser export and the dependencies' lean4export from the scratch directory) and prints `board.py`'s table, with stock's per-module baseline (`baseline.sh`) for the instructions. A module that fails is stood in for by stock's export of it, so that its importers are built too, as a measurement of them: the modules rows count only modules whose import closure is ours, each failed one under its first blocker, and the rows on stand-ins rank the failures of every module, the list of what to build next. A stand-in fails when stock's constants mention one our build of an import does not make (an auxiliary proof or equation lemma under another name); its importers are blocked. The board on main:

| | aeneas | comppoly | compstark |
| --- | ---: | ---: | ---: |
| **modules** | | | |
| all | 270 | 466 | 207 |
| failed | 19 | 27 | 11 |
| measured on stand-ins (not ours) | 248 | 410 | 189 |
| built | 3 | 16 | 4 |
| built and equal to stock up to hygienic names | 1 | 3 | 0 |
| blocked by an import stock's export could not stand in for | 0 | 13 | 3 |
| built and equal to stock exactly | 0 | 2 | 1 |
| **first blockers** | | | |
| command elaboration | 19 | 27 | 11 |
| **failures by stage** | | | |
| elaborate | 19 | 27 | 11 |
| **on stand-ins** | | | |
| built | 21 | 84 | 13 |
| blocked | 174 | 197 | 123 |
| failed | 53 | 129 | 53 |
| **on stand-ins: failures of all modules by command kind or reason** | | | |
| unsupported syntax Lean.Parser.Term.do | 6 | 7 | 12 |
| auto-param tactic value has `Lean.mkAtom` where a Syntax is expected | 19 | 2 | 0 |
| structure field defaults not supported yet | 7 | 5 | 1 |
| @[grind] with a pattern kind runs through the meta layer's grind bridge, not on main yet | 0 | 12 | 0 |
| tactic not supported: Tactic.tacticPratt | 0 | 6 | 0 |
| `grind` failed | 0 | 5 | 0 |
| invalid field on a function | 0 | 2 | 3 |
| section variable `p` in a quotation: its unique name (stock's varUIds) is not reproduced | 0 | 0 | 5 |
| section variable `EF` in a quotation: its unique name (stock's varUIds) is not reproduced | 0 | 0 | 5 |
| Lean.Parser.command__Simproc__[_]_(_):=_ | 4 | 0 | 0 |
| failed to prove index is valid | 0 | 4 | 0 |
| class parents' instances not supported yet | 0 | 2 | 2 |
| unsafe and partial declarations not supported yet | 3 | 0 | 0 |
| Aeneas.Simp.Parser.Command.registerSimpAttr | 3 | 0 | 0 |
| attribute not supported: rust_type | 3 | 0 | 0 |
| omega could not prove the goal | 0 | 2 | 1 |
| conv: `enter` supports argument positions only | 0 | 3 | 0 |
| unsupported syntax termGF(_) | 0 | 3 | 0 |
| unsolved goals: (LT.lt Nat instLTNat (OfNat.ofNat Nat 0 (instOfNatNat 0)) (CompPoly.Extension.Extens | 0 | 3 | 0 |
| elaboration: unsupported syntax Lean.Parser.Term.do | 2 | 0 | 0 |
| attribute not supported: simp_scalar_safe | 2 | 0 | 0 |
| tactic not supported: Aeneas.Utils.tacticDcases_:_ | 2 | 0 | 0 |
| attribute not supported: simp_lists_safe | 2 | 0 | 0 |
| attribute not supported: scalar_tac_simps | 2 | 0 | 0 |
| Invalid pattern: Expected a constructor or constant marked with `[match_pattern]` | 2 | 0 | 0 |
| **instructions of the equivalent modules (G)** | | | |
| load | 0.05 | 0.25 | 0.07 |
| parse | 0.02 | 0.11 | 0.04 |
| elaborate | 0.01 | 0.06 | 0.01 |
| check | 0.00 | 0.01 | 0.00 |
| write | 0.00 | 0.00 | 0.00 |
| stock | 1.46 | 10.32 | 4.37 |
| **speed** | | | |
| geomean of stock over ours | 18.2x | 22.0x | 35.3x |
| **interpreted core tactics** | | | |
| modules | 1 | 17 | 1 |
| runs | 1 | 20 | 8 |
| instructions (G) | 0.00 | 4.51 | 0.00 |
| share of elaboration (%) | 0.7 | 0.9 | 0.0 |

## The parser

`elab/src/parse/` ports Lean 4.35's parser: the combinators natively, and every parser, builtin or declared by a module, read from its definition in the environment. The builtin categories and tables are rebuilt by replaying the registrations of Lean's builtin initializers in initialization order. Its reference is stock's parse of every file of the three projects: `file-build/parse.sh PROJECT OUT` writes `ParseExport.lean`'s builtin state and imported parser entries, and per file `ParseDump.lean`'s trees with their source information and the user instructions `parseCommand` took. `leap-elab parse-diff OUT PROJECT=ROOT=ENV...` parses every file with leap's parser in the environment snapshot ENV and compares each command's tree with stock's, the rebuilt builtin tables with stock's, and the instructions with stock's parse. With `--stock-state-scaffold` it applies the parser-state change stock's elaboration of each command made, measurement scaffolding until the elaborator registers a file's own syntax.

A parser written in Lean (a `Parser` around a function of its own, like Mathlib's superscripts, or one whose definition is beyond the evaluator) runs on the meta layer from its dependency's IR, applied to our parsers where it takes parsers. `leap-elab parse-stage PROJECT EXPORT META STOCK OUT` measures the parse stage as the build runs it, with no stock state: the environment and the parser state start from the dependencies alone, each project module is parsed with the parser state its imports (our outputs) and its commands so far leave, every command is elaborated and its parser effects applied, and each command's tree and parser-state change are compared with stock's. `OUT/parse-stage.jsonl` has a line per module: identical, different, or blocked by the first command whose parser-state change the elaborator does not make yet (in the module or upstream).
