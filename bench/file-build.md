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
| modules built | every command elaborates and the local output passes the kernel check; own-import builds have no project stock stand-in in their import closure. Empty constant sets have a vacuous local check. This count alone does not establish compatibility |
| differential equivalence | the same constants as stock, private and auxiliary constants included, with structurally equal universe parameters, types, kinds, safety and non-theorem values, and the same captured elaboration-record multiset. Theorem proof bodies are ignored. Hygienic names (those carrying macro scopes, `…._@.…._hyg.N`) compare up to one injective module-wide renaming; other names and binder names compare exactly. Exact and hygienic equivalence are counted separately. Differences remain diagnostic and do not prevent importers from using a kernel-built module |
| milestone evidence | kernel-checked complete own-import chains, compatible public interfaces and computational content, and preserved elaboration metadata; each evidence component is `passed`, `different` or `unchecked`. Only a fully checked chain passes |
| instructions | user instructions per module for our build (load, parse, elaborate, check, write) against stock `lean` building the same file (import, elaborate, check, write), linters off on both sides; per project totals and the geometric mean over built modules |

Wall time is not recorded. A module that is not built is reported with the first command that failed and why, and the counts of blocking command kinds and features across a project are the list of what to build next.

`bench/file-build/board.sh OUT` is the board: it builds every module of the three projects with `leap-elab build` (the pinned checkouts, their environment exports, stock's parser export and the dependencies' lean4export from the scratch directory) and prints `board.py`'s table, with stock's per-module baseline (`baseline.sh`) for the instructions. A module that fails is stood in for by stock's export of it, so that its importers are built too, as a measurement of them: the modules rows count only modules whose import closure is ours, each failed one under its first blocker, and the rows on stand-ins rank the failures of every module, the list of what to build next. A stand-in fails when stock's constants mention one our build of an import does not make (an auxiliary proof or a realized lemma under another name); its importers are blocked. The diagnostic board at code revision `79b8c66e` (943 modules) follows. These retained statuses have no explicit compatibility certificates; the evidence report counts their compatibility as unchecked and preserves every equivalence result and its instruction population:

| | aeneas | comppoly | compstark |
| --- | ---: | ---: | ---: |
| **modules** | | | |
| all | 270 | 466 | 207 |
| built | 8 | 46 | 13 |
| built and equal to stock exactly | 5 | 2 | 1 |
| failed | 15 | 18 | 9 |
| measured on stand-ins (not ours) | 247 | 402 | 182 |
| built and equal to stock up to hygienic names | 1 | 15 | 0 |
| blocked by an import stock's export could not stand in for | 0 | 0 | 3 |
| **first blockers** | | | |
| command elaboration | 15 | 18 | 9 |
| **failures by stage** | | | |
| elaborate | 15 | 18 | 9 |
| **on stand-ins** | | | |
| built | 25 | 193 | 38 |
| blocked | 171 | 75 | 95 |
| failed | 51 | 134 | 49 |
| **on stand-ins: failures of all modules by command kind or reason** | | | |
| Aeneas.Simp.Parser.Command.registerSimpAttr | 9 | 0 | 0 |
| meta layer: building the entries of a module's records failed: an E-matching theorem kind  (in _priv | 0 | 9 | 0 |
| tactic not supported: Tactic.tacticPratt | 0 | 6 | 0 |
| unsupported syntax ConcreteBinaryTower.term《_,_》 | 0 | 5 | 0 |
| Lean.Parser.command__Simproc__[_]_(_):=_ | 4 | 0 | 0 |
| match: array literal patterns are not supported | 3 | 0 | 0 |
| tactic not supported: null | 1 | 1 | 1 |
| attribute not supported: rust_type | 3 | 0 | 0 |
| tactic not supported: Aeneas.Utils.tacticSplit_conjs_ | 3 | 0 | 0 |
| the elab's elab_rules: not ported yet | 3 | 0 | 0 |
| `grind` failed | 0 | 3 | 0 |
| aesop: internal error: extracted proof has metavariables. | 0 | 3 | 0 |
| rfl: the two sides are not definitionally equal | 0 | 3 | 0 |
| unsupported syntax termGF(_) | 0 | 3 | 0 |
| omega could not prove the goal | 0 | 1 | 2 |
| unsolved goals: (LT.lt Nat instLTNat (OfNat.ofNat Nat 0 (instOfNatNat 0)) (CompPoly.Extension.Extens | 0 | 3 | 0 |
| meta layer: building the entries of a module's records failed: a record's proof _private.CompPoly.Un | 0 | 3 | 0 |
| invalid field on a function | 0 | 2 | 1 |
| deriving Inhabited for a structure with default field values not supported yet | 2 | 0 | 0 |
| attribute not supported: command_elab | 2 | 0 | 0 |
| inductive families not supported yet | 2 | 0 | 0 |
| unsupported syntax Lean.Parser.Term.clear | 1 | 1 | 0 |
| attribute not supported: simp_scalar_safe | 2 | 0 | 0 |
| tactic not supported: Aeneas.Utils.tacticDcases_:_ | 2 | 0 | 0 |
| attribute not supported: simp_lists_safe | 2 | 0 | 0 |
| **instructions of the equivalent modules (G)** | | | |
| load | 3.97 | 1.07 | 0.08 |
| parse | 1.43 | 0.45 | 0.04 |
| elaborate | 0.03 | 0.68 | 0.01 |
| check | 0.02 | 0.14 | 0.00 |
| write | 0.00 | 0.01 | 0.00 |
| stock | 8.63 | 38.37 | 4.37 |
| **speed** | | | |
| geomean of stock over ours | 10.5x | 16.2x | 33.3x |
| **interpreted core tactics** | | | |
| modules | 14 | 83 | 21 |
| runs | 28 | 161 | 105 |
| instructions (G) | 0.39 | 10.66 | 1.39 |
| share of elaboration (%) | 15.8 | 3.0 | 2.7 |

`bench/file-build/standin_causes.py OUT` classifies a board's failed stand-ins by the construct of the constant stock's export mentions that our build of an import does not make, weighted by the modules each one blocks.

## Compatibility contract

`OUT/status.jsonl` keeps `equivalent`, `renamed` and `firstDifference` as differential results. A built module also records `kernelCheck` (status and local constant count), `kernelOwnImports` (a loaded kernel, accepted local constants and recursively checked own imports), local `compatibility` evidence, and `compatibilityChain`. Stand-in measurements cannot pass the own-import milestone. A module with no constants has a vacuous local kernel check; it belongs to a checked chain only when the kernel base and every own import are checked. Records without explicit evidence are unchecked; equality or a successful build never supplies missing evidence.

`proofChecks` records the original theorem declarations whose proof bodies the kernel accepted and lists original `Kind::Axiom` declarations separately as assumptions. The full per-theorem names and export forms are in `M.checks.json`; the status line carries their counts. Exporting a theorem as an axiom changes only the importer's visibility view: the driver submits the original `Kind::Thm` and value to the kernel, and `M.bin` retains that original proof. Identical kernel redeclarations require identical source proof bodies; a changed proof cannot reuse the earlier verdict. `kernelImports` identifies each direct import as an own output, a stock stand-in or an external dependency in the trusted stock base, with each project import's own-chain verdict. External dependencies are a declared trusted base, not proofs rechecked by this run. Missing proof-check provenance cannot count as a milestone pass.

`M.checks.json` retains the full differential result (all missing, extra and differing declarations, metadata records and hygienic renamings), the compatibility checks, actual output visibility and ordered parser entries. `publicInterface` compares all exported declaration names and forms (`AsIs`, `Axiom`, `Absent`), universe parameters, types, safety and exposed content, under the same hygienic renaming. A declaration exported as an axiom is compared in that form, while `declarationContent` also checks the full non-theorem bodies, recursor rules and private computational declarations. These checks use structural equality: `different` identifies a difference requiring investigation, not a proof that two terms are definitionally unequal.

The only declaration differences classified as `private-proof-only-in-captured-exports` are safe theorems explicitly absent from the public export, unreferenced by any declaration type, non-theorem body, recursor rule, captured metadata record or parser entry on either side. The check requires parser evidence and examines full reports, not the first difference or a name suffix. Their proof bodies may be used by other theorem proofs, which the kernel checks independently. This classification changes only the separate declaration-content evidence; it never removes a differential mismatch or changes an existing regression gate. Absent definitions, opaque bodies, matchers and recursors remain computational content. Missing public equation lemmas and public generated `_proof_N` declarations remain public-interface differences.

`elaborationRecords` compares the entire captured JSON multiset, with multiplicity and the established hygienic renaming; it does not discard registrations referring to auxiliaries. `parserEntries` separately compares ordered exported tokens, node kinds, categories, parser declarations, priorities and scopes. Source-header import-access agreement (`public`, `all`, `meta`) is unchecked because the build uses the stock import layout. Completeness of `TermElab`'s selected persistent-extension exports is also unchecked. Consequently even exact differential agreement cannot establish full compatibility until these coverage obligations have explicit evidence. Local checks on a stand-in measurement remain useful diagnostics but cannot certify an own-import chain.

The board displays kernel evidence and each compatibility component independently of exact/hygienic equivalence and retains instruction comparisons over the same equivalent-module population. Compatibility-chain aggregation propagates differences and missing evidence through imports. `python3 -m unittest discover -s bench/file-build` checks that missing certificates, unchecked kernel chains and stand-in measurements cannot be counted as milestone passes; Rust tests in `build::compat` cover public generated declarations, proof references from types/computation/registrations, visibility, metadata multiplicity and parser ordering.

## The parser

`elab/src/parse/` ports Lean 4.35's parser: the combinators natively, and every parser, builtin or declared by a module, read from its definition in the environment. The builtin categories and tables are rebuilt by replaying the registrations of Lean's builtin initializers in initialization order. Its reference is stock's parse of every file of the three projects: `file-build/parse.sh PROJECT OUT` writes `ParseExport.lean`'s builtin state and imported parser entries, and per file `ParseDump.lean`'s trees with their source information and the user instructions `parseCommand` took. `leap-elab parse-diff OUT PROJECT=ROOT=ENV...` parses every file with leap's parser in the environment snapshot ENV and compares each command's tree with stock's, the rebuilt builtin tables with stock's, and the instructions with stock's parse. With `--stock-state-scaffold` it applies the parser-state change stock's elaboration of each command made, measurement scaffolding until the elaborator registers a file's own syntax.

A parser written in Lean (a `Parser` around a function of its own, like Mathlib's superscripts, or one whose definition is beyond the evaluator) runs on the meta layer from its dependency's IR, applied to our parsers where it takes parsers. `leap-elab parse-stage PROJECT EXPORT META STOCK OUT` measures the parse stage as the build runs it, with no stock state: the environment and the parser state start from the dependencies alone, each project module is parsed with the parser state its imports (our outputs) and its commands so far leave, every command is elaborated and its parser effects applied, and each command's tree and parser-state change are compared with stock's. `OUT/parse-stage.jsonl` has a line per module: identical, different, or blocked by the first command whose parser-state change the elaborator does not make yet (in the module or upstream).
