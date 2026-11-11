# leap-elab

An elaborator for Lean 4 terms in Rust, the first milestone of [a Lean stack in Rust](../ideas/rust-stack.md). It elaborates the term-mode Mathlib declarations of the [term-elab benchmark](../bench/term-elab.md) from their macro-expanded syntax and preamble, against Mathlib's environment, and leap-kernel checks the results.

```sh
cargo build --release && ./target/release/leap-elab build-env MODULES META ENV_DIR   # environment snapshot from the modules' binary exports and the elaboration data (reusing ENV_DIR's snapshot up to the first changed module)
./target/release/leap-elab build-meta META ENV_DIR             # replace a snapshot's elaboration data (after META changes)
./build.sh                                                     # profile-guided build, trained on a tenth of the corpus
./target/release/leap-elab run ENV_DIR CORPUS OUT [-Dname=value]... [--only 0-99] [-v]   # elaborate the corpus
./score.sh OUT                                                 # build, elaborate, gate and print the scoreboard
./verif.sh CORPUS OUT                                          # the same for a verification corpus, by project and by term and tactic part
./constructions-regress.sh BIN CORPUS OUT                      # kernel-check recursive inductive constructions with an existing binary
./syntax-macros-regress.sh BIN CORPUS OUT                      # kernel-check macro definitions with list literals and quotations
./visibility-regress.sh BIN CORPUS OUT                         # check syntax exposure and private inductive exports
./projections-regress.sh BIN CORPUS OUT                        # kernel-check dependent proof and data projections
./sparse-cases-regress.sh BIN CORPUS OUT                       # check sparse matches, helper names and metadata against stock
./wf-reducibility-regress.sh BIN CORPUS OUT                    # check well-founded reducibility and kernel-check equation proofs
./induction-using-regress.sh BIN CORPUS OUT                    # kernel-check expression eliminators in induction/cases using clauses
./fun-ind-reserved-regress.sh BIN CORPUS OUT                  # kernel-check lazily realized functional induction and case principles
./rintro-patterns-regress.sh BIN CORPUS OUT                   # kernel-check grouped and typed binders in rintro and ext
./fun-ind-metadata-regress.sh BIN CORPUS OUT                  # check source functional-induction tactics, metadata and exported forms
./expected-type-regress.sh BIN CORPUS OUT                     # check result propagation, higher-order out-parameters and index proofs
./subst-let-regress.sh BIN CORPUS OUT                         # check let substitution, dependent contexts and invalid proof rejection
./expected-projection-regress.sh BIN CORPUS OUT              # compare projected result types and all declarations with stock
./congr-replay-regress.sh BIN CORPUS OUT                     # check congruence export forms across async generation and synchronous reuse
```

`MODULES` is Mathlib exported by [bench/term-elab/export](../bench/term-elab/export) with `--modules=MODULES`, lean4export with expressions deduplicated up to binder names and binder infos (stock lean4export merges alpha-equivalent terms, which loses the binder infos elaboration depends on): one file per module in import order, of the module's constants in the binary form of [Binary.lean](../bench/term-elab/export/LeapExport/Binary.lean), so that a changed module is exported again alone (`--modules=MODULES -- M`). `META` is the elaboration data written by `TermElab.lean meta`, one file per module, which `build-env` stores in the snapshot. `-D` sets the project's Lean options as the harness's `-D` arguments do (Lean's defaults otherwise; `score.sh` passes Mathlib's). `LEAP_TRACE=1` traces term elaboration, `LEAP_TRACE_TC=1` instance search, `LEAP_TRACE_DEFEQ=1` unification problems, `LEAP_TC_STATS=1` prints each instance problem with the instructions it took, and `LEAP_TRACE_OMEGA=1` the facts, atoms and constraints of each `omega`.

| path | what |
| --- | --- |
| [`src/name.rs`, `src/level.rs`, `src/expr.rs`, `src/term.rs`](src) | interned names, universe levels and hash-consed expressions; the environment's part of the store is mapped from the snapshot, the elaborator's part is discarded after each declaration |
| [`src/env.rs`, `src/ingest.rs`, `src/info.rs`](src) | constants, the snapshot, and the exported elaboration data (instances, reducibility, structures, ...) |
| [`src/meta/`](src/meta) | Lean's `MetaM` on the store: local contexts and metavariables (`mod.rs`), instantiation and abstraction (`inst.rs`), `whnf`, `inferType`, `isDefEq` and level unification, the discrimination tree and tabled instance synthesis |
| [`src/elab/`](src/elab) | Lean's `TermElabM`: postponement and synthetic metavariables (`mod.rs`), applications and field notation (`app.rs`), binders (`binders.rs`), notations (`notation.rs`), name resolution (`resolve.rs`), scope commands and declarations (`decl.rs`) |
| [`src/elab/predef/`](src/elab/predef) | Lean's `Elab/PreDefinition`: definitions from their elaborated bodies to kernel constants (structural recursion through `.brecOn`, well-founded recursion with GuessLex, `partial`, smart unfolding, nested proofs as auxiliary lemmas), equation lemmas, match equations and functional induction principles realized on demand, and a development corpus of stock pre-definitions (`leap-elab predef-lines ENV OUT`) |
| [`src/run.rs`, `src/gate.rs`, `src/kernel.rs`](src) | the corpus driver and the benchmark's gate: leap-kernel, in the driver's process, checks each elaborated declaration against Mathlib through its typed interface, within a budget of CPU time per declaration (verdict `timeout` over it) |
| [`score.sh`, `score.py`, `verif.sh`, `verif.py`](.) | the term-elab benchmark's scoreboard, and a verification corpus's (`corpus.jsonl`, `baseline.jsonl` and each project's `P-env/` with its export and `TermElab.lean` meta) |

[REPORT.md](REPORT.md) has the current numbers and the design.
