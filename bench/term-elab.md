# Term-mode elaboration

The benchmark for the first milestone of [a Lean stack in Rust](../ideas/rust-stack.md): elaborate real term-mode Mathlib declarations, from their syntax, on top of Mathlib's elaborated environment. Scripts are in [term-elab/](term-elab).

## The numbers

| number | what | stock Lean 4.35 |
| --- | --- | ---: |
| pass rate | share of the 985 corpus declarations whose elaboration passes the gate below | 100% |
| instructions | user instructions to elaborate the corpus, Mathlib's environment already loaded, on the Boat VMs ([remote/](remote/README.md)) | 84.9 G |

Pass rate comes first: a stack climbs it before speed counts. Instructions count only the elaboration of the declarations, as stock Lean's are measured: not loading the environment, kernel checking or the gate.

## The corpus

985 declarations of Mathlib at `56a005855e` ([corpus-names.txt](term-elab/corpus-names.txt)): 576 theorems, 240 definitions, 125 instances and 44 abbreviations, from 160 random Mathlib files outside the metaprogramming directories ([files.txt](term-elab/files.txt)), at most 12 per file. Algebra contributes 174, category theory 114, analysis 104, measure theory 66, and topology, order, data, ring theory, linear algebra and number theory 40 to 60 each.

A declaration is term-mode when its body and signature contain no `by`, `match`, `do`, `let rec`, `where`, termination hints or equation-style definitions. Each corpus line ([TermElab.lean](term-elab/TermElab.lean) `extract`) holds:

- `module` and `name`: the declaration's module and constant name, as name components.
- `kind`: `theorem`, `definition`, `instance` or `abbrev`.
- `decl`: the declaration command's syntax, with term macros expanded by stock Lean (so `a ≤ b` arrives as `binrel% LE.le a b`); the command itself is not expanded.
- `preamble`: the scope commands in effect, in order: `namespace`, `section` and their variants, `open`, `variable`, `universe`, `set_option`, `include`, `omit`, local `attribute`s (a `local instance` declaration appears as `attribute [local instance]`), the file's local syntax extensions (`local macro_rules`, `local notation`, `local macro`, `local syntax`, `local elab`), and the `open … in` or `set_option … in` prefix of the declaration. Commands of closed sections are dropped. On average a declaration has 7.

Syntax is JSON without positions: `null` for missing, `{"a": atom}`, `{"i": name, "p": preresolved}` for identifiers, `{"k": kind, "c": children}` for nodes; a name is an array of components from the root, strings and numbers. Hygienic names produced by macro expansion carry their macro scopes as components.

The environment is all of Mathlib exported by lean4export 3.1 (`lake env leanexport Mathlib`, 6.3 GB of NDJSON), which leap-kernel reads; leap-elab builds its snapshot from the same records written per module in binary ([export](term-elab/export) `--modules`). What elaboration needs beyond kernel terms (instances, reducibility, structures and classes, coercions, default instances, scoped entries) a stack extracts from the same Mathlib with stock Lean.

[TermElab.lean](term-elab/TermElab.lean) `meta` writes this data as JSON lines (45 MB), one file per module: for every constant its non-default reducibility, structure, projection, matcher and attribute data (`@[defeq]` among them), whether it is defined by structural or well-founded recursion or by a fixpoint, for a theorem whose statement has `no_index` annotations (which the environment export drops) the keys of the simp theorems `simp [c]` and `simp [← c]` make of it, Mathlib's `@[eqns]` overrides (which `irreducible_def` uses), and in import order the entries of the instance, default instance, class, coercion, unification hint, term elaborator and macro extensions, custom eliminators (`@[induction_eliminator]`, `@[cases_eliminator]`), `@[ext]` theorems, `@[refl]` lemmas, `@[congr]` theorems, simp sets (with `norm_cast`'s up, down and squash sets) and simprocs, scoped entries with their namespace, then `export` aliases and namespaces.

## The gate

A declaration passes when:

- leap-kernel accepts the elaborated declaration in Mathlib's environment;
- it is compatible with the stock declaration: its universe parameters are stock's, its type equals stock's exactly, and for definitions, instances and abbreviations so does its value, both as Lean's `==` (binder names, binder kinds and metadata aside) up to a renaming of auxiliary declarations (names that are internal, `Name.isInternal`, name a matcher, `D.match_N`, or a declaration under one, or carry macro scopes, paired one to one where the terms mention them and compared the same way);
- the elaborator never saw the declaration itself: the target constant and its auxiliary constants (names under the target's name, such as `X._proof_1`) are absent from the environment it elaborates against, instance search included, and the elaborated terms do not mention them.

Proofs of theorems are anything leap-kernel accepts.

## Stock baseline

[TermElab.lean](term-elab/TermElab.lean) `replay-module` replays each declaration against what a build of its module sees (the module imported with `import all`, one process per module), with the original and the module's instances from the declaration's position on hidden from instance search (by declaration range; the corpus line lists them as `laterInstances`). Per declaration it elaborates the preamble, then the declaration from the corpus syntax, renamed, without attributes and with definitions `noncomputable` so that code generation does not run, with kernel checking off and `Elab.async` off. It counts user instructions on the elaborating thread ([instructions.c](term-elab/instructions.c)) and checks that the result is definitionally equal to the original declaration; of a sample of 1,000 term-mode declarations, the 985 that pass form the corpus. Six more fail the check only because the original module was built with `Elab.async`, which numbers auxiliary definitions with gaps (`_aux_1`, `_aux_3`, …) where the synchronous replay numbers them consecutively, so the replay's auxiliaries are compared with the wrong originals. Per declaration, stock Lean takes a median of 29.9 M instructions and 221 M at the 90th percentile; the five most expensive, condensed mathematics and its Kan extensions and Bochner integration, take 8% of the total. A stack elaborates each declaration against the same view (`leap-elab run --module-env`), the line's `laterInstances` hidden from its instance search. Both sides count the same work: the declaration's elaboration, its section variables included, after the line's preamble; the replay imports the module (whose environment `finalizeImport` makes, its realization context for imported constants included), elaborates the preamble and then reads its counter (`replayOne`), and `leap-elab run` starts its count after it has processed the preamble and made the module's Lean environment with that context.

[corpus.sh](term-elab/corpus.sh) rebuilds the corpus, the per-declaration baseline and the totals from a Mathlib checkout at the pin with all of Mathlib built. A held-out corpus, built the same way from 200 other files ([heldout-files.txt](term-elab/heldout-files.txt)), tests whether a stack's results carry over to declarations it was not developed against; it is kept out of the development loop.

`bench/file-build/diverge.sh mathlib INDEX` compares stock and native elaboration of one zero-based corpus line on a Boat VM. It reports the first differing type or value subterm, including a referenced auxiliary declaration's statement, with its structural path and a matching elaboration checkpoint when recorded. Corpus syntax paths identify checkpoints in the diagnostic `syntax.txt`; the replay uses the expanded corpus syntax and the benchmark's module view and hidden later instances. See [file builds](file-build.md) for the report and exit-code conventions.
