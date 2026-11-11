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

`bench/file-build/board.sh OUT` builds every module of the three projects and prints `board.py`'s table against stock's per-module baseline (`baseline.sh`). A failed module is stood in for by stock's export so that importers can be measured; those measurements cannot count as own-import builds. The shared diagnostic board below covers 943 modules at integrated `origin/main` revision `09c6e8a6a904abad4bc521ba007120ce322c077b` (`shared-validation/batch07`). Release compilation and the matching Lean meta-image build succeeded at that exact SHA; one copied binary and image served all phases serially. Term declarations retain 978/991 passes. Verification has 1012/1032 passes against batch06's 1014/1032: `Aeneas.Utils.isConj` is stuck on `Pure` and `dcast_fun` on `DCast`. Both lost passes remain failures pending the term owner's focused correction; there are no process crashes. Verification costs 492.01 G instructions overall and 488.44 G on passing declarations, against 492.21 G stock instructions on the same passing population, with a 9.5× geometric mean speedup.

| verification population | passing / recorded | ours, all (G instructions) | ours, passing | stock, same passing | geometric mean |
| --- | ---: | ---: | ---: | ---: | ---: |
| Aeneas | 350/363 | 435.47 | 431.94 | 90.67 | 9.3× |
| CompPoly | 389/390 | 34.90 | 34.89 | 174.20 | 9.2× |
| CompStark | 273/279 | 21.64 | 21.61 | 227.35 | 10.1× |
| term declarations | 501/505 | 0.85 | 0.85 | 15.79 | 12.4× |
| tactic declarations | 511/527 | 491.16 | 487.59 | 476.43 | 7.3× |

The 356 built outputs include 68 own-import builds and 159 differentially equivalent outputs, against batch06's 357/69/164. Aeneas contributes 33/8/28, CompPoly 270/47/113 and CompStark 53/13/18. New builds `CompPoly.Fields.Montgomery.Native32Field` (242 constants, 166 original theorem proofs) and `CompPoly.Univariate.ManyEval.Basic` (30/16) use stock stand-ins, with zero original axioms. Native32Field clears its unrelated-metavariable kernel-query blocker; Basic clears its explicit index-proof mismatch. These are local source-build gains, not checked own-import chains.

Three built statuses are lost: `CompPoly.Fields.Binary.Tower.Abstract.Algebra` is stuck synthesizing a dependent `CommSemiring` at command 24; `CompPoly.Univariate.NTTFast.Packed.Unrolled` is stuck on `Pure` at command 22; and the `CompPoly.Univariate.ManyEval` umbrella is blocked. Unrolled also loses its own-import build, whose retained certificate checked 91 constants and two original theorem proofs. Array's own-import build remains checked at 68 constants/55 proofs, together with List at 37/34. The original 67 `fbb16` own-import builds remain retained; Unrolled's later gain is explicitly lost.

Five differential equivalence passes are lost against batch06: `Aeneas.Data.Range.Notations` (macro-rule value), the blocked ManyEval umbrella, `CompStark.Stark.Verifier` (`verifyWith` value), `CompStark.Plonky3.Primitives` (`poseidon2` value), and `CompStark.Plonky3.Prover` (`specBackend_chunks` type). Structural differences require investigation; they do not establish definitional inequality. Public-interface passes additionally fall for CompStark.Batch.Verifier and CompStark.Fs.BatchSimulate; the latter retains its `injNodeWith_map._f` value difference and gains a `verifyInstancesWith.eq_1` type diagnostic. BatchSimulate still builds on stock stand-ins at 18 constants/15 original proofs/zero axioms, with its own-import chain unchecked; its lost local interface pass is not waived. StarkSimulate's source still fails `simp` at line 179.

The component pass-set comparison retains every gain and loss independently. Among own-import builds, public-interface passes lose only Unrolled; declaration-content, captured-record and parser pass sets are unchanged. Across all built outputs, public-interface passes lose ManyEval, Unrolled and the five CompStark modules named above. Declaration-content passes lose Range.Notations, ManyEval and the four CompStark modules other than BatchSimulate. Captured-record passes gain ManyEval.Basic and lose Algebra and ManyEval. Parser passes gain Native32Field and ManyEval.Basic and lose Algebra and ManyEval. Import-access and extension-coverage evidence remain unchecked. The extra public `KoalaBear.fieldSize.eq_1`, the Restrict congruence-kind difference, and NTT.BabyBear/KoalaBear's extra congruence registrations remain in this pinned board; later focused fixes do not alter it.

Full diagnostic reports preserve 329 paired comparisons against `fbb16` (96 unchanged, 233 changed) and exact old/new comparisons against batch06 without normalization or gate changes. Against `fbb16`, all 67 own-import builds are retained; the ManyEval umbrella loses its built status, five equivalence passes are lost (Range.Notations, QuinticIrreducible, ManyEval, Plonky3.Primitives and Plonky3.Prover), and eleven CompPoly equivalence gains remain recorded individually in `comparison.json`. Of 354 paired built outputs against batch06, 242 are unchanged, 102 differ only in hygienic renaming maps and ten have substantive diagnostic changes. Besides the equivalence and BatchSimulate changes, retained non-equivalent modules acquire changed diagnostics in Range.SRRange.Notations, CanonicalEuclideanDomain, Batch.Verifier, Iop.Execution and Fs.RandomOracle. These remain separate from the compatibility verdicts and kernel checks.

The 68 own-import certificates record 1,311 original theorem proofs checked, including 709 exported as axiom views, and zero original axiom declarations. Across all 356 outputs, including stand-in measurements, 8,287 original theorem proofs were checked and zero original axioms were added. The driver submits original declarations to the kernel and writes their original theorem bodies into module binaries; axiom export views are separate visibility data. Direct-import certificates distinguish checked own outputs, stock stand-ins and the trusted dependency base. No full compatibility chain passes: 44 have detected differences and 24 have unchecked evidence. Source import access and extension coverage remain unchecked throughout.

Two public `congr_simp` forms remain different in the Deriv and InterpolateCosetPacked stand-in measurements. The file phase has zero recovered panic diagnostics. Panic diagnostics, process crashes and kernel-proof results remain separate evidence. Of 22 fixture scripts, 21 pass every assertion. `meta-options` kernel-checks both own-import modules (51 constants, 29 original proofs, zero axioms) but fails its metadata assertion: tactic-local false under outer true produces `tacticScope.induct_unfolding` where stock expects `tacticScope.induct`. It remains a failed fixture assigned to the meta owner, not a compatibility pass.

Batch07 uses the immutable metadata overlay exported at `ff8c38d10399da8e792ff90164ff9a1a69822e29`. Its manifest verifies identical module indexing and preservation of every existing record with multiplicity, adding `congrKinds` and `funIndInfo`: CompPoly adds 2,442/188 records, CompStark 2,890/183, and Aeneas 1,193/188. Original snapshots and earlier comparisons remain unchanged. Let substitution and its opaque-have dispatch correction (`1bb80eda`, `776a6eb1`) and source reducibility decoding (`8606b9dd`) are outside the tested pin. The corrected ManyEval.Correctness focused build uses stock stand-ins and retains public-interface/content/record differences; neither it nor the 12-constant reducer fixture changes this board. The strict numeric stand-in reducer fixture separately requires a trusted kernel base matching its selected dependencies; its original external-only-base failures remain diagnostic evidence. The later application correction `634beffb` has focused strict-gate recovery for both lost declaration rows and focused source recovery for Unrolled (own imports, 91 constants/two proofs) and Algebra (stock stand-ins, 81/72); the shared pass sets and structural diagnostics above remain those of the pinned revision.

| | aeneas | comppoly | compstark |
| --- | ---: | ---: | ---: |
| **modules** | | | |
| all | 270 | 466 | 207 |
| built | 8 | 47 | 13 |
| built and equal to stock exactly | 5 | 2 | 1 |
| failed | 15 | 18 | 9 |
| measured on stand-ins (not ours) | 247 | 401 | 182 |
| built and equal to stock up to hygienic names | 1 | 17 | 0 |
| blocked by an import stock's export could not stand in for | 0 | 0 | 3 |
| **kernel evidence (own-import builds)** | | | |
| chain checked | 8 | 47 | 13 |
| empty local constant set (vacuous local check) | 0 | 1 | 0 |
| **proof-check provenance (own-import builds)** | | | |
| vacuous | 5 | 5 | 1 |
| original theorem proofs checked | 11 | 1116 | 184 |
| original axiom declarations (assumptions) | 0 | 0 | 0 |
| passed | 3 | 42 | 12 |
| **milestone evidence (own-import builds)** | | | |
| kernel and compatibility chain: passed | 0 | 0 | 0 |
| kernel and compatibility chain: different | 2 | 30 | 12 |
| kernel and compatibility chain: unchecked | 6 | 17 | 1 |
| **compatibility evidence (own-import builds)** | | | |
| public interface: passed | 6 | 26 | 5 |
| public interface: different | 2 | 21 | 8 |
| public interface: unchecked | 0 | 0 | 0 |
| declaration content: passed | 6 | 26 | 4 |
| declaration content: different | 2 | 21 | 9 |
| declaration content: unchecked | 0 | 0 | 0 |
| captured elaboration records: passed | 6 | 43 | 8 |
| captured elaboration records: different | 2 | 4 | 5 |
| captured elaboration records: unchecked | 0 | 0 | 0 |
| parser entries: passed | 8 | 47 | 12 |
| parser entries: different | 0 | 0 | 1 |
| parser entries: unchecked | 0 | 0 | 0 |
| source import access: passed | 0 | 0 | 0 |
| source import access: different | 0 | 0 | 0 |
| source import access: unchecked | 8 | 47 | 13 |
| extension coverage: passed | 0 | 0 | 0 |
| extension coverage: different | 0 | 0 | 0 |
| extension coverage: unchecked | 8 | 47 | 13 |
| **classified declaration differences (own-import builds)** | | | |
| public-declaration | 2 | 121 | 65 |
| private-proof-only-in-captured-exports | 0 | 197 | 36 |
| private-computational-declaration | 0 | 4 | 22 |
| private-proof-with-observable-or-unchecked-references | 0 | 1 | 0 |
| **first blockers** | | | |
| command elaboration | 14 | 18 | 9 |
| parse | 1 | 0 | 0 |
| **failures by stage** | | | |
| elaborate | 14 | 18 | 9 |
| parse | 1 | 0 | 0 |
| **on stand-ins** | | | |
| built | 25 | 223 | 40 |
| blocked | 171 | 56 | 95 |
| failed | 51 | 122 | 47 |
| **on stand-ins: failures of all modules by command kind or reason** | | | |
| Aeneas.Simp.Parser.Command.registerSimpAttr | 9 | 0 | 0 |
| `grind` failed | 0 | 7 | 0 |
| tactic not supported: Tactic.tacticPratt | 0 | 6 | 0 |
| unsupported syntax ConcreteBinaryTower.term《_,_》 | 0 | 5 | 0 |
| the elab's elab_rules: not ported yet | 4 | 0 | 0 |
| tactic not supported: null | 1 | 2 | 1 |
| Lean.Parser.command__Simproc__[_]_(_):=_ | 4 | 0 | 0 |
| attribute not supported: command_elab | 3 | 0 | 0 |
| attribute not supported: rust_type | 3 | 0 | 0 |
| tactic not supported: Aeneas.Utils.tacticSplit_conjs_ | 3 | 0 | 0 |
| constructor: target is not an inductive type | 0 | 3 | 0 |
| aesop: internal error: extracted proof has metavariables. | 0 | 3 | 0 |
| rfl: the two sides are not definitionally equal | 0 | 3 | 0 |
| unsupported syntax termGF(_) | 0 | 3 | 0 |
| omega could not prove the goal | 0 | 1 | 2 |
| unsolved goals: (LT.lt Nat instLTNat (OfNat.ofNat Nat 0 (instOfNatNat 0)) (CompPoly.Extension.Extens | 0 | 3 | 0 |
| deriving Inhabited for a structure with default field values not supported yet | 2 | 0 | 0 |
| inductive families not supported yet | 2 | 0 | 0 |
| unsupported syntax Lean.Parser.Term.clear | 1 | 1 | 0 |
| attribute not supported: simp_scalar_safe | 2 | 0 | 0 |
| tactic not supported: Aeneas.Utils.tacticDcases_:_ | 2 | 0 | 0 |
| attribute not supported: simp_lists_safe | 2 | 0 | 0 |
| unsupported syntax choice | 2 | 0 | 0 |
| attribute not supported: scalar_tac_simps | 2 | 0 | 0 |
| auto-param tactic `Lean.Syntax.missing` is not a definition | 1 | 0 | 1 |
| **instructions of the equivalent modules (G)** | | | |
| load | 3.98 | 1.05 | 0.08 |
| parse | 1.43 | 0.51 | 0.04 |
| elaborate | 0.03 | 0.90 | 0.01 |
| check | 0.02 | 0.14 | 0.00 |
| write | 0.00 | 0.01 | 0.00 |
| stock | 8.63 | 43.00 | 4.37 |
| **speed** | | | |
| geomean of stock over ours | 10.4x | 16.4x | 33.2x |
| **interpreted core tactics** | | | |
| modules | 14 | 89 | 21 |
| runs | 28 | 207 | 105 |
| instructions (G) | 0.39 | 12.27 | 1.41 |
| share of elaboration (%) | 11.9 | 3.0 | 2.7 |

`bench/file-build/standin_causes.py OUT` classifies a board's failed stand-ins by the construct of the constant stock's export mentions that our build of an import does not make, weighted by the modules each one blocks.

The pinned board's stand-in failure classification counts each failed root and its blocked descendants; these are diagnostic populations, not predicted gains in own-import builds:

| construct | failed roots | roots and blocked descendants |
| --- | ---: | ---: |
| Aeneas CoInd application type mismatch | 1 | 172 |
| nested `_proof_N` references | 11 | 133 |
| CompStark ProgWords application type mismatch | 1 | 33 |

Sparse-helper naming and metadata clear both sparse-case stand-in roots and the `reduceQuery.match_12` matcher root; unlocked descendants are reflected in the retained module comparisons. Failed stand-in weights describe the remaining graph rather than predicted own-import gains. Source-defined macro execution remains a deferred compiler/evaluation gap, independently of the imported-core macro definition fix; the retained successful `Packed.Unrolled` source build and its batch07 regression remain separate evidence.

The `fbb16` own-import outputs contain 37 visibility differences (8 CompPoly, 29 CompStark): 19 realization or auxiliary-context forms, 17 syntax/private-inductive forms in `CompStark.Poseidon2.Unrolled`, and the `CanonicalEuclideanDomain.remainder_is_canonical` projection form. The realization class includes public equation lemmas expected as axiom views and private argument pushers expected absent. Syntax and inductive generation require their own export rules. Public computational `SubproductTree.below` and `brecOn` declarations account for a separate construction gap behind 30 modules in this board. The nested-proof class includes both private proofs and public generated declarations: `CompStark.Fri.foldRange._proof_1`, for example, is public and exported as an axiom. A suffix alone cannot justify accepting a difference.

The branch-sensitive realization correction was checked with an incremental debug compile at `5a2723ba` plus the subsequently landed `e1b8871b` Nat-offset patch and the export correction; no overflow checks were disabled. Its four-module source-import fixture matches every public name and form read from separately compiled Lean 4.35 modules: 17 constants, 13 original theorem proofs and zero original axioms. An independent four-module `Native64x4`/`LawfulBEq` closure checks 268 constants and 159 original theorem proofs with zero original axioms; all four remain own-import builds. `Native64x4` visibility differences fall from 11 to zero and its local public-interface check returns to passed; its 46 classified private-proof differences remain in the exact diagnostics. `LawfulBEq` retains its public `_proof_3`/`_proof_2` naming and body differences; `Native64x4Defs` retains generated decidable-equality helper/body differences. A tactic-bodied proposition-valued fixture definition also exhibited stock `_proof_2` versus native `_proof_1`; the export fixture uses a direct reserved-lemma reference to isolate branch visibility, and that helper-generation difference is not accepted. The initial debug overflow run remains recorded under `speed/export-forms/native-branch-correction`; the successful retry and full comparisons are under `native-branch-checked`. The pinned batch02 restores all four affected public-interface checks; its full diagnostic comparisons remain separate from compatibility evidence. Import-access and extension coverage remain unchecked, and no compatibility chain is reported passed.

The public-path exposure fixture was checked at `01f54d3a` plus the exposed-body query correction with an incremental debug build, matching meta-image build and two ownership unit tests. All six source modules have checked own-import chains; their six constants include four original theorem proofs and zero original axioms, with explicit vacuous local checks on the three empty intermediary modules. All four public names and forms match the independently compiled Lean 4.35 fixture. The private-import path produces `_private.CompStark.Merkle.Packed.0.OwnershipFixture.privateBump.eq_1`, while the public path produces `OwnershipFixture.publicBump.eq_1`. Evidence is retained under `speed/export-forms/exposure-focused-native` and `exposed-body-oracle`; no whole-board gain or full compatibility verdict follows from this focused check.

The nested-realization correction was checked at `cbe6a9f0` plus its source patch with an incremental debug build and the identical pinned meta image. Its exposed List and hidden Nat recursion fixture checks 18 constants and ten original theorem proofs with zero original axioms; every public name/form matches the ten-entry independent Lean 4.35 snapshot, and the private matcher helpers remain absent. The standalone `CompStark.Hash.Sponge` check retains 21 constants and 13 original proofs with zero axioms, clears all three visibility differences and passes local public-interface, declaration-content and parser evidence. The standalone `CompPoly.Data.Fin.BigOperators` check retains 126 constants and 117 original proofs with zero axioms and clears its three visibility differences; its existing public auxiliary, type and content differences keep its interface different. Sponge retains its private argument-pusher universe diagnostic and reducibility-record difference. Full compatibility is not certified.

## Compatibility contract

`OUT/status.jsonl` keeps `equivalent`, `renamed` and `firstDifference` as differential results. A built module also records `kernelCheck` (status and local constant count), `kernelOwnImports` (a loaded kernel, accepted local constants and recursively checked own imports), local `compatibility` evidence, and `compatibilityChain`. Stand-in measurements cannot pass the own-import milestone. A module with no constants has a vacuous local kernel check; it belongs to a checked chain only when the kernel base and every own import are checked. Records without explicit evidence are unchecked; equality or a successful build never supplies missing evidence.

`proofChecks` records the original theorem declarations whose proof bodies the kernel accepted and lists original `Kind::Axiom` declarations separately as assumptions. The full per-theorem names and export forms are in `M.checks.json`; the status line carries their counts. Exporting a theorem as an axiom changes only the importer's visibility view: the driver submits the original `Kind::Thm` and value to the kernel, and `M.bin` retains that original proof. Identical kernel redeclarations require identical source proof bodies; a changed proof cannot reuse the earlier verdict. `kernelImports` identifies each direct import as an own output, a stock stand-in or an external dependency in the trusted stock base, with each project import's own-chain verdict. External dependencies are a declared trusted base, not proofs rechecked by this run. Missing proof-check provenance cannot count as a milestone pass.

`python3 bench/file-build/kernel_base.py MODULES SOURCE OUT TARGET...` writes `kernel-roots.txt` and `kernel-imports.json` for a focused stock-dependency diagnostic. It selects the targets and their source imports, collects their trusted stock dependencies, and rejects any trusted transitive import reaching a source module, including an unselected source descendant. Unused downstream source importers do not expand the trusted base. Export these roots with `leapexport --export-unsafe` before building the selected sources; preserve the manifest with the kernel input. This declared stock trust does not certify an own-import project chain.

`elab/meta-reducibility-standin-regress.sh BIN CORPUS OUT` checks numeric `fieldSize` unfolding after a rejected dependency is replaced with its kernel-checked stock stand-in. The fixture rejects `True.intro : False`, checks the target’s original theorem proof, compares its exported axiom form with independent stock output, and requires the unwanted `fieldSize.eq_1` to remain absent. Its trusted-base manifest excludes every owned source module. The resulting one-constant/one-proof measurement is explicitly on stock stand-ins with an unchecked compatibility chain; it is separate from the own-import reducer fixture and does not certify the original complete Quintic module.

Realization records carry the declaration they are generated for and the exported form of their creation context. The exported view combines `addDeclCore`'s creation context with reserved-name lookup through Lean's `allRealizations`: reserved realizations escaping an asynchronous theorem proof expose original constant info. Nested realization branches merge public constants with their exported views intact; private reserved helpers escape through `allRealizations` with original constant info. Main-branch realizations retain the creation view. This distinction follows the elaboration branch, not whether the realized declaration belongs to a local or imported module. Private helpers and theorem axiom views require the context of that lookup. Matcher-helper reserved lookup strips the private helper prefix before consulting matcher metadata; helpers belonging to a private matcher remain absent. Matcher congruence equations use the original matcher parent for reserved lookup. Pending auxiliaries retain this form until the file commits them. Lookup merges visible ownership paths, including independent realizations, rather than letting the first owner's absent or weaker view mask another import. All forms share the original constant and proof submitted to the kernel. Exposed-body queries use the current environment's public import paths and every independent realizing owner; `import all` grants private access without re-exporting that access.

`M.checks.json` retains the full differential result (all missing, extra and differing declarations, metadata records and hygienic renamings), the compatibility checks, actual output visibility and ordered parser entries. `publicInterface` compares all exported declaration names and forms (`AsIs`, `Axiom`, `Absent`), universe parameters, types, safety and exposed content, under the same hygienic renaming. A declaration exported as an axiom is compared in that form, while `declarationContent` also checks the full non-theorem bodies, recursor rules and private computational declarations. These checks use structural equality: `different` identifies a difference requiring investigation, not a proof that two terms are definitionally unequal.

The only declaration differences classified as `private-proof-only-in-captured-exports` are safe theorems explicitly absent from the public export, unreferenced by any declaration type, non-theorem body, recursor rule, captured metadata record or parser entry on either side. The check requires parser evidence and examines full reports, not the first difference or a name suffix. Their proof bodies may be used by other theorem proofs, which the kernel checks independently. This classification changes only the separate declaration-content evidence; it never removes a differential mismatch or changes an existing regression gate. Absent definitions, opaque bodies, matchers and recursors remain computational content. Missing public equation lemmas and public generated `_proof_N` declarations remain public-interface differences.

`elaborationRecords` compares the entire captured JSON multiset, with multiplicity and the established hygienic renaming; it does not discard registrations referring to auxiliaries. `parserEntries` separately compares ordered exported tokens, node kinds, categories, parser declarations, priorities and scopes. Source-header import-access agreement (`public`, `all`, `meta`) is unchecked because the build uses the stock import layout. Completeness of `TermElab`'s selected persistent-extension exports is also unchecked. Consequently even exact differential agreement cannot establish full compatibility until these coverage obligations have explicit evidence. Local checks on a stand-in measurement remain useful diagnostics but cannot certify an own-import chain.

The board displays kernel evidence and each compatibility component independently of exact/hygienic equivalence and retains instruction comparisons over the same equivalent-module population. Compatibility-chain aggregation propagates differences and missing evidence through imports. `python3 -m unittest discover -s bench/file-build` checks that missing certificates, unchecked kernel chains and stand-in measurements cannot be counted as milestone passes; Rust tests in `build::compat` cover public generated declarations, proof references from types/computation/registrations, visibility, metadata multiplicity and parser ordering. `elab/realizations-regress.sh BIN CORPUS OUT` checks a four-module own-import diamond, every fixture public name and export form against the separately compiled Lean 4.35 oracle in `elab/realizations-regress/stock-forms.jsonl`, private absence, original theorem-proof provenance and explicit unchecked coverage. The fixture exercises imported and local equations, asynchronous theorem proofs, synchronous proposition-valued definitions and `Elab.async=false`; `StockForms.lean` reads the public forms of the stock-compiled fixture modules. Name/form agreement alone does not establish type, value or metadata compatibility. Ownership unit tests check ordinary and `import all` views and the merge of independently realized forms. `elab/exposure-regress.sh BIN CORPUS OUT` checks a six-module own-import chain against a complete independent stock public-name/form snapshot: a privately imported exposed definition receives a private equation name, while the public path retains a public equation name. The fixture preserves the stock source import graph and retains original private theorem proofs; import-access and extension coverage remain unchecked. `elab/nested-realizations-regress.sh BIN CORPUS OUT` checks the matcher equations and splitter created inside a well-founded argument-pusher realization against the complete independent stock public-name/form snapshot, including absent argument pushers and hidden-definition equation proofs. Its source snapshot and certificates retain original theorem proofs; it does not certify complete compatibility.

`elab/congr-realizations-regress.sh BIN CORPUS OUT` checks congruence theorem export forms through a two-module own-import chain against a complete independent Lean 4.35 public-name/form snapshot. Reserved congruence names require their parent to exist in the public environment: an axiom view counts, an absent private definition does not, and a raw private inductive constructor exported as `AsIs` does. Synchronous and asynchronous proof contexts retain their distinct export forms. Original congruence and source theorem bodies are kernel-checked; complete compatibility remains unchecked.

`elab/equation-realizations-regress.sh BIN CORPUS OUT` checks matcher equations and splitters realized while constructing equation statements and proofs through a two-module own-import chain. All public names and forms are compared with an independent stock snapshot, including synchronous outer equations exported as axiom views and their nested matcher helpers exported as original constants. Original theorem proofs are kernel-checked; source import access and extension coverage remain unchecked.

## Shared validation

Changes land after a relevant compile or type check and targeted tests, including an own-import chain when import behavior changes. Debug and incremental builds are sufficient where they exercise the changed path. Full corpus checks are post-merge measurements, not per-worker merge prerequisites; original proof checking, hidden-target isolation, exact differential diagnostics and retained-pass comparisons remain required.

The board owner coordinates one shared validation batch at a time within one memory-capped heavy slot. A batch coalesces landed commits, pins one integrated `origin/main` SHA, builds once, and reuses that binary for term declarations, verification declarations and whole-file builds, serially; `board.py` and `standin_causes.py` report the file-build results. Main advancing does not restart the batch or trigger another worker release build. Workers continue implementation and focused checks while the shared run executes. The single shared lane applies to full integrated suites; focused tests need no global mutex. Each worker runs at most one heavy focused job at a time with bounded compilation parallelism.

Each batch reports the tested SHA, complete result populations, retained-pass deltas, full exact/hygienic diagnostic changes, failed stand-in roots and blocked descendants, and newer commits outside that tested revision. The next accumulated revision is selected after the active batch finishes. Useful running batches finish; redundant queued full runs are cancelled. A regression belongs to its change owner, who fixes it promptly or adds a revert commit. The `fbb16` blockage of the formerly built non-equivalent `CompStark.Fs.BatchSimulate` remains an explicit comparison case until resolved.

Stock elaboration metadata snapshots retain the exporter revision and are versioned independently of completed batches. A registration-export refresh preserves module indexing and every existing record, with multiplicity, before adding captured record classes. The batch records its metadata input path and manifest hash; earlier snapshots and comparisons remain available.

## The parser

`elab/src/parse/` ports Lean 4.35's parser: the combinators natively, and every parser, builtin or declared by a module, read from its definition in the environment. The builtin categories and tables are rebuilt by replaying the registrations of Lean's builtin initializers in initialization order. Its reference is stock's parse of every file of the three projects: `file-build/parse.sh PROJECT OUT` writes `ParseExport.lean`'s builtin state and imported parser entries, and per file `ParseDump.lean`'s trees with their source information and the user instructions `parseCommand` took. `leap-elab parse-diff OUT PROJECT=ROOT=ENV...` parses every file with leap's parser in the environment snapshot ENV and compares each command's tree with stock's, the rebuilt builtin tables with stock's, and the instructions with stock's parse. With `--stock-state-scaffold` it applies the parser-state change stock's elaboration of each command made, measurement scaffolding until the elaborator registers a file's own syntax.

Source-defined macro declarations and parser/macro registrations are retained in engine outputs. Executing a newly built macro in the current file or an own import requires the deferred compiler/evaluation layer: `Meta.expand` dispatches executable IR from imported images. This execution gap is distinct from elaborating a generated macro definition whose body uses an imported core macro; retaining definitions and registrations alone does not certify execution. Failure diagnostics for source-defined macro invocations remain blockers in the board.

A parser written in Lean (a `Parser` around a function of its own, like Mathlib's superscripts, or one whose definition is beyond the evaluator) runs on the meta layer from its dependency's IR, applied to our parsers where it takes parsers. `leap-elab parse-stage PROJECT EXPORT META STOCK OUT` measures the parse stage as the build runs it, with no stock state: the environment and the parser state start from the dependencies alone, each project module is parsed with the parser state its imports (our outputs) and its commands so far leave, every command is elaborated and its parser effects applied, and each command's tree and parser-state change are compared with stock's. `OUT/parse-stage.jsonl` has a line per module: identical, different, or blocked by the first command whose parser-state change the elaborator does not make yet (in the module or upstream).
