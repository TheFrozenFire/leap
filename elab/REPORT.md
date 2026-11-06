# leap-elab report

leap-elab elaborates the 991 term-mode Mathlib declarations of the [term-elab benchmark](../bench/term-elab.md) and leap-kernel checks every result against Mathlib. This report has the current scoreboard and the design.

## Scoreboard

| | leap-elab | stock Lean |
| --- | --- | --- |
| declarations passing the gate | **957** of 991 (96.6%) | 991 |
| user instructions, all 991 | **42.9 G** | 158.2 G |
| user instructions, passing declarations | 41.4 G | |

Instructions are counted in-process (`perf_event_open`, user mode, this thread) around each declaration's preamble and declaration; environment loading, the kernel check and the gate are excluded. Every declaration that elaborates passes the gate: the kernel accepts it, its universe parameters equal stock's, and its type (and value, for non-theorems) is definitionally equal to stock's.

The heavy declarations are uniformly cheaper than stock by about the same factor as the median, so the gap to stock is the engine's constant factor on the same algorithm, not a few pathological cases: instance synthesis is about three quarters of all instructions and `isDefEq` inside it most of the rest.

The declarations that do not elaborate:

| count | cause |
| --- | --- |
| 13 | auto-param arguments whose default is a tactic (`omega`, `aesop_cat`, `simp`); leap-elab runs no tactics |
| 5 | notations not implemented: `termCongr` (3), `deltaStx`, `UniqueMDiffAt` |
| 3 | structure instances with missing fields (`hom_inv_id`/`inv_hom_id` are auto-param tactics) |
| 13 | individual instance, field-notation and pattern failures |

## Design

leap-elab ports Lean 4.35's `MetaM` and `TermElabM` to Rust closely enough that elaboration takes the same decisions: the same instance is found, the same universe names are chosen, the same coercions are inserted. Where Lean's behavior depends on data the export lacks, the data is reconstructed from the environment by Lean's own rules (below).

### Terms

Names, levels and expressions are hash-consed into 32-bit ids. The environment's part of the store is a snapshot mapped from disk (nodes, per-node info, and an open-addressing table); the elaborator's part is a local table discarded after each declaration. Each node's info holds its hash, loose bound-variable range and flags (free variables, metavariables, level metavariables, level parameters, lets, projections), so traversals skip closed subterms. A direct-mapped cache sits in front of both tables. Terms are locally nameless; the local context is a persistent chain, so saving and restoring metavariable state is an undo trail.

### Meta

`whnf` (with `whnfCore`, delta, iota for recursors, quotients and matchers, projections, Nat literal arithmetic and smart unfolding), `inferType`, `isDefEq` (quick cases, proof irrelevance, lazy delta reduction, eta, eta for structures, offsets, assignment with `checkAssignment` and first-order and constant approximation), level unification and `instantiateMVars` follow Lean's code path by path, including transparency modes and the order of heuristics.

The export drops `mdata`, so the `sunfoldMatch` markers of `_sunfold` definitions are recomputed as `addSmartUnfoldingDef` places them: a matcher application is marked when it contains a recursive call whose recursion argument mentions variables bound inside it.

Assignments follow Lean 4.35's `respectTransparency` rules: implicit arguments and assignment types are compared at `.implicit` transparency, and the instance arguments of an instance being tried are instance-typed metavariables, whose assignments must keep their type at `.instances` transparency or else are synthesized. A preamble's `set_option backward.isDefEq.respectTransparency[.types] false` switches to the older behavior as in Lean.

Instance synthesis is Lean's tabled resolution: generator and consumer nodes, answer tables keyed by goals up to metavariable renaming, `removeUnusedArguments`, out-parameter preprocessing and assignment, the synthesis cache, and nested `synthPending` up to Lean's depth. Instances come from the exported discrimination tree keys and are retrieved with Lean's `getUnify`; search states are delta snapshots of the undo trail.

### Elaboration

The term elaborator ports postponement (postponed terms and delayed coercions are synthetic-opaque metavariables resumed by the synthetic-metavariable loop, with default instances), implicit lambdas, the application elaborator (named and positional arguments, expected-type propagation, out-parameters, eliminators with motives computed from the expected type), field notation and generalized field resolution, `binop%`/`binrel%` trees, coercions (`CoeT`, `CoeFun`, `CoeSort` with `expandCoe`), structure instances with defaults, anonymous constructors, pattern-matching `fun` and `let`, `▸`, `calc`, and the Mathlib notations the corpus uses (set-builder, `⊆`-family via `SubsetElabAux`, `Type*`, `Category*`, filters, `fast_instance%`).

Declarations follow Lean's command elaborator: scope commands of the preamble (`variable`, `open`, `namespace`, local attributes), section variables included as Lean includes them, universe names in declaration order with `Type*`/`Category*` names inserted where Lean inserts them, and `levelMVarToParam` on the result.

### Performance

Elaboration does what Lean does, so instructions are saved by doing each step with less work and by not repeating work, never by skipping steps that could change a decision:

- Interning goes through a direct-mapped cache before the snapshot's and the declaration's hash tables. Term traversals (instantiation of bound variables, universe parameters and metavariables, lifting, abstraction) memoize in direct-mapped tables told apart by a generation number, so starting a traversal costs nothing.
- Per declaration, leap-elab caches the instantiated types and values of constants, delta steps (they are syntactic, so terms with metavariables qualify), `whnf` and `inferType` of metavariable-free terms (free variables are never reused within a declaration), and the instance candidates of goals whose arguments are all metavariables.
- `instantiateMVars`, `whnf` and `inferType` of terms with metavariables are memoized in direct-mapped tables stamped with an assignment epoch, which changes whenever an assignment is made or undone; `isDefEq` instantiates the same subterms at every level of a unification problem.
- Instance search builds a candidate's value, with fresh universe metavariables, only when it tries the candidate; instance telescopes substitute universe parameters and bound variables in one linear pass; returning to a search state undoes and replays only the snapshot levels that differ from the current state.
- Lean's quick predicates (`isProofQuick`, `isPropQuick`) avoid type inference in proof irrelevance checks.
- `build.sh` compiles with profile guidance from the declarations 5, 15, 25, … of the corpus; on declarations outside that tenth it saves about a sixth of the instructions.

### Gate

`gate/` includes leap-kernel's sources unchanged. It reads all of Mathlib as trusted, then for each declaration checks the elaborated declaration under a fresh name plus two lemmas that fail unless its type and value are definitionally equal to stock's, and rejects universe-parameter mismatches and references to the hidden target or its auxiliaries.
