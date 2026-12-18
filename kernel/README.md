# leap-kernel

`leap-kernel` is a fast Lean 4 kernel in safe Rust with a [machine-checked proof of soundness and consistency](verification/README.md) for its typed checking engine.

- **Soundness:** Under the documented assumptions, every safe declaration the checking engine accepts is derivable in [metalean](https://github.com/intgrah/metalean)'s typing rules.
- **Set-theoretic model:** Assuming a strictly increasing infinite sequence of inaccessible cardinals, every typing and typed equality derivable in metalean holds in every set-theoretic model of a well-formed environment under every valuation satisfying the context (in particular, every provable proposition is true in the model), and the consistency proof constructs such a model for each accepted dependency-closed part using only Lean's three standard axioms.
- **Consistency:** Under the same documented assumptions (plus inaccessible cardinals), if every accepted safe axiom is one of Lean's three standard axioms, the accepted environment is consistent and cannot prove `False` (`Leap.Statement.kernel_consistent`, with multi-process companion `Leap.Statement.MultiProcess.kernel_consistent`).
- **Speed:** In the [Lean Kernel Arena](https://arena.lean-lang.org/)'s published Mathlib results (2026-12-17), it runs in 81.6 s virtual CPU time (36.2 s wall time on 4 threads, 3.2 GB peak memory), 25× faster in virtual CPU time than the official Lean 4.35.0 kernel (33.5 min, 9.9 GB) and about 7× faster than any other checker with a soundness or consistency proof on that run.
- **No speed trade-offs:** The proof verifies this same optimized production engine (NbE with hash-consed values, memoized evaluation and conversion, schema-checked native `Nat` arithmetic, and parallel checking pools) rather than a slower reference checker, and `./build.sh` builds it with profile-guided optimization.
- **Reader scope:** As a deliberate prioritization, the standalone `lean4export` NDJSON reader and export checking path are outside the proof because we verified the typed kernel interface that the Leap toolchain actually uses first.

## Theory

[Lean4Lean](https://arxiv.org/abs/2403.14064) ([digama0/lean4lean](https://github.com/digama0/lean4lean)) posed key metatheory conjectures for Lean 4 and noted that nested inductives and structure eta made Carneiro's 2019 soundness proof no longer directly applicable.

Upstream [metalean](https://github.com/intgrah/metalean) had already proved diagonal definitional inversion, unique typing, weak-head subject reduction, and set-model consistency for non-nested mutual inductives with zero `sorry`s.

Building on metalean with zero `sorry`s, Leap adds a substantial extension of the domain-model soundness proof and set model to nested inductive types (across `Type u`, `Prop`, and `Sort u`) and generalized structure eta. Upstream's inversion and unique-typing proofs carried over almost unchanged, while weak-head subject reduction was extended to the new rules.

Every safe inductive block accepted by the Rust engine is covered by the consistency theorem. See [verification/README.md#theory](verification/README.md#theory) for the Lean theorem snippets, full breakdown, open questions, and narrow admission corner cases.

## Relation to other verified checkers

Verified Lean 4 kernels follow two main proof strategies. [con-leche](https://github.com/leanprover/con-leche) and its ports ([con-ron](https://github.com/leanprover/con-ron), [con-agua](https://github.com/leanprover/con-agua), and [con-panqueque](https://github.com/flamingoponderado/con-panqueque)) prove directly that accepted declarations have a set-theoretic model, bypassing an abstract typing judgment.

Those checkers also verify their `lean4export` parser over the input bytes (with file reading and worker scheduling assumed or left to a small trusted driver or harness), and `con-agua` verifies its emitted x86-64 assembly to remove `rustc`/LLVM and the Lean runtime from its trusted base.

[Lean4Lean](https://github.com/digama0/lean4lean) and [metalean](https://github.com/intgrah/metalean) instead go through a formal typing judgment and its metatheory, laying the groundwork `leap-kernel` builds on. `leap-kernel` follows this second approach, extends metalean to nested inductives and generalized structure eta, and puts that proof on a mature, fast production kernel in safe Rust that checks real Lean projects such as Mathlib.

## Usage

```sh
./build.sh                                          # profile-guided release build
IN=export.ndjson KERNEL_THREADS=4 ./run.sh          # check an export
cargo test --release                                # unit tests
python3 tests/regress.py                            # regression oracle
python3 tests/threads.py                            # same output with one checking thread and several
```

The command-line checker reads a [lean4export](https://github.com/leanprover/lean4export) NDJSON stream on standard input and exits 0 to accept, 1 to reject, 2 to decline, or 3 on startup errors or panics.

Unsafe and partial definition records whose `all` list names several constants form one mutual block (like `Declaration::MutualDefinitions`), with their records following each other consecutively in `all` order. Safe definition records sharing an `all` list are separate declarations, as in Lean.

The tests require Python 3.10+ and the stock Lean toolchain installed by `elan toolchain install "$(cat verification/refinement/lean-toolchain)"`. Both `cargo test` and the regression oracle cache generated inputs under `target/fixtures/`. The PGO build uses the same toolchain to export `Init.Prelude`, while an ordinary `cargo build` needs only Rust.

| Path | Contents |
| --- | --- |
| [`src/`](src) | The checker: ingest, term store, NbE evaluator and conversion, inductive types, quotients, and parallel checking |
| [`verification/`](verification) | Machine-checked Lean 4.36.0 soundness, set-model, and consistency proof for the typed checking engine, with zero `sorry`s |
| [`verification/metalean/`](verification/metalean) | [metalean](https://github.com/intgrah/metalean) (Apache-2.0, copied at `8b370d94`), extended here with nested inductives and generalized structure eta |
| [`tests/`](tests) | Regression oracle (Arena, con-leche, soundness witnesses, `deviations.tsv`) and multi-thread equivalence tests |

The kernel does not have to match Lean's kernel exactly: the goal is a kernel that is sound, complete and practically as powerful as Lean's. Being stricter than Lean on inputs no elaborator produces is fine; rejecting anything real code needs is not.

## Bootstrap images and frozen bases

The `leap_kernel::snapshot` module persists and maps committed module-artifact replays (`write_bootstrap`, `load_bootstrap_mapped`, `load_bootstrap_mapped_root`) and shares immutable base states across sessions in memory (`freeze`, `thaw`). Base file names are keyed by the kernel build's ABI fingerprint.

The binary format stores fixed-width little-endian arrays, offset-based pools, a dense declaration index, and precomputed open-addressing tables hashed with `leap-splitmix32-v1`. Loading validates the header, section bounds, widths, table capacities, and replay registry, then reads aligned slices via safe `bytemuck` APIs on a little-endian host with no per-object decoding or rehashing at load time.

- **Storage boundary:** `storage::Base` and `storage::Map` form the boundary for translation and proofs. A base denotes an immutable sequence whose references stay valid for its lifetime, arenas append above the base, forks share the base with independent mutable suffixes, and mutable map entries or deletions shadow the base.
- **Lazy decoding and evaluation:** Pages decode on first access (names, declarations, and literal payloads). The evaluator borrows contiguous slices for ordinary frozen terms and falls back to packed records on a miss.
- **Proof coverage:** The soundness proofs cover storage usage and snapshot load/write code under the documented file, mapping, host, and artifact-provenance rules (undisturbed staging files, byte-stable mapped backing, and matching bytes from an earlier commit or write; see [base assumptions](../lab/ideas/kernel-soundness/stateful-layer-premises.md)).

## Typed declarations

The typed Rust API submits declarations directly through kernel handles without export indices or JSON:

```rust
use leap_kernel::{
    declaration::{Declaration, Safety, Signature}, env::Hints,
    parse::Input, term::{Node, Univ},
};
use std::num::NonZeroUsize;

let mut input = Input::new(NonZeroUsize::MIN);
let name = input.str_name(0, "PropAlias");
let one = input.level(Univ::Succ(0));
let ty = input.node(Node::Sort(one));
let value = input.node(Node::Sort(0));
input.declare(Declaration::Definition {
    signature: Signature { name, params: vec![], ty },
    value, hints: Hints::Abbrev, safety: Safety::Safe,
})?;
input.flush()?;
```

- **Handles and terms:** Names, expressions, and universe levels are interned on an `Input` (anonymous name is `0`, zero universe is `0`) and stay valid while referenced. Binders use de Bruijn indices, and elaborator metadata does not affect kernel expressions.
- **Declaration kinds:** `Declaration` covers axioms, definitions (with hints and safety), theorems, opaque constants, inductive blocks, and the four quotient primitives. Inductive blocks validate the whole mutual package and generate all recursors (including nested ones), so callers cannot submit raw constructors or recursors.
- **Queuing and flush:** `declare` queues safety, dependency, scope, and typing checks shared with the NDJSON path, and `flush` finishes queued checks and reports the first error in submission order. Candidates enter the environment before checking, so after an error roll back an active checkpoint or discard the input. Typed declarations never rewind generated terms.
- **Structured diagnostics:** `KernelException` returns expression handles imported into the returning input, retaining source binder handles on local entries and let mismatches while keeping kernel syntax nameless. `Error::provisional_constants()` returns provisionally installed signatures (including nested auxiliaries). `KernelException::Other` preserves Lean 4.35's message text, while the CLI adds declaration and line prefixes separately.

### Checkpoints, rollback, and handle lifetimes

`checkpoint` finishes earlier checks and opens a nested transaction over the accepted prefix, closed innermost first with `commit_checkpoint` or `rollback`. Committing folds declarations into the enclosing transaction, while a failed transaction rejects further declarations, checkpoints, and flushes until rolled back.

Rollback joins all workers, discards queued jobs, restores environment state and journals without copying or scanning the base environment, resets value stores and scratch caches, and leaves the enclosing transaction active. Do not retain storage forks or environment snapshots across transaction operations.

- **Preserved handles:** Handles created before a checkpoint survive `declare`, `flush`, freezing, cache resets, and rollback (including handles created immediately before the checkpoint). Handles created after the checkpoint are invalidated and their IDs may be reused, so callers must clear memo entries for them.
- **Copy names on rollback:** Rollback forgets module-view copy names minted by `Input::declaration_name` (even those minted before the checkpoint) so display names resolve to themselves again. Mint copy names again after rolling back.
- **Identical redeclarations:** Re-submitting an identical typed declaration (same kind, safety, universe parameters, type, body, hints, and inductive group order) is accepted without re-checking or incrementing the declaration count. Partially matching blocks or differing fields error, and the NDJSON reader rejects all duplicates.

## Import roots

An import root represents the environment a running Lean program creates with `importModules` or `mkEmptyEnvironment`. Each root uses its own `Input` (empty or loaded from a dependencies bootstrap image), imports the relevant build-module sections, and enters a root view with a partial-axiom mask whose checkpoint is never committed.

A root input publishes nothing (`write_bootstrap`, `freeze`, module-artifact commits, and the export reader all refuse it) and declares only inside its view. Protected spellings and fixed builtin names always receive fresh copy names in a root view rather than occupying their exact keys, so root-declared types never hijack builtins while imported builtins keep their exact keys. Root quotient primitives are copies as well and resolve `Eq` through the root's view, matching stock Lean.

The elaborator runs each root's kernel in its own worker process, started at the root's first check and closed when its module finishes. A root can only import dependencies and build modules already loaded in that process.
