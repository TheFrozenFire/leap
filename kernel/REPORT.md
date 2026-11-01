The checker is an independent Rust implementation of the Lean 4 kernel language for lean4export NDJSON format 3.1. All checking and reduction logic runs in Rust. The executable does not invoke Lean, a compiler, or another proof checker. Dependencies provide JSON parsing, arbitrary-precision natural numbers, integer arithmetic, and hash tables.

Build with Rust 1.88 or newer and Cargo:

```sh
./build.sh
```

Run an export through the Arena interface, or supply standard input directly:

```sh
IN=/path/to/export.ndjson KERNEL_THREADS=16 ./run.sh
./target/release/independent-kernel < /path/to/export.ndjson
```

`KERNEL_THREADS` defaults to the available processor count. The program writes diagnostics to stderr, leaves stdout empty, and returns `0` for an accepted export, `1` for a rejected export, or `2` for an unsupported compiler-backed reduction. The scripts work from another directory, preserve caller-relative input paths, and build into the location used by `run.sh`, including when `CARGO_TARGET_DIR` is set.

Names preserve their string and numeric components structurally. Names, universes, and expressions are interned; sparse and arbitrarily large input tags do not require large sparse arrays. Expressions use de Bruijn indices in stored binder bodies and fresh local variables during checking. Capture-avoiding substitution is memoized, and beta reduction instantiates consecutive binders simultaneously.

Universe comparison reduces levels to maxima of variable-plus-offset expressions. Conditional `imax` expressions split on whether relevant parameters are zero or successors; comparison covers every assignment rather than sampling universe values. The checker validates declared universe parameters and the number of universe arguments supplied to constants.

Conversion implements beta, delta, zeta, and inductive reductions; proof irrelevance; function, structure, and unit-like eta; rule K; quotient computation; and the Nat and String literal extensions. Definition hints control unfolding order. Projection reduction avoids evaluating discarded structure fields. Proof-only propositional structures can be expanded through their permitted proof projections. Equality caches store individual expression pairs, without taking a transitive closure.

Inductive checking validates parameter uniformity, constructor result types, field universes, strict positivity, and mutual groups. It constructs motives, minor premises, recursor types, and computation rules independently, then checks the exported package against those results. Nested inductives are transformed into an auxiliary mutual group and restored afterward. Generated and restored computation rules are checked for type preservation. Quotient declarations are checked against independently constructed signatures, including the required Eq signature. Exported metadata never supplies unchecked reduction rules.

Input is parsed incrementally. Before a declaration enters a checking batch, its dependencies must already exist, preventing forward references or self-reference through the batch environment. Workers share immutable term prefixes and use private scratch arenas and checking caches. Scratch data is reclaimed after each declaration. Inductive packages are checked at batch boundaries.

The source is divided among `parse.rs` (input and scheduling), `term.rs` and `arena.rs` (term storage and substitution), `universe.rs` (level comparison), `check.rs` (typing and conversion), `inductive.rs`, and `quotient.rs`. `env.rs` preserves declaration and name identity; `error.rs` distinguishes rejection from unsupported features. See `NOTICE` and `LICENSE` for attribution to the official Lean kernel algorithms used as references.

Validation on the supplied resources:

- `cargo test`: eight tests passed, covering substitution scope, worker isolation, universe conditions, name identity, forward references, function eta domains, large tags, and proof-only recursor reduction.
- `cargo fmt --check` and `cargo clippy --all-targets -- -D warnings`: passed.
- `python3 tests/arena.py`: all 226 Arena tests passed within their configured timeouts: 128 required accepts, 72 required rejects, and 26 cases allowing either result. This includes all tutorial, bug, miscellaneous, corner-case, and performance exports.
- Clean builds and runs passed using only the manifest, lockfile, Rust sources, and scripts, including a path containing spaces and an external working directory.
- CLI smoke checks verified rejection, unsupported-feature exit status, empty stdout, and that diagnostic text cannot spoof the unsupported-feature status.

Final corpus checks all returned `0`:

| Corpus | Threads | Declaration groups | Elapsed time | Peak resident memory |
| --- | ---: | ---: | ---: | ---: |
| init | 1 | 58,170 | 59.55 s | 1.03 GiB |
| init | 16 | 58,170 | 26.75 s | 1.47 GiB |
| std | 1 | 101,286 | 127.51 s | 1.96 GiB |
| std | 16 | 101,286 | 58.82 s | 2.38 GiB |
| cslib | 16 | 383,976 | 234.63 s | 7.93 GiB |

These are observed wall times on the supplied machine; some verification jobs ran concurrently. The corresponding Arena timeouts are 500 seconds for init, 590 for std, and 1,800 for CSLib. The two largest list performance cases completed in 65.41 and 46.64 seconds, below their 390- and 260-second limits. Mathlib was not run, as permitted by SPEC.md; CSLib provided an additional 2.3 GB corpus check.

The intentional feature policy is narrow: requests to execute `Lean.reduceNat` or `Lean.reduceBool` on a constant return `2`, since their compiler code is absent from the export and is outside the independent type-theory checker. Merely declaring `Lean.trustCompiler` does not cause a decline. Unsafe and partial declaration exports are rejected, following the policy explicitly permitted by the Arena tutorial. There are no other deliberately omitted kernel-language features or fixed term-count, reduction-fuel, or corpus-size limits.

To rerun the Arena tests, the generated exports must be present under `resources/arena/_build/tests`, and the Python runner needs PyYAML. Build and runtime operation do not require the resources directory.
