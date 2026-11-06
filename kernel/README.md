# leap-kernel

A fast Lean 4 kernel in Rust. It type-checks declarations in parallel and checks all of Mathlib. It is designed around normalization by evaluation instead of the official kernel's substitution, with hash-consed values and memoized evaluation and conversion. It has no `unsafe` code.

The command-line checker reads a [lean4export](https://github.com/leanprover/lean4export) NDJSON stream on standard input and exits 0 to accept, 1 to reject and 2 to decline.

```sh
./build.sh                                          # profile-guided release build
IN=export.ndjson KERNEL_THREADS=4 ./run.sh          # check an export
cargo test --release                                # unit tests
python3 tests/regress.py                            # regression oracle
python3 tests/threads.py                            # same output with one checking thread and several
VERUS=path/to/verus python3 verification/check_formal.py   # Verus proofs
```

| path | what |
| --- | --- |
| [`src/`](src) | the checker: ingest (`parse.rs`, `ingest.rs`), term store (`arena.rs`, `term.rs`, `scope_*.rs`), evaluation and conversion (`nbe.rs`), inductive types and quotients (`inductive.rs`, `quotient.rs`), parallel checking (`check.rs`); `verified_*.rs` are the parts proved with Verus |
| [`verification/`](verification) | Verus proofs (`verus/`), the script that runs them, and hand-written test inputs the unit tests embed |
| [`tests/`](tests) | the regression oracle: Arena tests, con-leche fixtures and known soundness-bug witnesses, with deliberate deviations from con-leche listed in `deviations.tsv`, and the check that their verdicts and errors do not depend on the thread count |
| [`pgo/`](pgo) | the Lean prelude export that trains the profile-guided build |

[REPORT.md](REPORT.md) has the measurements against the official kernel, the full design, and the soundness argument with its limits; [SPEC.md](SPEC.md) is the task specification the kernel was built to.
