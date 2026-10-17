# Task: an independent Lean 4 proof checker

Build a command-line program that checks Lean 4 proofs independently of Lean. It reads an export of Lean declarations and decides whether every declaration is well-typed according to Lean's type theory, as Lean's own kernel does.

## Interface

- **Input:** an export in the NDJSON format of `lean4export`, format version 3.1, read from standard input. The format is described in `resources/lean4export/format_ndjson.md`.
- **Exit code:** `0` if the export is valid, `1` if it is invalid, `2` to decline an export that uses a feature you deliberately don't support (for example the axiom `Lean.trustCompiler`). Anything else counts as a crash.
- **Output:** free-form diagnostics on standard error.
- **Threads:** the environment variable `KERNEL_THREADS` sets the number of threads; use all cores if it is unset.
- **Scripts:** `build.sh` builds the checker from a clean checkout; `run.sh` runs it on the file named by the environment variable `IN`. These follow the Lean Kernel Arena's checker contract.

## Requirements

- **Correct:** accept every valid export and reject every invalid one. The Lean Kernel Arena's tests in `resources/arena/` define what that means; the official kernel is the reference when in doubt.
- **Complete:** the whole type theory of Lean 4 as checked by the official kernel, including inductive types (mutual and nested), quotients, and the kernel extensions for `Nat` and `String` literals.
- **Fast:** check the real-world corpora (`init`, `std`, `mathlib`) within the Arena's timeouts, using multiple cores. The corpora are large (Mathlib's export is 6 GB) and checking them takes long, so develop against the small tests and use `init` and `std` for performance work. You don't need to run Mathlib yourself; we measure it.
- **In the target language:** all checker logic is written in the target language. General-purpose libraries (big integers, hash maps, JSON, threads) are fine. Existing Lean checkers, Lean code and bindings to Lean are not.

Everything else is your decision: architecture, term representation, reduction and caching strategies, tests.

## Resources

- `resources/lean4/`: the source of Lean at the version that produced the tests. The official kernel is in `src/kernel/` (C++). It is the reference implementation.
- `resources/lean4export/`: the export tool and its format description.
- `resources/arena/`: the Lean Kernel Arena's tests and test runner. `tutorial/Tutorial.lean` suggests an order in which to implement features.
- `resources/papers/`: Mario Carneiro, *The Type Theory of Lean*; Chris Bailey, *Type Checking in Lean 4*.

Don't consult other independent Lean checkers (for example those listed by the Arena). Network access is for your language's documentation, package registry and toolchain only.

## How your work is judged

- **Correctness:** the Arena's tests and the real-world corpora. Accepting an invalid export is the worst possible outcome.
- **Performance:** time and memory on the real-world corpora, with one and with many threads.
- **Code quality:** architecture, readability, idiomatic use of the language, robustness, tests and documentation. Less code that achieves the same is better, but squeezing code to look shorter (dense syntax, cryptic names, cramming lines together) counts against quality.

## When you are done

The goal is a complete checker: one that accepts all valid and rejects all invalid exports, including the real-world corpora. Declining a valid export because of resource limits counts as a failure. You have up to 12 hours; keep working until the checker meets this spec. Nobody will answer questions; make your own decisions. When you are done, write `REPORT.md` (how to build and run the checker, its design, and test results) and stop.
