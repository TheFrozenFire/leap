# turbo-lean

## What it is

[Th0rgal/turbo-lean](https://github.com/Th0rgal/turbo-lean): "High-performance, distributed build, verification, and counterexample tooling for Lean 4", built on [Th0rgal/lean-sys](https://github.com/Th0rgal/lean-sys). Two parts: `TurboLean`, an incremental verification oracle, and `LeanNative`, a compiler from pure Lean kernels to C99/Rust FFI, SIMD, CUDA, Metal and TPU targets.

## Claims

From the README:

- Edited theorems re-verified in about 2 ms from warm `ZygoteWorker` checkpoints; false lemmas rejected in under 1 ms on CPU SIMD, CUDA or Metal; counterexamples triaged in about 3 ns through in-process C-ABI gates.
- 298 unique `LeanNative.*` theorems audited in `AxiomAudit.lean`, 122/122 tight specs, no `sorryAx`.
- An anti-reward-hacking gate: transitive axiom checks, blocking `sorryAx`, `native_decide`, `extern`, `implemented_by` and `unsafe` bypasses, statement pinning in under 10 µs, Ed25519/BLAKE3 receipts.

## Relevance

Goals 1, 3 and 4. The verification-loop latency numbers and the verified native compilation are the claims to check first: what is measured, on which workload, and what the "verified" in the compiler covers.
