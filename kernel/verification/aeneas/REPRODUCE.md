# Reproducing the Aeneas Extraction and Unified Lean 4.36.0-rc2 Refinement Workspace

`kernel/verification/refinement/` is the unified Lean `v4.36.0-rc2` Lake workspace that builds the Aeneas-extracted Rust kernel (`Kernel`), the verified metatheory and Lean value kernel (`Metalean`, required by relative path `../metalean`), and the handwritten proofs (`LeapRefinement` and `Layered`) together without modifying `kernel/verification/metalean/`.

- Generated output lives strictly under `kernel/verification/refinement/generated/` (marked `generated/** linguist-generated=true` in `kernel/verification/refinement/.gitattributes`).
- The two proof libraries live under `kernel/verification/refinement/src/` and `kernel/verification/refinement/layered/`.

## 1. Toolchain pins

- **Rust toolchain (for Charon):** `nightly-2026-09-17` (`rustc 1.100.0-nightly`) with components `rustc-dev`, `llvm-tools`, `rust-src`, and `miri`:
  ```bash
  rustup toolchain install nightly-2026-09-17 -c rustc-dev -c llvm-tools -c rust-src -c miri
  ```
- **Charon:** `zksecurity/charon-pp` branch `leap-kernel` (`charon 0.1.308`).
- **Aeneas:** `zksecurity/aeneas-pp` at `2b744668` with `simplify_duplicate_calls` disabled to preserve individual allocation and host-call occurrences.
- **Lean + Mathlib:** `leanprover/lean4:v4.36.0-rc2` with Mathlib `v4.36.0-rc2` (matching `kernel/verification/metalean/lean-toolchain`).

## 2. One-command extraction and build

Run on a VM (never on the host; run at most one `aeneas` process at a time on a 15 GB VM):

```bash
kernel/verification/aeneas/extract-refinement.sh --mode=whole
cd kernel/verification/refinement
lake build LeapRefinement Layered ReleaseAudit
```

The script extracts the pinned Rust commit with `-Coverflow-checks=no` and zero Rust patches. Use `--commit=<sha>` to select another revision.

## 3. What `extract-refinement.sh` produces

1. Stages the Aeneas Lean backend into `kernel/verification/refinement/.lake/aeneas`, applies `patches/03-aeneas-pp-lean436.patch`, aligns its `lean-toolchain` and `lakefile.lean` Mathlib pin to `v4.36.0-rc2`, and removes its stale `lake-manifest.json` so Lake resolves one shared `v4.36.0-rc2` Mathlib across `Aeneas`, `Metalean`, `Kernel`, and `LeapRefinement`.
2. Runs `translate.sh --mode=whole --fix-codegen --keep-templates` (Charon → Aeneas → `normalize-image.py` factoring the 178-definition `nbe` mutual block).
3. Copies `Types.lean`, `Funs.lean`, both external declaration templates, and `Monotonicity.lean` into `kernel/verification/refinement/generated/Kernel/` and checks the templates against the reviewed external declarations and models.
4. Records the exact commit, patch digests, source digest, generated digest, Charon version, Aeneas revision, and Lean toolchain in `kernel/verification/refinement/generated/Kernel/Generated.stamp`.

## 4. Patches in `patches/`

| Patch | Target | Purpose |
| --- | --- | --- |
| `01-rust-unblocking-rewrites.patch` | `kernel/src` (disposable archive) | 15 local Rust rewrites eliminating Charon/Aeneas extraction errors on the M1–M3 slice. |
| `02-parse-worker-factoring.patch` | `kernel/src` (disposable archive) | Factor `parse.rs` worker closure into `worker_entry`/`worker_loop`, `claim_range`, and `settle_worker_outcome`. |
| `03-aeneas-pp-lean436.patch` | `aeneas-pp/backends/lean` | 5-line Lean `v4.36.0-rc2` + Mathlib `v4.36.0-rc2` port. |
| `04`–`07` | `aeneas-pp` (optional upstream) | Equivalent to `--fix-codegen` in `normalize-image.py` (`DerefVec`, duplicate parent clause, `IntoIter.next_back`, `Dyn` universe). |
