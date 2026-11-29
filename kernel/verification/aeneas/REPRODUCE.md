# Reproducing the Aeneas Extraction Probe and Lean 4.36.0-rc2 Joint Build

This directory preserves the pipeline scripts and patches used to extract `zksecurity/leap`'s `kernel/src` (pin `76c531f89adf653247f07108abf6d02053e186c7` / `origin/main` `3bd9c90e1636cb22db458e49c81e45b7161b1013`; patches also apply cleanly to `origin/main` `6a7e109286`) to a zero-`sorry` Lean slice (`Input::{declare,flush,owns_checkpoint}` + full 178-definition `nbe` mutual block) and compile it in one Lean 4.36.0-rc2 module alongside `Metalean.Checker.Value.CheckSound`.

## 1. Exact toolchain pins

- **Rust toolchain (for Charon):** `nightly-2026-09-17` (`rustc 1.100.0-nightly (923c95cdf 2026-09-16)`) with components `rustc-dev`, `llvm-tools`, `rust-src`, and `miri`:
  ```bash
  rustup toolchain install nightly-2026-09-17 -c rustc-dev -c llvm-tools -c rust-src -c miri
  ```
- **Charon:** `zksecurity/charon-pp` branch `leap-kernel` at `90d3f8dc4cce1bfc0be93af508ead6afee833492` (`charon 0.1.308`).
- **Aeneas:** `zksecurity/aeneas-pp` branch `leap-kernel` at `6ada8662aa87925b2ef5306aac1a862c5369f736` (`aeneas 6ada8662`). Keep `aeneas-pp` (not upstream `AeneasVerif/aeneas`), because `aeneas-pp` carries `Aeneas/Std/Alloc/Sync.lean` (`Arc<T>`).
- **Lean 4.36.0-rc2 + Mathlib:** `leanprover/lean4:v4.36.0-rc2` (`b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`) with Mathlib `v4.36.0-rc2` (matching `kernel/verification/metalean/lean-toolchain`).
- **Lean 4.35.0 (secondary check):** `leanprover/lean4:v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) with Mathlib `v4.35.0`.

## 2. Patches in `patches/`

| Patch | Target repo | Purpose |
| --- | --- | --- |
| `01-rust-unblocking-rewrites.patch` | `leap` (`kernel/src`) | 15 small local Rust rewrites eliminating all 13 `RUN3` Aeneas failures and 25 stdlib trait-impl errors (apply only in a disposable probe checkout; not applied on this branch). |
| `02-parse-worker-factoring.patch` | `leap` (`kernel/src`) | Factor `parse.rs` worker closure into `worker_entry`/`worker_loop`, isolate `Mutex` work-stealing into `claim_range`, and extract `settle_worker_outcome` so `submit`/`finish` translate without `submit_spec`/`finish_spec`. |
| `03-aeneas-pp-lean436.patch` | `aeneas-pp@6ada8662` | Required 5-line Lean 4.36.0-rc2 + Mathlib v4.36.0-rc2 port (`BvEnumToBitVec.lean:76`, `ScalarTac/Lemmas.lean:376-385`, run-verified). |
| `04-aeneas-pp-derefvec-explicit-t.patch` | `aeneas-pp@6ada8662` | Make `T` explicit in `core.ops.deref.DerefVec` (`Aeneas/Std/Alloc/Vec.lean`). |
| `05-aeneas-pp-dedup-parent-clauses.patch` | `aeneas-pp@6ada8662` | Deduplicate colliding parent-clause names in `src/extract/Extract.ml` (`ZeroablePrimitive` duplicate `markerCopyInst`). |
| `06-aeneas-pp-vec-into-iter-next-back.patch` | `aeneas-pp@6ada8662` | Register `DoubleEndedIterator` + `next_back` for `Vec::IntoIter` with `keepParams := [true, false]`. |
| `07-aeneas-pp-dyn-monomorphic-u0.patch` | `aeneas-pp@6ada8662` | Pin `Dyn` universe to `Type 0` in `Aeneas/Std/Primitives.lean` so discarded `Box<dyn Any>` in `worker_entry` leaves no universe metavariable. |

Note: If using a prebuilt `aeneas@6ada8662` binary without rebuilding OCaml, apply only `03-aeneas-pp-lean436.patch` to `aeneas-pp/backends/lean` and pass `--fix-codegen` to `translate.sh` / `normalize-image.py` (which applies the exact generated-Lean equivalents of `04`–`07`).

## 3. Reproducing `RUN3` (unmodified `origin/main` full-crate extraction)

Run on a VM (never on the host); allow ~15 minutes and ~6 GB RAM (run only one `aeneas` process at a time):

```bash
export CHARON=/path/to/charon
export AENEAS=/path/to/aeneas
export PATH="/path/to/nightly-2026-09-17/bin:$PATH"
export LD_LIBRARY_PATH="/path/to/nightly-2026-09-17/lib:${LD_LIBRARY_PATH:-}"
export CARGO_TARGET_DIR=/tmp/target-run3

DEST=/tmp/out-run3 LLBC=/tmp/target-run3/kernel-run3.llbc \
  kernel/verification/aeneas/translate.sh --mode=run3 --keep-templates
```

Expected result on unmodified `76c531f89a`: Charon `rc=0`, Aeneas `rc=1`, 2,168 clean defs and 13 `sorry` defs (`Types.lean` 3,474L, `Funs.lean` 80,676L raw).

## 4. Reproducing the zero-`sorry` thin slice (`Q3_SLICE_CLEAN`)

Apply patches `01` and `02` inside a **disposable copy** of `leap` (never commit them to `main` without kernel review):

```bash
WORK=/tmp/probe-work
mkdir -p "$WORK"
git archive HEAD kernel | tar -x -C "$WORK"
(cd "$WORK" && git apply /path/to/kernel/verification/aeneas/patches/01-rust-unblocking-rewrites.patch)
(cd "$WORK" && git apply /path/to/kernel/verification/aeneas/patches/02-parse-worker-factoring.patch)

export CARGO_TARGET_DIR=/tmp/target-q3
KERNEL_DIR="$WORK/kernel" DEST=/tmp/out-q3 LLBC=/tmp/target-q3/q3-slice.llbc \
  kernel/verification/aeneas/translate.sh --mode=slice --fix-codegen --keep-templates
```

Expected result: Charon `rc=0`, Aeneas `rc=0`, `0` occurrences of `sorry` across 1,332 defs (`Types.lean` 2,503L, `Funs.lean` 51,534L raw / 66,730L after `normalize-image.py` factors all 178 mutual evaluator definitions).

## 5. Joint Lean 4.36.0-rc2 build with `Metalean`

Starting from a copy of `kernel/verification/metalean` (with its `.lake/packages` and `.lake/build` for Mathlib `v4.36.0-rc2`):

1. Copy `zksecurity/aeneas-pp@6ada8662`'s `backends/lean` into `.lake/packages/aeneas` and apply `patches/03-aeneas-pp-lean436.patch` inside `aeneas-pp` (or strip `backends/lean/` with `-p3` inside `.lake/packages/aeneas`):
   ```bash
   (cd .lake/packages/aeneas && git apply -p3 /path/to/patches/03-aeneas-pp-lean436.patch)
   ```
2. Add the local `aeneas` package, `Kernel` library (with `autoImplicit = true` overriding `metalean`'s package-wide `autoImplicit = false`), and `JointQ3Test` library to `lakefile.toml` (plus matching path entry for `aeneas` in `lake-manifest.json`):
   ```toml
   [[require]]
   name = "aeneas"
   path = ".lake/packages/aeneas"

   [[lean_lib]]
   name = "Kernel"
   leanOptions = { autoImplicit = true, weak.linter.mathlibStandardSet = false }

   [[lean_lib]]
   name = "JointQ3Test"
   ```
3. Copy the generated slice files and `Monotonicity.lean` into `Kernel/`:
   ```bash
   mkdir -p Kernel
   cp /tmp/out-q3/Kernel/Types.lean Kernel/
   cp /tmp/out-q3/Kernel/Funs.lean Kernel/
   cp /tmp/out-q3/Kernel/TypesExternal_Template.lean Kernel/TypesExternal.lean
   cp /tmp/out-q3/Kernel/FunsExternal_Template.lean Kernel/FunsExternal.lean
   cp kernel/verification/aeneas/lean/Kernel/Monotonicity.lean Kernel/
   cat > Kernel.lean << 'EOF'
   module
   public import Kernel.Types
   public import Kernel.Funs
   EOF
   cat > JointQ3Test.lean << 'EOF'
   import Kernel
   import Metalean.Checker.Value.CheckSound

   #check @Metalean.Checker.Value.checkDecls_sound
   #check @Kernel.declaration.Input.declare
   #check @Kernel.parse.Input.flush
   #check @Kernel.parse.Input.submit
   #check @Kernel.parse.Input.finish
   #check @Kernel.parse.worker_entry
   #check @Kernel.parse.check_run_ordered
   #check @Kernel.parse.transaction.Input.owns_checkpoint
   #check @Kernel.check.check_declaration
   #check @Kernel.nbe.Engine.infer
   #check @Kernel.nbe.Engine.eval_app
   #check @Kernel.nbe.Engine.infer_compound
   #check @Kernel.nbe.Engine.check_value
   #check @Kernel.nbe.Engine.neutral_apply_slice
   #check @Kernel.nbe.reduction.ReductionCheckpoint.restore
   #print axioms Metalean.Checker.Value.checkDecls_sound
   EOF
   ```
4. Build with Lean `v4.36.0-rc2`:
   ```bash
   lake build Aeneas Kernel.Types Kernel.Funs JointQ3Test
   ```
   Expected result: `Build completed successfully`, `Kernel.Types` ~2.5s, `Kernel.Funs` ~93s, `JointQ3Test` ~5s, `#print axioms Metalean.Checker.Value.checkDecls_sound` prints `[propext, Classical.choice, Quot.sound]`.
