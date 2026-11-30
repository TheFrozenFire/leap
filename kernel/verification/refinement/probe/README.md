# Evaluator Vertical-Cut Probe

Standalone Lean probe library (`Probe.*`) exercising the evaluator refinement proof architecture over the whole-crate Aeneas extraction of `leap-kernel` (specifically the 178-definition `scoped_whnf.mutual` block). It is intentionally **not** imported from `LeapRefinement.lean` and leaves the generated trial image out of git.

## Trial Pin

The trial Rust tree is the merge of `origin/main` with the four pre-lease branches:

| Component | Commit |
|---|---|
| Base (`origin/main` at trial time) | `3d438f68d24e90105a1f5cf039115b7c411676e6` |
| `origin/checker-budget` | `d19119fb85fa5d9a09249f32886582b9352eed2a` |
| `origin/checkpoint-ids` | `a77860edd49883e7c61becf2ccbed7d46c285bc9` |
| `origin/predecessor-cutoff-prod` | `07d19f5d21faa577f5287cb919cb107331189356` |
| `origin/returned-coverage` | `5cd4d6b2ff6d8a030fad0cf1a075ee2a52909666` |

## Extraction Toolchain and Opaque List

Extracted with `kernel/verification/aeneas/translate.sh --mode=whole` (Charon `zksecurity/charon-pp` branch `leap-kernel` rev `90d3f8dc`; Aeneas rev `6ada8662`), normalized with `kernel/verification/aeneas/normalize-image.py`, and compiled against Lean `v4.36.0-rc2` (`metalean` + `kernel/verification/refinement/models`).

Exact 26-item `--opaque` list (`--mode=whole`, no `--start-from`, 0 `sorry` in `Kernel/Funs.lean`):

```text
leap_kernel::main
leap_kernel::ingest::lines
leap_kernel::parse::checkers
leap_kernel::parse::catch_worker
leap_kernel::parse::claim_range
leap_kernel::parse::_::ensure_quiescent
leap_kernel::limits::CancelToken
leap_kernel::limits::NEVER
leap_kernel::limits::DECLARING
leap_kernel::limits::with_limits
leap_kernel::limits::_::declaring
leap_kernel::limits::_::is_cancelled
leap_kernel::limits::_::NONE
leap_kernel::limits::_::UNLIMITED
leap_kernel::limits::{core::clone::Clone<leap_kernel::limits::CancelToken>}::_
leap_kernel::synthetic::CURRENT
leap_kernel::synthetic::with_context
leap_kernel::synthetic::resolve
leap_kernel::synthetic::known
leap_kernel::snapshot
leap_kernel::snapshot::create
leap_kernel::snapshot::write
leap_kernel::snapshot::load
leap_kernel::flat
leap_kernel::storage::producer
leap_kernel::storage::packed
```

## Building

In a standalone Lake workspace containing the normalized trial image under `generated/`, `models -> kernel/verification/refinement/models`, `metalean` as a dependency, and `probe/` configured as a `[[lean_lib]]` named `Probe`:

```bash
lake build Probe.Mutual Probe.Decode Probe.Contracts Probe.TableHelpers Probe.EngineHelpers Probe.StepEval Probe.StepInfer
```
