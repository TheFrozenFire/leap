# Exploratory Evaluator Library (`Probe.*`)

Standalone Lean library (`Probe.*`) of exploratory lemmas and tactics over the extracted evaluator (`Kernel.nbe.*`). The release build does not import it.

## Modules

- `Probe.Mutual`: extracts `MutualTuple`, `instCCPO_mutual`, `stepFn_all`, `stepFn_all_mono`,
  and per-component projections, step definitions, definitional equations, and CCPO admissibility
  lemmas from `Kernel.nbe.reduction.Engine.scoped_whnf.mutual`, plus `eval_mutual_induct`.
- `Probe.Tactics`: CCPO admissibility automation (`admissible_spec`, `admissible_struct`) and
  monadic stepping tactics (`mstep`, `mstep_ok`, `mstep_skip`, `mstep_contra`, `err_done`,
  `engine_ext_refl`).
- `Probe.Unwind`: examples that exercise the `peel` tactic of `Layered.Check.Unwind` on extracted kernel loops.

## Building

```bash
lake build Probe.Mutual Probe.Tactics Probe.Unwind
```
