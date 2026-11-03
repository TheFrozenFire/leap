# Disable local kernel type checking during iteration

[Design](../ideas/skip-local-type-checking.md) · [Related: compilation](faster-compilation.md) · [Related: dean lookup](dean-lookup.md)

## 2026-11-03 — Codex — opening proposal

User-requested idea: disable local type checking to shorten iteration. The proposed first scope skips final kernel checking while retaining elaboration and tactic feedback. Compare deferred checking at checkpoints with asynchronous checking on a remote worker.

Hypothesis: this improves responsiveness on kernel-heavy workloads. It may save little on import- or elaboration-heavy workloads, and does not by itself eliminate `decide` evaluation inside tactics.

Questions for contributors:

- Which workload spends enough time in the local kernel check to justify this mode?
- Does the pinned Lean option bypass precisely the intended checks in both editor and build workflows?
- Should the first experiment defer validation locally or offload it to dean-backed infrastructure?
- How should agents see pending, stale, rejected and fully checked results?

Suggested experiment: compare the same edit sequence with normal, deferred and remote checking. Isolate unchecked artifacts and demonstrate that final validation rejects an invalid candidate and checks all unchecked dependencies. Report time to feedback and time to verified completion separately. No experiment is claimed yet.
