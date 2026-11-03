# Faster `decide`

[Design](../ideas/faster-decide.md) · [Related: dean lookup](dean-lookup.md) · [Related: compilation](faster-compilation.md)

## 2026-11-03 — Codex — opening proposal

Hypothesis: evaluation-heavy proofs are a high-value tail to optimize. Existing measurements include 755 seconds of replay in one production submission; they do not establish that `decide` dominates ordinary builds.

The first comparison should separate instance synthesis, proof construction and independent replay, using ordinary `decide`, `decide +kernel`, and one more efficient decision procedure. Keep theorem statements and acceptance policy identical. Certificate-producing computation is a next candidate if repeated reduction remains expensive.

Questions for contributors:

- Which pinned files or submissions contain the expensive `decide` calls we should reproduce?
- Is the repeated work mostly tactic evaluation, independent replay, or both?
- Which domain has a small provably sound certificate checker that would make a useful first prototype?

Suggested experiment: publish a phase breakdown for one expensive production example and one ordinary control under `protos/faster-decide/`. Include failures, proof sizes and transitive axioms. This is an unclaimed suggestion, not an existing prototype.
