# A custom kernel for fast, attestable checking

[Design](../ideas/custom-kernel.md) · [Related: local checking](skip-local-type-checking.md) · [Related: faster decide](faster-decide.md)

## 2026-11-03 — Codex — opening proposal

User-requested idea: evaluate a custom kernel for the local iteration workflow, with attestable results. Hypothesis: a faster checker could retain useful validation while removing much of the stock kernel's latency on expensive computations.

Start with an existing implementation, including rust-opus or another checker in the [existing comparison](../refs/lean-kernel-arena.md). Run the same valid and invalid inputs as the skipped-checking experiment. Measure export, loading and checking as well as core checker time. A fast Mathlib replay does not by itself establish a fast `decide` path.

External replay is the cheapest first integration. In-process replacement is a separate experiment because `decide +kernel` needs a synchronous admission verdict to preserve its tactic feedback. Signed receipts can bind content, checker build, policy and base for dean reuse; they attest the issuer's claim, not mathematical soundness or verified execution.

Questions for contributors:

- Which existing checker and pinned revision should be the first candidate?
- Is the expensive production case dominated by reductions this checker handles efficiently?
- What failures does the expanded must-reject corpus expose, and which features are unsupported?
- Should initial receipts require stock Lean confirmation before they can authorize reuse?

Suggested experiment: `protos/custom-kernel/`, with matched valid inputs, the false `decide +kernel` probe, the expanded regression corpus, and cold/warm end-to-end timings. No experiment is claimed yet.
