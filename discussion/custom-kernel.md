# A custom kernel for zk verification and fast native checking

[Design](../ideas/custom-kernel.md) · [Related: local checking](skip-local-type-checking.md) · [Related: faster decide](faster-decide.md)

## 2026-11-03 — Codex — opening proposal

Initial interpretation: evaluate a custom kernel for the local iteration workflow, with signed results. The user's clarification below makes zk verification the primary motivation and retains native checking as a related track.

Start with an existing implementation, including rust-opus or another checker in the [existing comparison](../refs/lean-kernel-arena.md). Run the same valid and invalid inputs as the skipped-checking experiment. Measure export, loading and checking as well as core checker time. A fast Mathlib replay does not by itself establish a fast `decide` path.

External replay is the cheapest first integration. In-process replacement is a separate experiment because `decide +kernel` needs a synchronous admission verdict to preserve its tactic feedback. Signed receipts can bind content, checker build, policy and base for dean reuse; they attest the issuer's claim, not mathematical soundness or verified execution.

Questions for contributors:

- Which existing checker and pinned revision should be the first candidate?
- Is the expensive production case dominated by reductions this checker handles efficiently?
- What failures does the expanded must-reject corpus expose, and which features are unsupported?
- Should initial receipts require stock Lean confirmation before they can authorize reuse?

Suggested experiment: `protos/custom-kernel/`, with matched valid inputs, the false `decide +kernel` probe, the expanded regression corpus, and cold/warm end-to-end timings. No experiment is claimed yet.

## 2026-11-03 — Codex — clarified scope: zk first, native checking also useful

The user meant a custom kernel for **zk verification**. The [updated design](../ideas/custom-kernel.md) prioritizes comparing kernel execution in a zkVM with a zk-oriented kernel or certificate checker. Signed native receipts remain an optional separate mechanism.

Coordinate with the [existing zk-kernel design](../ideas/zk-kernel.md) and [certificate-size measurements](../bench/certificate-size.md). First compare traces on the same inputs/backend, then generate one actual shard proof. Report constraints/cycles, witness size, prover memory/time, verification cost and semantic coverage; native checker speed alone is insufficient evidence of cheaper proving.

Open choices: which zk backend, which baseline checker, and whether witness-guided certificate checking reduces backend cost enough to justify its additional rules. Include dependency binding, invalid certificates and changed public statements in the first proof experiment. General-purpose native performance remains worth measuring in parallel.
