# Evaluate a custom kernel for fast, attestable checking

## Goals

1 (fast building and checking), 4 (tooling), 5 (formal theory of Lean). Status: proposal; existing checker measurements are motivation, not a measurement of this workflow. [Discussion](../discussion/custom-kernel.md).

## Sketch

Instead of simply skipping local kernel checking, evaluate a faster Lean-compatible kernel for the proof terms produced during iteration. Start by adapting an existing checker from the [Kernel Arena reference](../refs/lean-kernel-arena.md), including the team's rust-opus checker, before building another implementation. Measure ordinary and computation-heavy declarations separately: whole-library speedups do not establish faster `decide` reduction.

There are two distinct integrations:

- **External replay:** elaborate locally with stock kernel checking disabled, export candidate declarations, and check them with a custom kernel locally or remotely. Include export, dependency loading and communication in the timing. An unchecked candidate must enter a verified cache only after the checker accepts its entire required closure or resolves dependencies against an explicitly trusted base.
- **In-process replacement:** route declaration admission to a custom kernel while retaining Lean's elaborator. This could preserve synchronous feedback for tactics such as `decide +kernel`, but requires a compatible admission interface, environment updates and error propagation. An external replay worker alone does not restore those tactic semantics.

Begin with external replay as the cheapest feasibility experiment. The [skipped-checking prototype](../protos/skip-local-type-checking/README.md) supplies valid computation fixtures and invalid candidates. In particular, skipped `decide +kernel` can produce an apparent proof of `1 = 2`; a replacement checker must reject it. Report local elaboration, export, checker startup/loading, checking and time to a verified result. Count a trusted base consistently in both baselines.

### Attestable results

A proposed signed receipt binds the exact declaration/closure digest, statement identity, Lean semantics/toolchain version, checker implementation/build digest, relevant options, allowed axioms, trusted-base identity, and verdict. A dean consumer must explicitly allow that checker and policy. Preserve stock-kernel and custom-kernel provenance separately; neither a shared statement key nor a signature makes their assurance interchangeable.

The signature attests that a particular operator says a particular checker accepted these inputs. It does not establish the checker's soundness or prove that the operator ran the claimed binary. Hardware execution attestation or a proof of checking would be separate extensions. Initially keep custom-checker receipts experimental and compare against stock Lean before permitting them to authorize cache admissions.

## Builds on

[Lean Kernel Arena and our checkers](../refs/lean-kernel-arena.md), [checking without a small kernel](beyond-the-kernel.md), [disable local kernel checking](skip-local-type-checking.md), [faster decide](faster-decide.md), [dean lookup](dean-lookup.md), and [zk kernel checking](zk-kernel.md).

## Open questions

| Question | Cheapest experiment |
| --- | --- |
| Does a candidate checker accelerate this particular computation? | Replay the existing valid `decide` fixtures through stock Lean and one pinned custom checker; compare single-threaded and matched parallel runs, including end-to-end overhead. |
| Is its accepted language compatible? | Run the shared must-accept/must-reject corpus plus the false `decide +kernel` and malformed-declaration probes. Classify unsupported features, crashes, timeouts and semantic disagreements separately. Passing a finite corpus is evidence, not a soundness proof. |
| Does warm replay help the edit loop? | Compare a cold process with a worker holding a pinned base; invalidate dependencies by content after an edit and measure the full path to the current revision's verdict. |
| Can dean consume the verdict without losing provenance? | Prototype receipt generation and verification; require changed input, checker build, base, policy or signature to invalidate reuse. |
| Is in-process replacement worth engineering? | After external replay measurements, trace the admission calls made by `decide +kernel` and specify the smallest adapter that returns synchronous success or failure. |

First deliverable: `protos/custom-kernel/` comparing one existing custom checker with stock Lean on the same pinned inputs, with acceptance disagreements and total latency recorded. No checker implementation, receipt format or production trust policy is selected by this proposal.
