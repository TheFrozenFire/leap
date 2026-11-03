# zklean

## What it is

[ZeframLou/zklean](https://github.com/ZeframLou/zklean): "Formal verification for interconnected software". Turns a Lean proof about your code into a certificate containing a succinct zero-knowledge proof that some valid proof exists for your Lean specs, without revealing the proofs. Verification runs in TypeScript on Bun.

## Claims

From the README:

- Certificates of about 1 KB regardless of proof length, with a 356-byte zk proof, checked in under a second without Lean or network access.
- Each claim is fingerprinted with its exact statement and definitions, so renaming cannot hide a change.
- A certificate lists every axiom its proofs rely on; the verifier chooses which to accept.
- Producing certificates needs Lean, Rust, a 6 GB prover download and about 20 GB of memory.

## Relevance

Goal 2 directly. The first question is what the zk proof attests: an execution of the Lean kernel on the hidden proof, or something weaker. The second is how its fingerprints compare to dean's addresses (see the [content-addressed store](../ideas/content-addressed-store.md)).
