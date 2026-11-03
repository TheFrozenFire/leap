# zkPi

## What it is

"zkPi: Proving Lean Theorems in Zero-Knowledge", Evan Laufer, Alex Ozdemir and Dan Boneh (Stanford), [ePrint 2024/267](https://eprint.iacr.org/2024/267), CCS 2024. A zkSNARK for the statement "this Lean theorem has a proof", with the proof hidden. The core problem the paper names is an efficient zkSNARK for dependent type checking; the approach has the prover supply the type checker's derivation (inference trees), which is easier to check in a circuit than to construct. It covers a restricted subset of Lean's type theory.

## Claims

From the abstract: proves 57.9% of the theorems in Lean's standard library and 14.1% of Mathlib's, within 4.5 minutes per theorem, with proofs short enough to fit in a margin.

## Relevance

Goal 2: the academic baseline for zk Lean, with a custom circuit for type checking rather than a general zkVM running a checker. [zklean](zklean.md) takes the other route (an off-the-shelf checker in SP1) and gets full coverage of what nanoda checks at a large prover cost; [Ix](ix.md) builds a dedicated zkDSL for its own checker. The trade-off between a custom checking circuit and a general zkVM is the main design decision for a zk Lean stack.
