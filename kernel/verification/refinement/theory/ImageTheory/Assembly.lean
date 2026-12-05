module

public import ImageTheory.Compose
public import ImageTheory.Coherence

/-!
# The transport hypotheses at a virtual push (B1)

From a virtual push's selected evidence read from its origin's home (`PushEvidence.fromHome`) and the
facts of an invariant diagram, the hypotheses of R and of B1d at the push: the home's facts from the
invariant, the morphism from the home's predecessor from coherence (B4), the target's facts from its
well-formedness, and the item reads and record leg from the evidence. The reserved sites of the
target and the target's block step are the two bridges the statement names.
-/

@[expose] public section

namespace Leap.ImageTheory

open Leap.SessionTheory Leap.ModuleTheory Metalean Metalean.Checker.Value Layered.Check

end Leap.ImageTheory
