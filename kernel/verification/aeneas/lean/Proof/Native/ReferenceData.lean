module

public import Proof.Spec.Read

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Native

/-- The release identities of the immutable native reference slots. -/
inductive ReferenceVersion
  | v4_29_1
  | v4_34_1
  | v4_35_0
  deriving DecidableEq

/-- The generated binary tries v4.34.1, v4.35.0, then v4.29.1. -/
def ReferenceVersion.slot : ReferenceVersion → Nat
  | .v4_34_1 => 0
  | .v4_35_0 => 1
  | .v4_29_1 => 2

theorem reference_sources_length : native.REFERENCES.val.length = 3 := by
  simpa only [UScalar.ofNatCore_val_eq] using native.REFERENCES.property

/-- The fixed source data for a release is its slot in the generated binary,
not an input-dependent declaration list supplied to the semantic theorem. -/
def ReferenceVersion.source (version : ReferenceVersion) : Str :=
  native.REFERENCES.val[version.slot]'(by cases version <;> simp [ReferenceVersion.slot, reference_sources_length])

end Kernel.Proof.Native
