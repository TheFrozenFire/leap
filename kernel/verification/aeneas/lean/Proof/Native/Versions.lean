import Proof.Native.Authorization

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

private theorem references_length : native.REFERENCES.val.length = 3 := by
  simpa only [UScalar.ofNatCore_val_eq] using native.REFERENCES.property

/-- The fixed source data for a release is its slot in the generated binary,
not an input-dependent declaration list supplied to the semantic theorem. -/
def ReferenceVersion.source (version : ReferenceVersion) : Str :=
  native.REFERENCES.val[version.slot]'(by cases version <;> simp [ReferenceVersion.slot, references_length])

/-- Every successful table read identifies the selected release and its exact
embedded bytes. This avoids treating release names as arbitrary pin labels. -/
theorem embedded_version {i : Usize} {source : Str}
    (hi : Array.index_usize native.REFERENCES i = ok source) :
    ∃ version : ReferenceVersion, i.val = version.slot ∧ source = version.source := by
  have hb := reference_index_bound hi
  have hv : native.REFERENCES.val[i.val]? = some source := by
    unfold Array.index_usize at hi
    split at hi
    · simp at hi
    · rename_i value hvalue
      cases Result.ok_injective hi
      exact hvalue
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases h with h | h | h
  · refine ⟨.v4_34_1, h, ?_⟩
    have hg := List.getElem?_eq_getElem (l := native.REFERENCES.val)
      (i := ReferenceVersion.v4_34_1.slot) (by simp [ReferenceVersion.slot, references_length])
    rw [h] at hv
    exact Option.some.inj (hv.symm.trans hg)
  · refine ⟨.v4_35_0, h, ?_⟩
    have hg := List.getElem?_eq_getElem (l := native.REFERENCES.val)
      (i := ReferenceVersion.v4_35_0.slot) (by simp [ReferenceVersion.slot, references_length])
    rw [h] at hv
    exact Option.some.inj (hv.symm.trans hg)
  · refine ⟨.v4_29_1, h, ?_⟩
    have hg := List.getElem?_eq_getElem (l := native.REFERENCES.val)
      (i := ReferenceVersion.v4_29_1.slot) (by simp [ReferenceVersion.slot, references_length])
    rw [h] at hv
    exact Option.some.inj (hv.symm.trans hg)

/-- Successful authorization loads precisely the fixed source bytes of one
of the three supported releases and successfully matches that reference. -/
theorem authorized_version {t : term.Terms} {e : env.Environment} {n : U32}
    (ha : native.authorized t e n = ok true) :
    ∃ version : ReferenceVersion, ∃ reference : native.Reference,
      native.Reference.load version.source = ok reference ∧
      native.matches reference t e n = ok true := by
  obtain ⟨_, source, reference, hi, hl, hm⟩ := authorized_embedded ha
  obtain ⟨version, _, hs⟩ := embedded_version hi
  exact ⟨version, reference, hs ▸ hl, hm⟩

end Kernel.Proof.Native
