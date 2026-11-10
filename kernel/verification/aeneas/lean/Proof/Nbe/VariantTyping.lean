import Proof.Nbe.Judgments
import Proof.Nbe.TagVariant

namespace Kernel.Proof.Nbe

/-- Value typing at an explicitly retained structural tag variant of the subject. The inferred type is the one actually recorded; the value-typing rule exposes typing at the original subject. -/
def VariantVTypeD (W : World) (frame : Ctx) (grade : Grade) (subject type : CVal) : Prop :=
  ∃ checked, TagVariant W.ClassFits subject checked ∧ VTypeD W frame grade checked type

/-- The value-typing judgment consumes a retained tag-variant check in one step. -/
theorem VariantVTypeD.exact {W frame grade subject type}
    (checked : VariantVTypeD W frame grade subject type) : VTypeD W frame grade subject type := by
  obtain ⟨actual, related, derived⟩ := checked
  exact .vtypeVariant related derived

/-- An exact check with fitting subject tags supplies variant typing. -/
theorem VTypeD.variant {W frame grade subject type}
    (checked : VTypeD W frame grade subject type) (fitting : TagsFit W.ClassFits subject) :
    VariantVTypeD W frame grade subject type := ⟨subject, fitting, checked⟩

/-- Related subjects share the same recorded variant check, without transporting its derivation. -/
theorem VariantVTypeD.subject {W frame grade original subject type}
    (variant : TagVariant W.ClassFits original subject)
    (checked : VariantVTypeD W frame grade subject type) :
    VariantVTypeD W frame grade original type := by
  obtain ⟨actual, related, derived⟩ := checked
  exact ⟨actual, variant.trans related, derived⟩

/-- Sort subjects have no class tag to vary. -/
theorem VariantVTypeD.sort {W frame grade level type}
    (checked : VariantVTypeD W frame grade (.sort level) type) :
    VTypeD W frame grade (.sort level) type := by
  obtain ⟨actual, variant, derived⟩ := checked
  cases variant
  exact derived

/-- Numeral subjects have no class tag to vary. -/
theorem VariantVTypeD.nat {W frame grade value type}
    (checked : VariantVTypeD W frame grade (.nat value) type) :
    VTypeD W frame grade (.nat value) type := by
  obtain ⟨actual, variant, derived⟩ := checked
  cases variant
  exact derived

/-- String-literal subjects have no class tag to vary. -/
theorem VariantVTypeD.str {W frame grade term type}
    (checked : VariantVTypeD W frame grade (.str term) type) :
    VTypeD W frame grade (.str term) type := by
  obtain ⟨actual, variant, derived⟩ := checked
  cases variant
  exact derived

/-- A value-type memo retains its actual tag-variant subject and derivation in every permitted current frame. -/
def ValueTypingEvidence (W : World) (T : LocalTable) (origin : LocalOrigin)
    (grade : Grade) (subject type : CVal) : Prop :=
  ∀ frame : Ctx, frame.Current T → origin.Allows frame → VariantVTypeD W frame grade subject type

/-- A checked-value memo retains its actual tag-variant subject at the recorded universe parameters and scope. -/
def ScopedValueTypingEvidence (W : World) (locals : LocalTable) (scopes : Nat → Option (List ConLeche.Name))
    (origin : LocalOrigin) (stamp : Nat)
    (subject type : CVal) : Prop :=
  ∃ parameters, scopes stamp = some parameters ∧
    ∀ frame : Ctx, frame.Current locals → frame.params = parameters → frame.scope = stamp →
      origin.Allows frame → VariantVTypeD W frame .full subject type

end Kernel.Proof.Nbe
