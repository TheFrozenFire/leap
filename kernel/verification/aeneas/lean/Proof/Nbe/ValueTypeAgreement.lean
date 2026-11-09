import Proof.Nbe.Judgments

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- A code on the actual weak-head reduction path of a string-literal expansion, as consumed by `strProj`. -/
def StringExposurePrefix (W : World) (frame : Ctx) (value : CVal) : Prop :=
  ∃ literal expansion, Derives W frame (.strCtor (.str literal) expansion) ∧
    WhnfD W frame expansion value

/-- The actual constructor expansion starts its own exposure path. -/
theorem StringExposurePrefix.start {W frame literal expansion}
    (expanded : Derives W frame (.strCtor (.str literal) expansion)) :
    StringExposurePrefix W frame expansion :=
  ⟨literal, expansion, expanded, .whnfRefl⟩

/-- A full value check and its comparison with an expected type. The recorded comparison may have either orientation. -/
def FullValueTypeAgreement (W : World) (frame : Ctx) (value expected : CVal) : Prop :=
  ∃ inferred, VTypeD W frame .full value inferred ∧
    (ConvD W frame inferred expected ∨ ConvD W frame expected inferred)

/-- An exact full value type supplies an agreement by reflexive conversion. -/
theorem VTypeD.full_agreement {W frame value expected}
    (typed : VTypeD W frame .full value expected) :
    FullValueTypeAgreement W frame value expected :=
  ⟨expected, typed, .inl .convRefl⟩


end Kernel.Proof.Nbe
