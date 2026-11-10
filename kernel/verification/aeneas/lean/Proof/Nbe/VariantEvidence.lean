import Proof.Nbe.Use
import Proof.Nbe.VariantTyping

namespace Kernel.Proof.Nbe

/-- An exact replayable check supplies variant evidence when all of its subject's tags fit. -/
theorem Evidence.variant {W T origin grade subject type}
    (checked : Evidence W T origin (.vtype grade subject type)) (fitting : TagsFit W.ClassFits subject) :
    ValueTypingEvidence W T origin grade subject type :=
  fun frame current allowed => VTypeD.variant (checked frame current allowed) fitting

/-- An exact scoped check supplies variant evidence with the same recorded scope. -/
theorem ScopedEvidence.variant {W} {G : Ghost} {origin stamp subject type}
    (checked : ScopedEvidence W G origin stamp (.vtype .full subject type))
    (fitting : TagsFit W.ClassFits subject) :
    ScopedValueTypingEvidence W G.locals G.scopes origin stamp subject type := by
  obtain ⟨parameters, present, checked⟩ := checked
  exact ⟨parameters, present, fun frame current params scope allowed =>
    VTypeD.variant (checked frame current params scope allowed) fitting⟩

/-- Origin refinement preserves tag-variant evidence without changing its witness. -/
theorem ValueTypingEvidence.restrict {W T first second grade subject type}
    (origin : first.Refines second) (checked : ValueTypingEvidence W T first grade subject type) :
    ValueTypingEvidence W T second grade subject type :=
  fun frame current allowed => checked frame current (origin frame allowed)

theorem ScopedValueTypingEvidence.restrict {W} {G : Ghost} {first second stamp subject type}
    (origin : first.Refines second) (checked : ScopedValueTypingEvidence W G.locals G.scopes first stamp subject type) :
    ScopedValueTypingEvidence W G.locals G.scopes second stamp subject type := by
  obtain ⟨parameters, present, checked⟩ := checked
  exact ⟨parameters, present, fun frame current params scope allowed =>
    checked frame current params scope (origin frame allowed)⟩

/-- Infer-only variant typing retains its actual subject when checking parameters and scope change. -/
theorem VariantVTypeD.unscoped {W frame frame' subject type}
    (checked : VariantVTypeD W frame .io subject type)
    (growth : LocalsExtend frame frame') : VariantVTypeD W frame' .io subject type := by
  obtain ⟨actual, related, derived⟩ := checked
  exact ⟨actual, related, derived.unscoped rfl growth⟩

/-- A caller's variant check supplies the evidence stored by an infer-only value-type memo. -/
theorem AtOrigin.variantEvidence {W G origin frame subject type}
    (checked : AtOrigin G origin frame fun current => VariantVTypeD W current .io subject type) :
    ValueTypingEvidence W G.locals origin .io subject type := by
  intro current locals allowed
  have retained := checked (current.rescope frame.params frame.scope) locals
    (by cases origin <;> exact allowed) rfl rfl
  exact retained.unscoped (fun _ _ present => present)

/-- A caller's full variant check supplies a checked-type memo at its recorded issued scope. -/
theorem AtOrigin.variantScopedEvidence {W G origin frame subject type}
    (issued : G.scopes frame.scope = some frame.params)
    (checked : AtOrigin G origin frame fun current => VariantVTypeD W current .full subject type) :
    ScopedValueTypingEvidence W G.locals G.scopes origin frame.scope subject type :=
  ⟨frame.params, issued, fun current locals params scope allowed =>
    checked current locals allowed params scope⟩

/-- Origin-local variant checks retain their witnesses when the local table grows. -/
theorem AtOrigin.growVariant {W G G' origin frame grade subject type}
    (growth : LocalTable.Grows G.locals G'.locals)
    (checked : AtOrigin G origin frame fun current => VariantVTypeD W current grade subject type) :
    AtOrigin G' origin frame fun current => VariantVTypeD W current grade subject type := by
  intro current locals allowed params scope
  have retained := checked (current.restrictTo G.locals) rfl
    (by cases origin <;> exact allowed) params scope
  apply retained.locals_mono
  refine ⟨rfl, fun index declaration present => ?_⟩
  rw [locals]
  exact growth _ _ _ present

end Kernel.Proof.Nbe
