import Proof.Nbe.FullCheckTemplate

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- Every installed safe definition retains its full body check, the evaluation of its declared type, and their recorded conversion in the current world at its formal universe parameters. The conversion may have either orientation, as in an unordered conversion-cache entry. -/
def DefinitionBodiesChecked (W : World) : Prop :=
  ∀ n declaration value hints,
    W.decl n = some declaration → declaration.kind = .Definition value hints → declaration.Safe →
    ∃ frame inferred declared, frame.params = declaration.params ∧
      InferD W frame .full (.mk id []) value inferred ∧
      EvalD W frame (.mk id []) declaration.ty declared ∧
      (ConvD W frame inferred declared ∨ ConvD W frame declared inferred)

/-- A definition's check against its declared type includes its full-check template. -/
theorem DefinitionBodiesChecked.template {W n declaration value hints}
    (checked : DefinitionBodiesChecked W)
    (present : W.decl n = some declaration)
    (kind : declaration.kind = .Definition value hints) (safe : declaration.Safe) :
    FullCheckTemplate W declaration.params value := by
  obtain ⟨frame, inferred, _, params, inference, _, _⟩ := checked n declaration value hints present kind safe
  exact ⟨frame, inferred, params, inference⟩

/-- Syntax growth with declarations fixed preserves a definition's check and its comparison against the declared type. -/
theorem DefinitionBodiesChecked.replay {W W'}
    (checked : DefinitionBodiesChecked W) (growth : WorldExtends W W') (closed : W.Closed)
    (declarations : W'.decl = W.decl) : DefinitionBodiesChecked W' := by
  intro handle declaration value hints present kind safe
  rw [declarations] at present
  obtain ⟨frame, inferred, declared, params, inference, evaluation, comparison⟩ :=
    checked handle declaration value hints present kind safe
  refine ⟨frame, inferred, declared, params, growth.derives closed inference,
    growth.derives closed evaluation, ?_⟩
  exact comparison.elim (fun h => .inl (growth.derives closed h))
    (fun h => .inr (growth.derives closed h))

end Kernel.Proof.Nbe
