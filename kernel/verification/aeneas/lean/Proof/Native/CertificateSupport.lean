import Proof.Native.ConLeche

open ConLeche ConLeche.SetTheory

namespace Kernel.Proof.Native

universe v
variable {V : Type v} [SetTheory V]

/-- Con-leche's well-founded arithmetic recurrence law carries extra support
constants in its own environment. In particular its `Nat.shiftLeft` row
requires both Boolean constructors, even though the shift's defining package
can compute without using either constructor. -/
theorem shiftLeft_divMod_requires_bool {image : Env} (m : Model.EnvModel V image)
    {φ : Name → Nat} (hdm : Model.DivMod m φ) {cv : ConstantVal} {body : Expr}
    {hint : ReducibilityHint}
    (hf : image.find? natShiftLeftName = some (.defnInfo cv body hint)) :
    (∃ ci, image.find? boolTrueName = some ci ∧ ci.toConstantVal.levelParams = []) ∧
    (∃ ci, image.find? boolFalseName = some ci ∧ ci.toConstantVal.levelParams = []) := by
  have hg := (hdm natShiftLeftName (by decide) cv body hint hf).1
  exact (natOpGuard_inv hg).2.2 (Or.inr (Or.inr (by decide)))

/-- The source `DivMod` bridge cannot be supplied on an image missing
`Bool.true` while storing `Nat.shiftLeft`. A proof using that source law needs
an auxiliary environment with the certificate support, or a direct recurrence
proof for the stored shift definition. -/
theorem shiftLeft_no_divMod_without_bool {image : Env} (m : Model.EnvModel V image)
    {φ : Name → Nat} {cv : ConstantVal} {body : Expr} {hint : ReducibilityHint}
    (hf : image.find? natShiftLeftName = some (.defnInfo cv body hint))
    (hb : image.find? boolTrueName = none) : ¬ Model.DivMod m φ := by
  intro hdm
  obtain ⟨⟨ci, hci, _⟩, _⟩ := shiftLeft_divMod_requires_bool m hdm hf
  rw [hb] at hci
  cases hci

/-- The source shift recurrence requires the comparison and subtraction
helpers in its own environment, separately from the shift definition. -/
theorem shiftLeft_divMod_requires_helpers {image : Env} (m : Model.EnvModel V image)
    {φ : Name → Nat} (hdm : Model.DivMod m φ) {cv : ConstantVal} {body : Expr}
    {hint : ReducibilityHint}
    (hf : image.find? natShiftLeftName = some (.defnInfo cv body hint)) :
    (∃ cv v h, image.find? natBleName = some (.defnInfo cv v h) ∧ cv.levelParams = []) ∧
    (∃ cv v h, image.find? natSubName = some (.defnInfo cv v h) ∧ cv.levelParams = []) := by
  have hg := (hdm natShiftLeftName (by decide) cv body hint hf).1
  have hd := (natOpGuard_inv hg).2.1
  exact ⟨hd natBleName (by decide), hd natSubName (by decide)⟩

end Kernel.Proof.Native
