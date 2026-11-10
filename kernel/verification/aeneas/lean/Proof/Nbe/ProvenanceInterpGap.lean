import Proof.Nbe.ProvenanceClosure

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe.ProvenanceInterpGap

/-! # Reflexivity across valuations at a designated rigid variable

`Binds` fixes the source valuation of a designated rigid variable `k : D` to
its argument's denotation, but leaves the actual valuation of `k : D` free.
Here the argument is another rigid variable denoting the proof point, while
the actual valuation sends `k : D` to the empty set: the valuations bind the
designation and disagree on `k : D` (`valuations_differ`), so a reflexive
link on `rigidVar k D` could not be interpreted across them. `Prov.refl`
requires its code to be fresh for every designated variable (`DesigFresh`),
which `rigidVar k D` is not (`refl_excluded`). -/

universe v

variable {V : Type v} [SetTheory V]

/-- The rigid variable `1 : D`, designated for `0 : D`. -/
def a (D : CVal) : CVal := .rigidVar 1 D

noncomputable def arg (D : CVal) : Nat → CVal → Option CVal := fun k D' => by
  classical exact if k = 0 ∧ D' = D then some (a D) else none

/-- The actual valuation: `0` to the empty set, every other rigid variable to
the proof point. -/
noncomputable def θ : Valuation V where
  φ _ := 0
  rigid k _ := if k = 0 then empty else pt
  loc _ := pt

/-- The source valuation binds the designation to `a`'s denotation. -/
noncomputable def θs (D : CVal) : Valuation V := (θ (V := V)).bind 0 D pt

theorem binds (W : World) (R : Reading V) (Δ : Ctx) (D : CVal) : Binds W R Δ (arg D) M (θs D) θ := by
  refine ⟨rfl, rfl, fun k D' _ h => ?_, fun k D' a' h => ?_⟩
  · simp only [arg] at h
    split_ifs at h with hk
    simp only [θs, Valuation.bind]
    rw [if_neg hk]
  · simp only [arg] at h
    split_ifs at h with hk
    obtain ⟨rfl, hD⟩ := hk
    rw [hD]
    cases h
    have : (θs (V := V) D).rigid 0 D = (θ (V := V)).rigid 1 D := by simp [θs, θ, Valuation.bind]
    rw [this]
    exact .rigid

/-- **The two valuations disagree on the designated variable.** -/
theorem valuations_differ (D : CVal) : (θs (V := V) D).rigid 0 D ≠ (θ (V := V)).rigid 0 D := by
  simp only [θs, θ, Valuation.bind]
  simpa using pt_ne_empty

/-- **Reflexivity excludes the designated variable.** -/
theorem refl_excluded (D : CVal) : ¬ DesigFresh (arg D) (.rigidVar 0 D) := by
  intro h
  have := h 0 D (a D) (by simp [arg])
  simp [CVal.rigidVar, CVal.Fresh, CHead.Fresh] at this

end Kernel.Proof.Nbe.ProvenanceInterpGap
