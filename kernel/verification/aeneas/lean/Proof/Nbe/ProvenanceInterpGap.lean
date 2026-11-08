import Proof.Nbe.ProvenanceClosure

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe.ProvenanceInterpGap

/-! # Reflexivity across valuations at a designated rigid variable

`Binds` fixes the source valuation of a designated rigid variable `k : D` to
its argument's denotation, but leaves the actual valuation of `k : D` free.
A reflexive link on `rigidVar k D` asks the two to agree. Here the argument is
another rigid variable denoting the proof point, while the actual valuation
sends `k : D` to the empty set: the valuations bind the designation, and no
interpretation of links across them holds (`refl_interp_false`). -/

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

theorem binds (W : World) (R : Reading V) (Δ : Ctx) (D : CVal) : Binds W R Δ (arg D) (θs D) θ := by
  refine ⟨rfl, rfl, fun k D' h => ?_, fun k D' a' h => ?_⟩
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

/-- **Reflexivity across the valuations fails at the designated variable.** -/
theorem refl_interp_false (W : World) (R : Reading V) (Δ : Ctx) (D : CVal) (N : Nat) (hN : 0 < N) :
    ¬ ProvInterp W R Δ (arg D) (θs D) θ N := by
  intro h
  have := (h (binds W R Δ D)).1 _ _ _ _ _ (Prov.refl (c := .rigidVar 0 D)) hN .rigid .rigid
  simp [θs, θ, Valuation.bind] at this
  exact pt_ne_empty this

end Kernel.Proof.Nbe.ProvenanceInterpGap
