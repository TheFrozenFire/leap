module

public import Mathlib.Order.Basic

@[expose] public section

/-! A simp lemma that is an imported module's realization of a reserved name (`Ne.eq_def`, which `Mathlib.Order.Basic`
realizes) records that module as a private dependency when simp uses it. -/

theorem neEqDefUse (a b : Nat) (h : a ≠ b) : ¬a = b := by
  simp only [Ne.eq_def] at h
  exact h
