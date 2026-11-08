import Proof.Nbe.PrefixCodeBE
import Proof.Nbe.Scope

open Aeneas Aeneas.Std
namespace Kernel.Proof.Nbe

/-- A normalized environment retains its assignment and contains only cells of its source. -/
def CEnv.Restricts (τ σ : CEnv) : Prop :=
  τ.subst = σ.subst ∧ ∀ i a, τ.cell i = some a → σ.cell i = some a

/-- Dropping captured cells preserves every rigid-variable bound. -/
theorem CEnv.Restricts.below {τ σ : CEnv} {k} (h : τ.Restricts σ) (hs : σ.Below k) : τ.Below k := by
  cases τ with
  | mk f cells =>
    have hc : ∀ (i : Nat) (a : CVal), cells[i]? = some (some a) → a.Below k := by
      intro i a hi
      exact hs.cell (h.2 i a (Option.join_eq_some_iff.mpr hi))
    clear h
    induction cells with
    | nil => trivial
    | cons x xs ih =>
      cases x with
      | none => exact ih (fun i a hi => hc (i+1) a hi)
      | some a => exact ⟨hc 0 a rfl, ih (fun i a hi => hc (i+1) a hi)⟩

/-- Dropping captured cells preserves the common term-local prefix. -/
theorem CEnv.Restricts.localPrefix {τ σ : CEnv} {W n} (h : τ.Restricts σ)
    (hs : σ.LocalPrefix W n) : τ.LocalPrefix W n := by
  cases τ with
  | mk f cells =>
    have hc : ∀ (i : Nat) (a : CVal), cells[i]? = some (some a) → a.LocalPrefix W n := by
      intro i a hi
      exact hs.cell (h.2 i a (Option.join_eq_some_iff.mpr hi))
    clear h
    induction cells with
    | nil => trivial
    | cons x xs ih =>
      cases x with
      | none => exact ih (fun i a hi => hc (i+1) a hi)
      | some a => exact ⟨hc 0 a rfl, ih (fun i a hi => hc (i+1) a hi)⟩

end Kernel.Proof.Nbe
