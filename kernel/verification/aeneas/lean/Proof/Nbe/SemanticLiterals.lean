import Proof.Nbe.SemanticSpec

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Literals through their constructor forms

A numeral means its constructor form's denotation. The constructor codes the
kernel builds for numerals use the known constants, whose names the reading
pins, so they mean the same. -/

universe v

variable {V : Type v} [SetTheory V]

theorem ValDenotes.const_inv {W : World} {R : Reading V} {Δ θ n us c x}
    (h : ValDenotes W R Δ θ (.neutral (.const n us c) []) x) : R.ConstDen n us θ.φ x := by
  generalize ha : (CVal.neutral (.const n us c) [] : CVal) = a at h
  cases h with
  | const hX => cases ha; exact hX
  | rigid | loc => cases ha
  | spineApp => simp at ha
  | spineProj => simp at ha
  | lam | pi | lamType | sort | nat | str => cases ha

theorem ValDenotes.nat_inv {W : World} {R : Reading V} {Δ θ k x}
    (h : ValDenotes W R Δ θ (.nat k) x) : R.NatDen θ.φ k x := by
  generalize ha : (CVal.nat k : CVal) = a at h
  cases h <;> cases ha
  assumption

/-- A neutral applied to one more argument denotes its function's denotation
applied to the argument's. -/
theorem ValDenotes.app_inv {W : World} {R : Reading V} {Δ θ h es a x}
    (hx : ValDenotes W R Δ θ (.neutral h (es ++ [.app a])) x) :
    ∃ F A, ValDenotes W R Δ θ (.neutral h es) F ∧ ValDenotes W R Δ θ a A ∧ x = app F A := by
  generalize hc : (CVal.neutral h (es ++ [.app a]) : CVal) = c at hx
  cases hx with
  | spineApp hF hA =>
    simp only [CVal.neutral.injEq] at hc
    obtain ⟨rfl, hes⟩ := hc
    obtain ⟨rfl, he⟩ := List.append_inj' hes rfl
    cases he
    exact ⟨_, _, hF, hA, rfl⟩
  | spineProj =>
    simp only [CVal.neutral.injEq] at hc
    have := congrArg List.getLast? hc.2
    simp at this
  | rigid | loc | const => simp at hc
  | lam | pi | lamType | sort | nat | str => cases hc

/-- The assignment of a constant used without universe arguments. -/
theorem substOf_nil (ps : List ConLeche.Name) (φ : Assign) :
    substOf ps [] φ = Level.substFn φ ps [] := substOf_eval ps [] φ

/-- A known constant read without universe arguments means its pinned name's
denotation at those arguments. -/
theorem constDen_known {W : World} {R : Reading V} (hR : ReadingMatches W R) {k : Option Std.U32}
    {nm : ConLeche.Name} (hk : (k, nm) ∈ knownNames W.known) {n φ x} (hn : k = some n)
    (hx : R.ConstDen n [] φ x) : Denotes R.cval R.image φ (fun _ => pt) (.const nm []) x := by
  obtain ⟨nm', ci, hr, hf, hl, rfl⟩ := hx
  obtain rfl := hr.functional (hR.known _ hk n hn)
  rw [substOf_nil]
  exact .const hf hl

/-- **The constructor codes of a numeral mean its constructor form.** -/
theorem natCtor_denotes {W : World} {R : Reading V} (hR : ReadingMatches W R) {Δ θ k c x}
    (hc : NatCtor W k c) (hx : ValDenotes W R Δ θ c x) : R.NatDen θ.φ k x := by
  cases k with
  | zero =>
    obtain ⟨z, ⟨hz, -⟩, cl, -, rfl⟩ := hc
    exact constDen_known hR (by simp [knownNames]) hz hx.const_inv
  | succ k =>
    obtain ⟨s, cl, ⟨hs, -⟩, -, rfl⟩ := hc
    obtain ⟨F, A, hF, hA, rfl⟩ := ValDenotes.app_inv (es := []) hx
    exact .app (constDen_known hR (by simp [knownNames]) hs hF.const_inv) (.natLit hA.nat_inv)

end Kernel.Proof.Nbe
