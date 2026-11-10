import Proof.Nbe.SemanticCert
import Proof.Nbe.SemanticRename

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Renaming certificates and their views

A strictly monotone renaming of rigid levels maps a selected view to the view
of the renamed code through the renamed certificate, at a valuation reading
each renamed variable the view reaches as the original (`ViewDen.rename`).
The variables a view reaches are those of the code, of the certificate's
binder types and arguments, and of its sub-certificates' codes, a Π
certificate's fibre excepting its own binder (`CertReach`). -/

universe v

variable {V : Type v} [SetTheory V]

/-- Renaming is injective for injective level maps. -/
theorem CVal.rename_injective {ρ : Nat → Nat} (hρ : Function.Injective ρ) {a b : CVal}
    (h : a.rename ρ = b.rename ρ) : a = b := by
  have hinv : Function.invFun ρ ∘ ρ = id := funext fun j => Function.leftInverse_invFun hρ j
  have := congrArg (CVal.rename (Function.invFun ρ)) h
  rwa [CVal.rename_rename, CVal.rename_rename, hinv, CVal.rename_id, CVal.rename_id] at this

/-- A certificate with renamed codes and levels. -/
def ViewCert.rename (ρ : Nat → Nat) : ViewCert → ViewCert
  | .atom => .atom
  | .pi D k A β dc bc => .pi (D.rename ρ) (ρ k) (A.rename ρ) (β.rename ρ) (dc.rename ρ) (bc.rename ρ)
  | .inst P cP a => .inst (P.rename ρ) (cP.rename ρ) (a.rename ρ)

/-- The rigid variables the view of `c` through a certificate reaches. -/
def CertReach (W : World) : ViewCert → CVal → Nat → CVal → Prop
  | .atom, c, l, ty => Occ W c l ty
  | .pi D k A β dc bc, c, l, ty => Occ W c l ty ∨ Occ W A l ty ∨ CertReach W dc D l ty ∨
      (CertReach W bc β l ty ∧ ¬ (l = k ∧ ty = A))
  | .inst P cP a, c, l, ty => Occ W c l ty ∨ Occ W a l ty ∨ CertReach W cP P l ty

theorem CertReach.occ {W : World} {κ c l ty} (h : Occ W c l ty) : CertReach W κ c l ty := by
  cases κ <;> simp only [CertReach] <;> first | exact h | exact Or.inl h

/-- **Renaming a selected view**: under a strictly monotone renaming, the view
of a code through a certificate is the view of the renamed code through the
renamed certificate, at a valuation reading each renamed variable the view
reaches as the original. -/
theorem ViewDen.rename {W : World} {R : Reading V} {Δ : Ctx}
    (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0) {κ : ViewCert} {θ : Valuation V} {c : CVal}
    {T : TypeShape CVal V} (h : ViewDen W R Δ κ θ c T) (f : Nat → Nat) (hf : StrictMono f)
    (r : Nat → CVal → V) (hr : ∀ l ty, CertReach W κ c l ty → r (f l) (ty.rename f) = θ.rigid l ty) :
    ViewDen W R Δ (κ.rename f) { θ with rigid := r } (c.rename f) (T.mapCode (CVal.rename f)) := by
  induction h generalizing r with
  | atom hX =>
    have := Sem.rename hX hfr f hf r fun l ty ho => hr l ty (CertReach.occ ho)
    simp only [SForm.rename] at this
    exact .atom this
  | @pi θ P D k A β dc bc DV BV _ _ ihD ihB =>
    simp only [ViewCert.rename, TypeShape.mapCode]
    have hD := ihD r fun l ty ho => hr l ty (Or.inr (Or.inr (Or.inl ho)))
    rw [← TypeShape.meaning_mapCode (CVal.rename f) DV]
    refine .pi hD fun x hx => ?_
    rw [TypeShape.meaning_mapCode] at hx
    have h := ihB x hx ((({ θ with rigid := r } : Valuation V)).bind (f k) (A.rename f) x).rigid
      fun l ty ho => by
        by_cases hk : l = k ∧ ty = A
        · obtain ⟨rfl, rfl⟩ := hk
          simp [Valuation.bind]
        · have hne : ¬ (f l = f k ∧ ty.rename f = A.rename f) := fun h =>
            hk ⟨hf.injective h.1, CVal.rename_injective hf.injective h.2⟩
          simp only [Valuation.bind, hk, hne, ↓reduceIte]
          exact hr l ty (Or.inr (Or.inr (Or.inr ⟨ho, hk⟩)))
    exact h
  | @instView θ P cP a τ code D x B _ hx hxD ihP =>
    simp only [ViewCert.rename]
    have hP := ihP r fun l ty ho => hr l ty (Or.inr (Or.inr ho))
    simp only [TypeShape.mapCode] at hP
    have ha := Sem.rename hx hfr f hf r fun l ty ho => hr l ty (Or.inr (Or.inl ho))
    simp only [SForm.rename] at ha
    exact .instView hP ha hxD
  | @instClosure θ d σ b a τ ρ D x Y hcells hd hx hxD hb =>
    simp only [ViewCert.rename, CVal.rename_pi, TypeShape.mapCode]
    have ha := Sem.rename hx hfr f hf r fun l ty ho => hr l ty (Or.inr (Or.inl ho))
    simp only [SForm.rename] at ha
    have hfree : ({ θ with rigid := r } : Valuation V).free Δ = θ.free Δ := rfl
    refine .instClosure (ρ := ρ) (fun i c hi hc => ?_) (by rw [CEnv.subst_rename, hfree]; exact hd) ha hxD
      (by rw [CEnv.subst_rename, hfree]; exact hb)
    rw [CEnv.cell_rename, Option.map_eq_some_iff] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    have := Sem.rename (hcells i c₀ hi hc₀) hfr f hf r fun l ty ho =>
      hr l ty (Or.inr (Or.inr (CertReach.occ (.pi hi hc₀ ho))))
    simpa only [SForm.rename] using this

/-- **Renaming a certified meaning.** -/
theorem Interp.rename {W : World} {R : Reading V} {Δ : Ctx}
    (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0) {κ θ c X} (h : Interp W R Δ κ θ c X)
    (f : Nat → Nat) (hf : StrictMono f) (r : Nat → CVal → V)
    (hr : ∀ l ty, CertReach W κ c l ty → r (f l) (ty.rename f) = θ.rigid l ty) :
    Interp W R Δ (κ.rename f) { θ with rigid := r } (c.rename f) X := by
  obtain ⟨T, hT, rfl⟩ := h
  exact ⟨_, hT.rename hfr f hf r hr, TypeShape.meaning_mapCode _ _⟩

end Kernel.Proof.Nbe
