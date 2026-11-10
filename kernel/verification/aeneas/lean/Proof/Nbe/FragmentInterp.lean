import Proof.Nbe.FragmentObligations
import Proof.Nbe.SemanticFreshInv
import Proof.Nbe.SemanticRename

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Denotations across the source and actual valuations

A complete code that is not a λ type is determinate (`ValComplete.determinate`),
and a code free of designated variables below the scope denotes alike at
valuations binding the designations (`Binds.denotes_fresh`). The links'
interpretation builds on both (`ProvT.interp`, `FragmentRun.lean`). -/

universe v

variable {V : Type v} [SetTheory V]

/-- **A complete code that is not a λ type is determinate**: no λ type is
reachable from it. -/
theorem ValComplete.determinate {W : World} {R : Reading V} (hR : ReadingMatches W R) {Δ θ} {c : CVal}
    (hc : CVal.Complete W c) (hl : ¬ c.IsLamType) : Determinate W R Δ θ c := by
  revert hl
  induction hc with
  | rigid _ _ _ hnl _ ih => intro _; exact spine_determinate _ _ fun a ha => ih a ha (hnl a ha)
  | loc _ _ _ _ hnl _ ih => intro _; exact spine_determinate _ _ fun a ha => ih a ha (hnl a ha)
  | const _ hnl ih => intro _; exact spine_determinate _ _ fun a ha => ih a ha (hnl a ha)
  | lamType => intro hl; exact absurd trivial hl
  | sort => intro _ X Y hX hY; rw [hX.sort_inv, hY.sort_inv]
  | nat =>
    intro _ X Y hX hY
    exact Denotes_functional (ValDenotes.nat_inv hX) (ValDenotes.nat_inv hY)
  | str => intro _ X Y hX hY; exact hX.str_inv.functional hY.str_inv
  | unused => intro _ X Y hX; exact hX.unused_inv.elim
  | @lam d σ b hs _ hcl ih =>
    intro _ X Y hX hY
    obtain ⟨ρ, D, F, hc, hD, hF, rfl⟩ := hX.lam_inv
    obtain ⟨ρ', D', F', hc', hD', hF', rfl⟩ := hY.lam_inv
    have hρ : ∀ i, ClosureMentions W d b i → ρ i = ρ' i := by
      intro i hm
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hs i hm)
      exact ih i a hm ha (hcl i a hm ha) _ _ (hc i a hm ha) (hc' i a hm ha)
    obtain rfl : D = D' := (hD.local hR fun i hm => hρ i (Or.inl hm)).functional hD'
    exact lamV_congr fun x hx => ((hF x hx).local hR
      (push_agree (P := Mentions W b) fun i hm => hρ i (Or.inr hm))).functional (hF' x hx)
  | @pi d σ b hs _ hcl ih =>
    intro _ X Y hX hY
    obtain ⟨ρ, D, B, hc, hD, hB, rfl⟩ := hX.pi_inv
    obtain ⟨ρ', D', B', hc', hD', hB', rfl⟩ := hY.pi_inv
    have hρ : ∀ i, ClosureMentions W d b i → ρ i = ρ' i := by
      intro i hm
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hs i hm)
      exact ih i a hm ha (hcl i a hm ha) _ _ (hc i a hm ha) (hc' i a hm ha)
    obtain rfl : D = D' := (hD.local hR fun i hm => hρ i (Or.inl hm)).functional hD'
    exact piV_congr fun x hx => ((hB x hx).local hR
      (push_agree (P := Mentions W b) fun i hm => hρ i (Or.inr hm))).functional (hB' x hx)

/-- **A code free of designated variables denotes alike** at valuations
binding the designations, in a frame whose local types mention no rigid
variable. -/
theorem Binds.denotes_fresh {W : World} {R : Reading V} {Δ arg M θs θ} {x : CVal} {X : V}
    (hb : Binds W R Δ arg M θs θ) (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0)
    (hx : x.Below M) (hf : DesigFresh arg x) (h : ValDenotes W R Δ θs x X) : ValDenotes W R Δ θ x X := by
  have hagree : ∀ l ty, Occ W x l ty → θs.rigid l ty = θ.rigid l ty := by
    intro l ty ho
    rcases hA : arg l ty with _ | a
    · exact hb.2.2.1 l ty (ho.below_pair hx).1 hA
    · exact absurd rfl (Occ.level_ne ho (hf l ty a hA))
  have h' := Sem.agree (f := .val Δ θs x X) h hfr θ.rigid hagree
  have heq : ({ θs with rigid := θ.rigid } : Valuation V) = θ := by
    obtain ⟨φs, rs, ls⟩ := θs
    obtain ⟨φ, r, l⟩ := θ
    obtain ⟨hφ, hl, -, -⟩ := hb
    simp only at hφ hl
    subst hφ hl
    rfl
  simp only [SForm.withRigid] at h'
  rw [heq] at h'
  exact h'

end Kernel.Proof.Nbe
