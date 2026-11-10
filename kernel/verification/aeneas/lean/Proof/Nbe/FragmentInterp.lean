import Proof.Nbe.FragmentObligations
import Proof.Nbe.SemanticFreshInv
import Proof.Nbe.SemanticRename

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Interpreting the fragment's links

Linked complete codes that are not λ types denote equally (`ProvT.interp`),
by induction on the link:
- a reflexive link's code is free of designated variables, so it denotes
  alike at the source and actual valuations, which agree off the
  designations (`Binds.denotes_fresh`), and it is determinate
  (`ValComplete.determinate`);
- a tag variant of the target denotes what the target denotes
  (`ValDenotes.tagVariant`);
- a designated rigid variable denotes at the source valuation a denotation of
  its argument at the actual one (`Binds`), an argument or the other side's
  binder;
- two evaluations of one occurrence under environments whose mentioned cells
  denote equally denote equally: the soundness of the recorded runs, the
  premise this induction leaves to the cycle. -/

universe v

variable {V : Type v} [SetTheory V]

/-- **A complete code that is not a λ type is determinate**: no λ type is
reachable from it. -/
theorem ValComplete.determinate {W : World} {R : Reading V} (hR : ReadingMatches W R) {Δ θ} {c : CVal}
    (hc : CVal.Complete W c) (hl : ¬ c.IsLamType) : Determinate W R Δ θ c := by
  revert hl
  induction hc with
  | rigid _ _ hnl _ ih => intro _; exact spine_determinate _ _ fun a ha => ih a ha (hnl a ha)
  | loc _ _ _ hnl _ ih => intro _; exact spine_determinate _ _ fun a ha => ih a ha (hnl a ha)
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

/-- **Linked complete codes that are not λ types denote equally**, given the
soundness of the recorded same-occurrence runs: two evaluations of one
occurrence denote equally when the cells the occurrence mentions denote
equally. -/
theorem ProvT.interp {W : World} {R : Reading V} {Δ : Ctx} {tr : Trace} {arg des M θs θ}
    (hR : ReadingMatches W R) (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0)
    (hb : Binds W R Δ arg M θs θ)
    (hocc : ∀ {σ σ' : CEnv} {e c c' ps sc ps' sc' n n'},
      (∀ i c₀ c₀', Mentions W e i → σ.cell i = some c₀ → σ'.cell i = some c₀' →
        ValComplete W c₀ → ValComplete W c₀' → ∀ X₀ Y₀, ValDenotes W R Δ θs c₀ X₀ →
          ValDenotes W R Δ θ c₀' Y₀ → X₀ = Y₀) →
      DerivesT W tr (Δ.rescope ps sc) (.eval σ e c) n → DerivesT W tr (Δ.rescope ps' sc') (.eval σ' e c') n' →
      ValComplete W c → ValComplete W c' → ∀ X Y, ValDenotes W R Δ θs c X → ValDenotes W R Δ θ c' Y → X = Y) :
    ∀ {x y S}, ProvT W tr Δ arg des M x y S → ValComplete W x → ValComplete W y →
      ∀ X Y, ValDenotes W R Δ θs x X → ValDenotes W R Δ θ y Y → X = Y := by
  intro x y S h
  induction h with
  | refl hc hf _ =>
    intro hx _ X Y hX hY
    exact ValComplete.determinate hR hx.1 hx.2 _ _ (hb.denotes_fresh hfr hc hf hX) hY
  | variant _ hv ih =>
    intro hx hy X Y hX hY
    have hvs := TagRel.symm hv
    have hc : ValComplete W _ := ⟨hy.1.tagVariant hvs, (TagVariant.isLamType_iff hvs).not.mp hy.2⟩
    exact ih hx hc X Y hX (hY.tagVariant hy.1 hy.2 hvs)
  | variantL _ hv ih =>
    intro hx hy X Y hX hY
    have hvs := TagRel.symm hv
    have hc : ValComplete W _ := ⟨hx.1.tagVariant hvs, (TagVariant.isLamType_iff hvs).not.mp hx.2⟩
    exact ih hc hy X Y (hX.tagVariant hx.1 hx.2 hvs) hY
  | rigidArg harg =>
    intro _ hy X Y hX hY
    obtain ⟨k', ty', he, rfl⟩ | ⟨_, _, _, _, he, -⟩ | ⟨_, _, _, he, -⟩ := ValDenotes.head_inv hX
    · cases he
      exact ValComplete.determinate hR hy.1 hy.2 _ _ (hb.2.2.2 _ _ _ harg) hY
    · cases he
    · cases he
  | binder _ harg _ _ =>
    intro _ hy X Y hX hY
    obtain ⟨k', ty', he, rfl⟩ | ⟨_, _, _, _, he, -⟩ | ⟨_, _, _, he, -⟩ := ValDenotes.head_inv hX
    · cases he
      exact ValComplete.determinate hR hy.1 hy.2 _ _ (hb.2.2.2 _ _ _ harg) hY
    · cases he
    · cases he
  | sameOcc _ _ _ _ _ he he' ih =>
    intro hx hy X Y hX hY
    exact hocc (fun i c₀ c₀' hm h₀ h₀' hc₀ hc₀' X₀ Y₀ hX₀ hY₀ => ih i c₀ c₀' hm h₀ h₀' hc₀ hc₀' X₀ Y₀ hX₀ hY₀)
      he he' hx hy X Y hX hY

end Kernel.Proof.Nbe
