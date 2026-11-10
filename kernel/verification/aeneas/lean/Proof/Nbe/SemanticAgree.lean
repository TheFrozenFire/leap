import Proof.Nbe.SemanticSupport

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # The semantic judgments read the valuation at reached rigid variables

A denotation, realization or grading at a valuation holds at every valuation
with the same universe assignment and locals that agrees on the rigid
variables the code reaches (`Sem.agree`). -/

universe v

variable {V : Type v} [SetTheory V]

/-- The code a semantic judgment is about. -/
def SForm.code : SForm V → CVal
  | .val _ _ a _ | .realizes _ _ a _ | .graded _ _ a => a

/-- The frame of a semantic judgment. -/
def SForm.frame : SForm V → Ctx
  | .val Δ _ _ _ | .realizes Δ _ _ _ | .graded Δ _ _ => Δ

/-- The valuation of a semantic judgment. -/
def SForm.val' : SForm V → Valuation V
  | .val _ θ _ _ | .realizes _ θ _ _ | .graded _ θ _ => θ

/-- The judgment at the valuation with rigid part `r`. -/
def SForm.withRigid (r : Nat → CVal → V) : SForm V → SForm V
  | .val Δ θ a x => .val Δ { θ with rigid := r } a x
  | .realizes Δ θ τ T => .realizes Δ { θ with rigid := r } τ T
  | .graded Δ θ a => .graded Δ { θ with rigid := r } a

theorem occ_append_left {W : World} {h es e l ty} (ho : Occ W (.neutral h es) l ty) :
    Occ W (.neutral h (es ++ [e])) l ty := by
  cases ho with
  | head => exact .head
  | headTy hh => exact .headTy hh
  | arg hm ho => exact .arg (List.mem_append_left _ hm) ho

theorem occ_append_arg {W : World} {h es a l ty} (ho : Occ W a l ty) :
    Occ W (.neutral h (es ++ [.app a])) l ty :=
  .arg (List.mem_append_right _ (List.mem_singleton.mpr rfl)) ho

/-- **Agreement on reached rigid variables.** -/
theorem Sem.agree {W : World} {R : Reading V} {f : SForm V} (h : Sem W R f)
    (hfr : ∀ i l, f.frame.locals i = some l → l.ty.Below 0) :
    ∀ r : Nat → CVal → V, (∀ l ty, Occ W f.code l ty → f.val'.rigid l ty = r l ty) →
      Sem W R (f.withRigid r) := by
  induction h with
  | @rigid Δ θ k ty =>
    intro r hr
    have : θ.rigid k ty = r k ty := hr k ty .head
    simp only [SForm.withRigid]
    rw [this]
    exact .rigid
  | loc => intro r _; exact .loc
  | const hX => intro r _; exact .const hX
  | spineApp _ _ ihF ihA =>
    intro r hr
    exact .spineApp (ihF hfr r fun l ty ho => hr l ty (occ_append_left ho))
      (ihA hfr r fun l ty ho => hr l ty (occ_append_arg ho))
  | spineProj _ hp ihS =>
    intro r hr
    exact .spineProj (ihS hfr r fun l ty ho => hr l ty (occ_append_left ho)) hp
  | lam _ hd hb ihc =>
    intro r hr
    exact .lam (fun i a hi hc => ihc i a hi hc hfr r fun l ty ho => hr l ty (.lam hi hc ho)) hd hb
  | pi _ hd hb ihc =>
    intro r hr
    exact .pi (fun i a hi hc => ihc i a hi hc hfr r fun l ty ho => hr l ty (.pi hi hc ho)) hd hb
  | lamType _ ih => intro r hr; exact .lamType (ih hfr r hr)
  | sort => intro r _; exact .sort
  | nat hX => intro r _; exact .nat hX
  | str hX => intro r _; exact .str hX
  | rSort => intro r _; exact .rSort
  | rNeutral _ ih => intro r hr; exact .rNeutral (ih hfr r hr)
  | @rPi Δ θ d σ b dc D K β Bk B hd _ hσK hdcK hβ _ he ihD ihB =>
    intro r hr
    have hocc := hd.occ hfr
    refine .rPi hd (ihD hfr r fun l ty ho => ?_) hσK hdcK hβ (fun k hkK x hx => ?_) he
    · obtain ⟨i, a, hi, hc, ha⟩ := hocc l ty ho
      exact hr l ty (.pi (Or.inl hi) hc ha)
    · have h := ihB k hkK x hx hfr
        ((({ θ with rigid := r } : Valuation V)).bind k dc x).rigid fun l ty ho => ?_
      · exact h
      · show (θ.bind k dc x).rigid l ty = _
        by_cases hk : l = k ∧ ty = dc
        · simp [Valuation.bind, hk]
        · simp only [Valuation.bind, hk, ↓reduceIte]
          show θ.rigid l ty = r l ty
          rcases envOcc_push ((hβ k hkK).occ hfr l ty ho) with h' | ⟨i, a, hi, hc, ha⟩
          · cases h' with
            | head => exact absurd ⟨rfl, rfl⟩ hk
            | headTy hh =>
              cases hh with
              | rigid ho' =>
                obtain ⟨j, a, hj, hc, ha⟩ := hocc l ty ho'
                exact hr l ty (.pi (Or.inl hj) hc ha)
            | arg hm => simp at hm
          · exact hr l ty (.pi (Or.inr hi) hc ha)
  | @rLamType Δ θ d σ b D K β Bk B _ hdK hσK hβ _ he ihD ihB =>
    intro r hr
    refine .rLamType (ihD hfr r fun l ty ho => hr l ty (.lamTypeDom ho)) hdK hσK hβ
      (fun k hkK x hx => ?_) he
    have h := ihB k hkK x hx hfr
      ((({ θ with rigid := r } : Valuation V)).bind k d x).rigid fun l ty ho => ?_
    · exact h
    · show (θ.bind k d x).rigid l ty = _
      by_cases hk : l = k ∧ ty = d
      · simp [Valuation.bind, hk]
      · simp only [Valuation.bind, hk, ↓reduceIte]
        show θ.rigid l ty = r l ty
        rcases envOcc_push ((hβ k hkK).occ hfr l ty ho) with h' | ⟨i, a, hi, hc, ha⟩
        · cases h' with
          | head => exact absurd ⟨rfl, rfl⟩ hk
          | headTy hh => cases hh with | rigid ho' => exact hr l ty (.lamTypeDom ho')
          | arg hm => simp at hm
        · exact hr l ty (.lamTypeEnv hi hc ha)
  | gHead => intro r _; exact .gHead
  | gApp _ _ _ _ hc ih1 ih2 ih3 ih4 =>
    intro r hr
    exact .gApp (ih1 hfr r fun l ty ho => hr l ty (occ_append_left ho))
      (ih2 hfr r fun l ty ho => hr l ty (occ_append_arg ho))
      (ih3 hfr r fun l ty ho => hr l ty (occ_append_left ho))
      (ih4 hfr r fun l ty ho => hr l ty (occ_append_arg ho)) hc
  | gProj _ ih => intro r hr; exact .gProj (ih hfr r fun l ty ho => hr l ty (occ_append_left ho))
  | gLam _ _ hd hb ihg ihv =>
    intro r hr
    exact .gLam (fun i a hi hc => ihg i a hi hc hfr r fun l ty ho => hr l ty (.lam hi hc ho))
      (fun i a hi hc => ihv i a hi hc hfr r fun l ty ho => hr l ty (.lam hi hc ho)) hd hb
  | gPi _ _ hd hb ihg ihv =>
    intro r hr
    exact .gPi (fun i a hi hc => ihg i a hi hc hfr r fun l ty ho => hr l ty (.pi hi hc ho))
      (fun i a hi hc => ihv i a hi hc hfr r fun l ty ho => hr l ty (.pi hi hc ho)) hd hb
  | gLamType _ hg ih => intro r hr; exact .gLamType (ih hfr r hr) hg
  | gSort => intro r _; exact .gSort
  | gNat => intro r _; exact .gNat
  | gStr => intro r _; exact .gStr

end Kernel.Proof.Nbe
