import Proof.Inductive.IndependentPositive
import Proof.Spec.BlockAccessibility
import ConLeche.Verify.Denote.Lemmas
import ConLeche.Verify.Denote.Shift

open ConLeche ConLeche.SetTheory

namespace Kernel.Proof.ModelConstruction
open Semantics ConLeche.Term ConLeche.Verify
open Kernel.Proof.Inductive (mentionsLocal)

/-! ## Readings that avoid locals -/

theorem mentionsLocal_instantiate1 {i d : Nat} (hid : i ≠ d) (ty : ConLeche.Expr) :
    ∀ (e : ConLeche.Expr) (k : Nat), mentionsLocal i (e.instantiate1 (.fvar d ty) k) = mentionsLocal i e := by
  intro e
  induction e with
  | bvar j =>
    intro k
    simp only [ConLeche.Expr.instantiate1]
    split
    · simp [mentionsLocal, hid]
    · split <;> simp [mentionsLocal]
  | fvar => intro k; rfl
  | sort => intro k; rfl
  | const => intro k; rfl
  | lit => intro k; rfl
  | app f a ihf iha => intro k; simp [ConLeche.Expr.instantiate1, mentionsLocal, ihf, iha]
  | lam t b iht ihb => intro k; simp [ConLeche.Expr.instantiate1, mentionsLocal, iht, ihb]
  | forallE t b iht ihb => intro k; simp [ConLeche.Expr.instantiate1, mentionsLocal, iht, ihb]
  | letE t v b iht ihv ihb => intro k; simp [ConLeche.Expr.instantiate1, mentionsLocal, iht, ihv, ihb]
  | proj s j e ih => intro k; simp [ConLeche.Expr.instantiate1, mentionsLocal, ih]

theorem noBVar_projNV' {P : Nat → Prop} : ∀ (k : Nat) {e : Term}, NoBVar P e → NoBVar P (projNV k e)
  | 0, _, h => h
  | k + 1, _, h => noBVar_projNV' (P := P) k (e := .snd _) h

/-- **A reading avoids the positions of the locals its expression does not mention**: at depth `d`, a level in `S` is never mentioned, so its position `d - 1 - level` is absent from the reading. -/
theorem denote_noBVar {acval : Name → (Name → Nat) → Term} {env : Env} {φ : Name → Nat}
    (hcl : ∀ n ψ, Term.Closed (acval n ψ)) {S : Nat → Prop} :
    ∀ (d : Nat) (e : ConLeche.Expr) {ea : Term}, e.fvarsBelow d → (∀ i, S i → i < d) →
      (∀ i, S i → mentionsLocal i e = false) →
      denote acval env φ d e = some ea → NoBVar (fun p => p < d ∧ S (d - 1 - p)) ea := by
  intro d e
  induction d, e using denote.induct (env := env) with
  | case1 d u =>
    intro ea _ _ _ h
    rw [denote] at h
    cases h; trivial
  | case2 d idx ty =>
    intro ea hws _ hm h
    rw [denote] at h
    cases h
    simp only [ConLeche.Expr.fvarsBelow] at hws
    rintro ⟨-, hS⟩
    have := hm _ hS
    simp only [mentionsLocal] at this
    rw [show d - 1 - (d - 1 - idx) = idx by omega] at this
    simp at this
  | case3 d n us ci hf hlen =>
    intro ea _ _ _ h
    rw [denote, hf] at h
    dsimp only at h
    rw [ite_eq_left hlen] at h
    cases h
    exact NoBVar_of_bvarsBelow (hcl _ _) fun _ _ => Nat.zero_le _
  | case4 d n us ci hf hlen =>
    intro ea _ _ _ h
    rw [denote, hf] at h
    dsimp only at h
    rw [ite_eq_right hlen] at h
    exact nomatch h
  | case5 d n us hf =>
    intro ea _ _ _ h
    rw [denote, hf] at h
    exact nomatch h
  | case6 d ty body ihty ihbody =>
    intro ea hws hS hm h
    obtain ⟨ta, ba, hta, hba, rfl⟩ := denote_forallE_inv h
    simp only [ConLeche.Expr.fvarsBelow] at hws
    simp only [mentionsLocal, Bool.or_eq_false_iff] at hm
    refine ⟨ihty hws.1 hS (fun i hi => (hm i hi).1) hta, ?_⟩
    have hb := ihbody (ConLeche.Expr.fvarsBelow_instantiate1 0 hws.2) (fun i hi => by have := hS i hi; omega)
      (fun i hi => by
        rw [mentionsLocal_instantiate1 (by have := hS i hi; omega)]; exact (hm i hi).2) hba
    refine NoBVar.mono (fun p hp => ?_) hb
    cases p with
    | zero => exact hp.elim
    | succ p => exact ⟨by have := hp.1; omega, by have := hp.2; rwa [show d + 1 - 1 - (p + 1) = d - 1 - p by omega]⟩
  | case7 d ty body ihty ihbody =>
    intro ea hws hS hm h
    rw [denote] at h
    rcases hta : denote acval env φ d ty with _ | ta
    · rw [hta] at h; exact nomatch h
    rw [hta] at h
    rcases hba : denote acval env φ (d + 1) (body.instantiate1 (.fvar d ty)) with _ | ba
    · rw [hba] at h; exact nomatch h
    rw [hba] at h
    cases h
    simp only [ConLeche.Expr.fvarsBelow] at hws
    simp only [mentionsLocal, Bool.or_eq_false_iff] at hm
    refine ⟨ihty hws.1 hS (fun i hi => (hm i hi).1) hta, ?_⟩
    have hb := ihbody (ConLeche.Expr.fvarsBelow_instantiate1 0 hws.2) (fun i hi => by have := hS i hi; omega)
      (fun i hi => by
        rw [mentionsLocal_instantiate1 (by have := hS i hi; omega)]; exact (hm i hi).2) hba
    refine NoBVar.mono (fun p hp => ?_) hb
    cases p with
    | zero => exact hp.elim
    | succ p => exact ⟨by have := hp.1; omega, by have := hp.2; rwa [show d + 1 - 1 - (p + 1) = d - 1 - p by omega]⟩
  | case8 d fe a ihf iha =>
    intro ea hws hS hm h
    rw [denote] at h
    rcases hfa : denote acval env φ d fe with _ | fa
    · rw [hfa] at h; exact nomatch h
    rw [hfa] at h
    rcases haa : denote acval env φ d a with _ | aa
    · rw [haa] at h; exact nomatch h
    rw [haa] at h
    cases h
    simp only [ConLeche.Expr.fvarsBelow] at hws
    simp only [mentionsLocal, Bool.or_eq_false_iff] at hm
    exact ⟨ihf hws.1 hS (fun i hi => (hm i hi).1) hfa, iha hws.2 hS (fun i hi => (hm i hi).2) haa⟩
  | case9 d ty val body ihty ihv ihbody =>
    intro ea hws hS hm h
    obtain ⟨-, va, ba, -, hva, hba, rfl⟩ := denote_letE_inv h
    simp only [ConLeche.Expr.fvarsBelow] at hws
    simp only [mentionsLocal, Bool.or_eq_false_iff] at hm
    refine ⟨ihv hws.2.1 hS (fun i hi => (hm i hi).1.2) hva, ?_⟩
    have hb := ihbody (ConLeche.Expr.fvarsBelow_instantiate1 0 hws.2.2) (fun i hi => by have := hS i hi; omega)
      (fun i hi => by
        rw [mentionsLocal_instantiate1 (by have := hS i hi; omega)]; exact (hm i hi).2) hba
    refine NoBVar.mono (fun p hp => ?_) hb
    cases p with
    | zero => exact hp.elim
    | succ p => exact ⟨by have := hp.1; omega, by have := hp.2; rwa [show d + 1 - 1 - (p + 1) = d - 1 - p by omega]⟩
  | case10 d sn i e ihe =>
    intro ea hws hS hm h
    rw [denote] at h
    rcases hea : denote acval env φ d e with _ | ea'
    · rw [hea] at h; exact nomatch h
    rw [hea] at h
    simp only [ConLeche.Expr.fvarsBelow] at hws
    simp only [mentionsLocal] at hm
    have hsub := ihe hws hS hm hea
    replace h : (match env.findProj? sn i with
        | some _ => some (projNV (i + 1) ea')
        | none => none) = some ea := h
    cases hfp : env.findProj? sn i with
    | some entry =>
      rw [hfp] at h
      cases h
      exact noBVar_projNV' _ hsub
    | none =>
      rw [hfp] at h
      exact nomatch h
  | case11 d k hsup =>
    intro ea _ _ _ h
    have h0 : denote acval env φ 0 (.lit (.natVal k)) = some ea := by
      rw [denote, ite_eq_left hsup] at h ⊢; exact h
    exact NoBVar_of_bvarsBelow (denote_bvarsBelow hcl 0 _ (by simp [ConLeche.Expr.WScoped]) rfl h0)
      fun _ _ => Nat.zero_le _
  | case12 d k hsup =>
    intro ea _ _ _ h
    rw [denote, ite_eq_right hsup] at h
    exact nomatch h
  | case13 d s hsup =>
    intro ea _ _ _ h
    have h0 : denote acval env φ 0 (.lit (.strVal s)) = some ea := by
      rw [denote, ite_eq_left hsup] at h ⊢; exact h
    exact NoBVar_of_bvarsBelow (denote_bvarsBelow hcl 0 _ (by simp [ConLeche.Expr.WScoped]) rfl h0)
      fun _ _ => Nat.zero_le _
  | case14 d s hsup =>
    intro ea _ _ _ h
    rw [denote, ite_eq_right hsup] at h
    exact nomatch h
  | case15 d x hxs hfv hc hpi hlam happ hlet hproj hnat hstr =>
    intro ea _ _ _ h
    cases x with
    | bvar i => rw [denote.eq_def] at h; exact nomatch h
    | sort u => exact absurd rfl (hxs u)
    | fvar i ty => exact absurd rfl (hfv i ty)
    | const n vs => exact absurd rfl (hc n vs)
    | forallE ty b => exact absurd rfl (hpi ty b)
    | lam ty b => exact absurd rfl (hlam ty b)
    | app fe a => exact absurd rfl (happ fe a)
    | letE ty v b => exact absurd rfl (hlet ty v b)
    | proj sn i e => exact absurd rfl (hproj sn i e)
    | lit l =>
      cases l with
      | natVal k => exact absurd rfl (hnat k)
      | strVal s => exact absurd rfl (hstr s)

end Kernel.Proof.ModelConstruction
