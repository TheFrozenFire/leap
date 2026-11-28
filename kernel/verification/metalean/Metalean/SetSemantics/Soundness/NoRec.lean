/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Consistency.Environment
import Metalean.SetTheory.ZFC.Aczel.Universe

/-! # Family-only soundness (`DefeqNoRec`) and syntactic independence helpers -/

@[expose] public section

universe u

namespace Metalean

open CategoryTheory ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

/-! ## Variable avoidance (`Expr.avoidsVar`) -/

/-- Lift a variable mask under one binder (the new innermost variable is NOT avoided). -/
@[reducible] def liftVarMask {n : Nat} (p : Var n → Bool) : Var (n + 1) → Bool :=
  Fin.lastCases false p

/-- `e.avoidsVar p = true` iff no free variable `v` occurring in `e` has `p v = true`. -/
def Expr.avoidsVar {ζ : Sigs} {ℓ : Nat} : {n : Nat} → (Var n → Bool) → Expr ζ ℓ n → Bool
  | _, p, .var v => !(p v)
  | _, _, .sort _ => true
  | _, _, .const _ _ => true
  | _, p, .ind _ _ _ ps is =>
      (List.finRange _).all (fun i => (ps i).avoidsVar p) &&
      (List.finRange _).all (fun i => (is i).avoidsVar p)
  | _, p, .ctor _ _ _ _ ps fds recFds =>
      (List.finRange _).all (fun i => (ps i).avoidsVar p) &&
      (List.finRange _).all (fun i => (fds i).avoidsVar p) &&
      (List.finRange _).all (fun i => (recFds i).avoidsVar p)
  | _, p, .recr _ _ _ _ ps ms mins is maj =>
      (List.finRange _).all (fun i => (ps i).avoidsVar p) &&
      (List.finRange _).all (fun s => (ms (.inl s)).avoidsVar p) &&
      (List.finRange _).all (fun a => (ms (.inr a)).avoidsVar p) &&
      (List.finRange _).all (fun s => (List.finRange _).all (fun c => (mins (.inl s) c).avoidsVar p)) &&
      (List.finRange _).all (fun a => (List.finRange _).all (fun c => (mins (.inr a) c).avoidsVar p)) &&
      (List.finRange _).all (fun i => (is i).avoidsVar p) &&
      maj.avoidsVar p
  | _, p, .quot _ _ α r => α.avoidsVar p && r.avoidsVar p
  | _, p, .quotMk _ _ α r a => α.avoidsVar p && r.avoidsVar p && a.avoidsVar p
  | _, p, .quotLift _ _ _ α r β f h a =>
      α.avoidsVar p && r.avoidsVar p && β.avoidsVar p &&
      f.avoidsVar p && h.avoidsVar p && a.avoidsVar p
  | _, p, .quotInd _ _ α r β f a =>
      α.avoidsVar p && r.avoidsVar p && β.avoidsVar p && f.avoidsVar p && a.avoidsVar p
  | _, p, .app f a => f.avoidsVar p && a.avoidsVar p
  | _, p, .lam t b => t.avoidsVar p && b.avoidsVar (liftVarMask p)
  | _, p, .forallE t b => t.avoidsVar p && b.avoidsVar (liftVarMask p)
  | _, p, .letE t v b => t.avoidsVar p && v.avoidsVar p && b.avoidsVar (liftVarMask p)

private theorem all_finRange_iff {k : Nat} {f : Fin k → Bool} :
    (List.finRange k).all f = true ↔ ∀ i : Fin k, f i = true := by
  simp [List.all_eq_true]

theorem Expr.denote_eq_of_avoidsVar {ζ : Sigs} {ℓ : Nat} {ε : Atom ζ ℓ → ZFSet.{u}}
    {ν : Param ℓ → Nat} :
    ∀ {n : Nat} {p : Var n → Bool} {e : Expr ζ ℓ n}
      {γ₁ γ₂ : Slots.{u} n},
      e.avoidsVar p = true →
      (∀ v, p v = false → γ₁ v = γ₂ v) →
      ε[ν; γ₁]⟦e⟧ = ε[ν; γ₂]⟦e⟧
  | _, p, .var v, γ₁, γ₂, h, hγ => by
      simp only [avoidsVar, Bool.not_eq_true'] at h
      exact hγ v h
  | _, _, .sort _, _, _, _, _ => rfl
  | _, _, .const _ _, _, _, _, _ => rfl
  | _, p, .ind η s ls ps is, γ₁, γ₂, h, hγ => by
      simp only [avoidsVar, Bool.and_eq_true, all_finRange_iff] at h
      simp only [Expr.denote]
      apply congrArg ε; congr 1
      · funext i; exact denote_eq_of_avoidsVar (h.1 i) hγ
      · funext i; exact denote_eq_of_avoidsVar (h.2 i) hγ
  | _, p, .ctor η s c ls ps fds recFds, γ₁, γ₂, h, hγ => by
      simp only [avoidsVar, Bool.and_eq_true, all_finRange_iff] at h
      simp only [Expr.denote]
      apply congrArg ε; congr 1
      · funext i; exact denote_eq_of_avoidsVar (h.1.1 i) hγ
      · funext i; exact denote_eq_of_avoidsVar (h.1.2 i) hγ
      · funext i; exact denote_eq_of_avoidsVar (h.2 i) hγ
  | _, p, .recr η s ls l ps ms mins is maj, γ₁, γ₂, h, hγ => by
      simp only [avoidsVar, Bool.and_eq_true, all_finRange_iff] at h
      obtain ⟨⟨⟨⟨⟨⟨hps, hmsL⟩, hmsR⟩, hminsL⟩, hminsR⟩, his⟩, hmaj⟩ := h
      simp only [Expr.denote]
      apply congrArg ε; congr 1
      · funext i; exact denote_eq_of_avoidsVar (hps i) hγ
      · funext t
        cases t with
        | inl s' => exact denote_eq_of_avoidsVar (hmsL s') hγ
        | inr a' => exact denote_eq_of_avoidsVar (hmsR a') hγ
      · funext t c
        cases t with
        | inl s' => exact denote_eq_of_avoidsVar (hminsL s' c) hγ
        | inr a' => exact denote_eq_of_avoidsVar (hminsR a' c) hγ
      · funext i; exact denote_eq_of_avoidsVar (his i) hγ
      · exact denote_eq_of_avoidsVar hmaj hγ
  | _, p, .quot η l α r, γ₁, γ₂, h, hγ => by
      simp only [avoidsVar, Bool.and_eq_true] at h
      simp only [Expr.denote, denote_eq_of_avoidsVar h.1 hγ, denote_eq_of_avoidsVar h.2 hγ]
  | _, p, .quotMk η l α r a, γ₁, γ₂, h, hγ => by
      simp only [avoidsVar, Bool.and_eq_true] at h
      simp only [Expr.denote, denote_eq_of_avoidsVar h.1.1 hγ,
        denote_eq_of_avoidsVar h.1.2 hγ, denote_eq_of_avoidsVar h.2 hγ]
  | _, p, .quotLift η l₁ l₂ α r β f h' a, γ₁, γ₂, h, hγ => by
      simp only [avoidsVar, Bool.and_eq_true] at h
      simp only [Expr.denote, denote_eq_of_avoidsVar h.1.1.1.1.1 hγ,
        denote_eq_of_avoidsVar h.1.1.1.1.2 hγ, denote_eq_of_avoidsVar h.1.1.1.2 hγ,
        denote_eq_of_avoidsVar h.1.1.2 hγ, denote_eq_of_avoidsVar h.1.2 hγ,
        denote_eq_of_avoidsVar h.2 hγ]
  | _, p, .quotInd η l α r β f a, γ₁, γ₂, h, hγ => by
      simp only [avoidsVar, Bool.and_eq_true] at h
      simp only [Expr.denote, denote_eq_of_avoidsVar h.1.1.1.1 hγ,
        denote_eq_of_avoidsVar h.1.1.1.2 hγ, denote_eq_of_avoidsVar h.1.1.2 hγ,
        denote_eq_of_avoidsVar h.1.2 hγ, denote_eq_of_avoidsVar h.2 hγ]
  | _, p, .app f a, γ₁, γ₂, h, hγ => by
      simp only [avoidsVar, Bool.and_eq_true] at h
      simp only [Expr.denote, denote_eq_of_avoidsVar h.1 hγ, denote_eq_of_avoidsVar h.2 hγ]
  | _, p, .lam t b, γ₁, γ₂, h, hγ => by
      simp only [avoidsVar, Bool.and_eq_true] at h
      simp only [Expr.denote]
      rw [denote_eq_of_avoidsVar h.1 hγ]
      refine Aczel.lam_congr fun x _ => denote_eq_of_avoidsVar h.2 ?_
      intro v hv
      cases v using Fin.lastCases with
      | last => simp
      | cast v =>
        simp only [liftVarMask, Fin.lastCases_castSucc] at hv
        simpa [Slots.snoc] using hγ v hv
  | _, p, .forallE t b, γ₁, γ₂, h, hγ => by
      simp only [avoidsVar, Bool.and_eq_true] at h
      simp only [Expr.denote]
      rw [denote_eq_of_avoidsVar h.1 hγ]
      refine Aczel.pi_congr fun x _ => denote_eq_of_avoidsVar h.2 ?_
      intro v hv
      cases v using Fin.lastCases with
      | last => simp
      | cast v =>
        simp only [liftVarMask, Fin.lastCases_castSucc] at hv
        simpa [Slots.snoc] using hγ v hv
  | _, p, .letE t v b, γ₁, γ₂, h, hγ => by
      simp only [avoidsVar, Bool.and_eq_true] at h
      simp only [Expr.denote]
      rw [denote_eq_of_avoidsVar h.1.2 hγ]
      refine denote_eq_of_avoidsVar h.2 ?_
      intro w hw
      cases w using Fin.lastCases with
      | last => simp
      | cast w =>
        simp only [liftVarMask, Fin.lastCases_castSucc] at hw
        simpa [Slots.snoc] using hγ w hw

theorem Expr.avoidsVar_instL {ζ : Sigs} {ℓ ℓ' : Nat} (ls : Param ℓ → Level ℓ') :
    ∀ {n : Nat} {p : Var n → Bool} (e : Expr ζ ℓ n),
      (e{ls}).avoidsVar p = e.avoidsVar p
  | _, _, .var _ => rfl
  | _, _, .sort _ => rfl
  | _, _, .const _ _ => rfl
  | _, p, .ind _ _ _ ps is => by
      simp only [Expr.inst_ind, avoidsVar, InstLevel.inst_apply]
      congr 1
      · exact congrArg (List.finRange _).all (funext fun i => avoidsVar_instL ls (ps i))
      · exact congrArg (List.finRange _).all (funext fun i => avoidsVar_instL ls (is i))
  | _, p, .ctor _ _ _ _ ps fds recFds => by
      simp only [Expr.inst_ctor, avoidsVar, InstLevel.inst_apply]
      congr 1; congr 1
      · exact congrArg (List.finRange _).all (funext fun i => avoidsVar_instL ls (ps i))
      · exact congrArg (List.finRange _).all (funext fun i => avoidsVar_instL ls (fds i))
      · exact congrArg (List.finRange _).all (funext fun i => avoidsVar_instL ls (recFds i))
  | _, p, .recr _ _ _ _ ps ms mins is maj => by
      simp only [Expr.inst_recr, avoidsVar, InstLevel.inst_apply]
      congr 1
      · congr 1
        · congr 1
          · congr 1
            · congr 1
              · congr 1
                · exact congrArg (List.finRange _).all (funext fun i => avoidsVar_instL ls (ps i))
                · exact congrArg (List.finRange _).all (funext fun s => avoidsVar_instL ls (ms (.inl s)))
              · exact congrArg (List.finRange _).all (funext fun a => avoidsVar_instL ls (ms (.inr a)))
            · exact congrArg (List.finRange _).all (funext fun s =>
                congrArg (List.finRange _).all (funext fun c => avoidsVar_instL ls (mins (.inl s) c)))
          · exact congrArg (List.finRange _).all (funext fun a =>
              congrArg (List.finRange _).all (funext fun c => avoidsVar_instL ls (mins (.inr a) c)))
        · exact congrArg (List.finRange _).all (funext fun i => avoidsVar_instL ls (is i))
      · exact avoidsVar_instL ls maj
  | _, p, .quot _ _ α r => by simp [avoidsVar, avoidsVar_instL ls]
  | _, p, .quotMk _ _ α r a => by simp [avoidsVar, avoidsVar_instL ls]
  | _, p, .quotLift _ _ _ α r β f h a => by simp [avoidsVar, avoidsVar_instL ls]
  | _, p, .quotInd _ _ α r β f a => by simp [avoidsVar, avoidsVar_instL ls]
  | _, p, .app f a => by simp [avoidsVar, avoidsVar_instL ls]
  | _, p, .lam t b => by simp [avoidsVar, avoidsVar_instL ls]
  | _, p, .forallE t b => by simp [avoidsVar, avoidsVar_instL ls]
  | _, p, .letE t v b => by simp [avoidsVar, avoidsVar_instL ls]

/-! ## Uniform self-occurrences (`Expr.SelfUniform`) -/

/-- Every occurrence of `Head.here` in `e` is `.ind .here s Level.param (fun p => .var p) is`
with uniformly self-uniform `is` (no `.ctor .here` or `.recr .here`). -/
def Expr.SelfUniform {ζ₀ : Sigs} {ι : IndSig} :
    {n : Nat} → (hn : ι.nparams ≤ n) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n → Prop
  | _, _, .var _ => True
  | _, _, .sort _ => True
  | _, _, .const _ _ => True
  | _, hn, .ind η _ ls ps is =>
      (match η with
      | .here => ls = Level.param ∧ ∀ p : Fin ι.nparams, ps p = .var ⟨p.val, by omega⟩
      | .there _ => ∀ p, (ps p).SelfUniform hn) ∧
      (∀ i, (is i).SelfUniform hn)
  | _, hn, .ctor η _ _ _ ps fds recFds =>
      (match η with
      | .here => False
      | .there _ => True) ∧
      (∀ p, (ps p).SelfUniform hn) ∧
      (∀ f, (fds f).SelfUniform hn) ∧
      (∀ r, (recFds r).SelfUniform hn)
  | _, hn, .recr η _ _ _ ps ms mins is maj =>
      (match η with
      | .here => False
      | .there _ => True) ∧
      (∀ p, (ps p).SelfUniform hn) ∧
      (∀ t, (ms t).SelfUniform hn) ∧
      (∀ t c, (mins t c).SelfUniform hn) ∧
      (∀ i, (is i).SelfUniform hn) ∧
      maj.SelfUniform hn
  | _, hn, .quot _ _ α r => α.SelfUniform hn ∧ r.SelfUniform hn
  | _, hn, .quotMk _ _ α r a => α.SelfUniform hn ∧ r.SelfUniform hn ∧ a.SelfUniform hn
  | _, hn, .quotLift _ _ _ α r β f h a =>
      α.SelfUniform hn ∧ r.SelfUniform hn ∧ β.SelfUniform hn ∧
      f.SelfUniform hn ∧ h.SelfUniform hn ∧ a.SelfUniform hn
  | _, hn, .quotInd _ _ α r β f a =>
      α.SelfUniform hn ∧ r.SelfUniform hn ∧ β.SelfUniform hn ∧ f.SelfUniform hn ∧ a.SelfUniform hn
  | _, hn, .app f a => f.SelfUniform hn ∧ a.SelfUniform hn
  | _, hn, .lam t b => t.SelfUniform hn ∧ b.SelfUniform (by omega)
  | _, hn, .forallE t b => t.SelfUniform hn ∧ b.SelfUniform (by omega)
  | _, hn, .letE t v b => t.SelfUniform hn ∧ v.SelfUniform hn ∧ b.SelfUniform (by omega)

theorem Expr.denote_eq_of_selfUniform {ζ₀ : Sigs} {ι : IndSig}
    {ε₁ ε₂ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    {ε₀ : Atom ζ₀ 0 → ZFSet.{u}}
    (hm₁ : AtomsMap (.step .refl) ε₀ ε₁)
    (hm₂ : AtomsMap (.step .refl) ε₀ ε₂)
    {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    (hself : ∀ s vis, ε₁ (.ind .here s ls vps vis) = ε₂ (.ind .here s ls vps vis))
    {n : Nat} {e : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n}
    {hn : ι.nparams ≤ n} {γ : Slots.{u} n}
    (hsu : e.SelfUniform hn)
    (hγ : ∀ p : Fin ι.nparams, γ ⟨p.val, by omega⟩ = vps p) :
    ε₁[γ]⟦e{ls}⟧ = ε₂[γ]⟦e{ls}⟧ := by
  induction e with
  | var _ => rfl
  | sort _ => rfl
  | const η _ =>
      cases η with
      | there η₀ =>
        simp only [Expr.inst_const, Expr.denote]
        exact (congrFun hm₁ (.const η₀ _)).trans (congrFun hm₂ (.const η₀ _)).symm
  | ind η s ls' ps is ihp ihi =>
      unfold SelfUniform at hsu
      obtain ⟨hη, his⟩ := hsu
      cases η with
      | here =>
        obtain ⟨rfl, hps⟩ := hη
        simp only [Expr.inst_ind, Expr.denote, InstLevel.inst_apply]
        have hls : InstLevel.inst ls (Level.param (ℓ := ι.nlevels)) = ls := funext fun _ => rfl
        have hvps : (fun p => ε₁[γ]⟦(ps p){ls}⟧) = vps := by
          funext p; rw [hps p]; exact hγ p
        have hvps₂ : (fun p => ε₂[γ]⟦(ps p){ls}⟧) = vps := by
          funext p; rw [hps p]; exact hγ p
        have hvis : (fun i => ε₁[γ]⟦(is i){ls}⟧) = fun i => ε₂[γ]⟦(is i){ls}⟧ :=
          funext fun i => ihi i (his i) hγ
        rw [hls, hvps, hvps₂, hvis]
        exact hself s _
      | there η₀ =>
        simp only [Expr.inst_ind, Expr.denote, InstLevel.inst_apply]
        have hvps : (fun p => ε₁[γ]⟦(ps p){ls}⟧) = fun p => ε₂[γ]⟦(ps p){ls}⟧ :=
          funext fun p => ihp p (hη p) hγ
        have hvis : (fun i => ε₁[γ]⟦(is i){ls}⟧) = fun i => ε₂[γ]⟦(is i){ls}⟧ :=
          funext fun i => ihi i (his i) hγ
        rw [hvps, hvis]
        exact (congrFun hm₁ (.ind η₀ s _ _ _)).trans (congrFun hm₂ (.ind η₀ s _ _ _)).symm
  | ctor η s c ls' ps fds recFds ihp ihf ihr =>
      obtain ⟨hη, hps, hfds, hrecs⟩ := hsu
      cases η with
      | here => exact hη.elim
      | there η₀ =>
        simp only [Expr.inst_ctor, Expr.denote, InstLevel.inst_apply]
        rw [show (fun p => ε₁[γ]⟦(ps p){ls}⟧) = fun p => ε₂[γ]⟦(ps p){ls}⟧ from
              funext fun p => ihp p (hps p) hγ,
            show (fun f => ε₁[γ]⟦(fds f){ls}⟧) = fun f => ε₂[γ]⟦(fds f){ls}⟧ from
              funext fun f => ihf f (hfds f) hγ,
            show (fun r => ε₁[γ]⟦(recFds r){ls}⟧) = fun r => ε₂[γ]⟦(recFds r){ls}⟧ from
              funext fun r => ihr r (hrecs r) hγ]
        exact (congrFun hm₁ (.ctor η₀ s c _ _ _ _)).trans (congrFun hm₂ (.ctor η₀ s c _ _ _ _)).symm
  | recr η s ls' l ps ms mins is maj ihp ihm ihmin ihi ihmaj =>
      obtain ⟨hη, hps, hms, hmins, his, hmaj⟩ := hsu
      cases η with
      | here => exact hη.elim
      | there η₀ =>
        simp only [Expr.inst_recr, Expr.denote, InstLevel.inst_apply]
        rw [show (fun p => ε₁[γ]⟦(ps p){ls}⟧) = fun p => ε₂[γ]⟦(ps p){ls}⟧ from
              funext fun p => ihp p (hps p) hγ,
            show (fun t => ε₁[γ]⟦InstLevel.inst ls ms t⟧) = fun t => ε₂[γ]⟦InstLevel.inst ls ms t⟧ from
              funext fun t => ihm t (hms t) hγ,
            show (fun t c => ε₁[γ]⟦(mins t c){ls}⟧) = fun t c => ε₂[γ]⟦(mins t c){ls}⟧ from
              funext fun t => funext fun c => ihmin t c (hmins t c) hγ,
            show (fun i => ε₁[γ]⟦(is i){ls}⟧) = fun i => ε₂[γ]⟦(is i){ls}⟧ from
              funext fun i => ihi i (his i) hγ,
            ihmaj hmaj hγ]
        exact (congrFun hm₁ (.recr η₀ s _ _ _ _ _ _ _)).trans
          (congrFun hm₂ (.recr η₀ s _ _ _ _ _ _ _)).symm
  | quot η l α r ihα ihr =>
      cases η with
      | there η₀ =>
        obtain ⟨hα, hr⟩ := hsu
        simp only [Expr.inst_quot, Expr.denote, ihα hα hγ, ihr hr hγ]
        exact (congrFun hm₁ (.quot η₀ _ _ _)).trans (congrFun hm₂ (.quot η₀ _ _ _)).symm
  | quotMk η l α r a ihα ihr iha =>
      cases η with
      | there η₀ =>
        obtain ⟨hα, hr, ha⟩ := hsu
        simp only [Expr.inst_quotMk, Expr.denote, ihα hα hγ, ihr hr hγ, iha ha hγ]
        exact (congrFun hm₁ (.quotMk η₀ _ _ _ _)).trans (congrFun hm₂ (.quotMk η₀ _ _ _ _)).symm
  | quotLift η l₁ l₂ α r β f h' a ihα ihr ihβ ihf ihh iha =>
      cases η with
      | there η₀ =>
        obtain ⟨hα, hr, hβ, hf, hh, ha⟩ := hsu
        simp only [Expr.inst_quotLift, Expr.denote,
          ihα hα hγ, ihr hr hγ, ihβ hβ hγ, ihf hf hγ, ihh hh hγ, iha ha hγ]
        exact (congrFun hm₁ (.quotLift η₀ _ _ _ _ _ _ _ _)).trans
          (congrFun hm₂ (.quotLift η₀ _ _ _ _ _ _ _ _)).symm
  | quotInd η l α r β f a ihα ihr ihβ ihf iha =>
      cases η with
      | there η₀ =>
        obtain ⟨hα, hr, hβ, hf, ha⟩ := hsu
        simp only [Expr.inst_quotInd, Expr.denote,
          ihα hα hγ, ihr hr hγ, ihβ hβ hγ, ihf hf hγ, iha ha hγ]
        exact (congrFun hm₁ (.quotInd η₀ _ _ _ _ _ _)).trans
          (congrFun hm₂ (.quotInd η₀ _ _ _ _ _ _)).symm
  | app f a ihf iha =>
      obtain ⟨hf, ha⟩ := hsu
      change Aczel.app ε₁[γ]⟦f{ls}⟧ ε₁[γ]⟦a{ls}⟧ = Aczel.app ε₂[γ]⟦f{ls}⟧ ε₂[γ]⟦a{ls}⟧
      rw [ihf hf hγ, iha ha hγ]
  | lam t b iht ihb =>
      obtain ⟨ht, hb⟩ := hsu
      simp only [Expr.inst_lam, Expr.denote, iht ht hγ]
      exact Aczel.lam_congr fun x _ =>
        ihb (hn := by omega) hb (fun p => by
          have hp : p.val < _ := Nat.lt_of_lt_of_le p.isLt hn
          simpa [Slots.snoc, Fin.snoc, hp] using hγ p)
  | forallE t b iht ihb =>
      obtain ⟨ht, hb⟩ := hsu
      simp only [Expr.inst_forallE, Expr.denote, iht ht hγ]
      exact Aczel.pi_congr fun x _ =>
        ihb (hn := by omega) hb (fun p => by
          have hp : p.val < _ := Nat.lt_of_lt_of_le p.isLt hn
          simpa [Slots.snoc, Fin.snoc, hp] using hγ p)
  | letE t v b iht ihv ihb =>
      obtain ⟨_, hv, hb⟩ := hsu
      simp only [Expr.inst_letE, Expr.denote, ihv hv hγ]
      exact ihb (hn := by omega) hb (fun p => by
        have hp : p.val < _ := Nat.lt_of_lt_of_le p.isLt hn
        simpa [Slots.snoc, Fin.snoc, hp] using hγ p)

/-! ## Soundness of `DefeqNoRec` for any family-only assignment extending `m : Env.Model E₀` -/

theorem soundness_noRec {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (m : Env.Model.{u} E₀)
    {ε : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hatoms : AtomsMap (.step .refl) m.atoms ε)
    (hself : ∀ s ls vps vis, ε (.ind .here s ls vps vis) ∈ S_ (I.level{ls}.eval ![]))
    {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) 0 0 n}
    {e₁ e₂ t : Expr (ζ₀.snoc (.inductive ι)) 0 n}
    (h : DefeqNoRec E₀ I Γ e₁ e₂ t) :
    ∀ γ : Slots.{u} n, ε[![]] ⊨ γ : Γ → ε[γ] ⊨ e₁ ≡ e₂ : t := by
  let step : E₀.as ⟶ (E₀.snoc (.inductive I)).as := .step .refl
  intro γ hρ
  induction h with
  | var _ => exact ⟨rfl, hρ _⟩
  | symm _ ih => exact (ih γ hρ).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ γ hρ).trans (ih₂ γ hρ)
  | sortDF =>
    refine ⟨rfl, ?_⟩
    simpa! using sort_mem_succ _
  | defeqDF _ _ iht ihe =>
    have ht := iht γ hρ
    have he := ihe γ hρ
    exact ⟨he.eq, ht.eq ▸ he.mem⟩
  | proofIrrel _ _ _ ihp ih₁ ih₂ =>
    have hp := ihp γ hρ
    have h₁ := ih₁ γ hρ
    have h₂ := ih₂ γ hρ
    exact ⟨eq_of_mem_truth hp.mem h₁.mem h₂.mem, h₁.mem⟩
  | forallEDF _ _ _ iht ihbody _ =>
    have ht := iht γ hρ
    have hbody := fun x hx => ihbody (γ.snoc x) (hρ.snoc hx)
    refine ⟨?_, ?_⟩
    · change Aczel.pi _ _ = Aczel.pi _ _
      rw [← ht.eq]
      exact Aczel.pi_congr fun x hx => (hbody x hx).eq
    · change Aczel.pi _ _ ∈ S_ _
      rw [Level.eval_imax]
      refine pi_mem_sort_imax ht.mem fun x hx => ?_
      rw [app_map hx]
      exact (hbody x hx).mem
  | lamDF _ _ _ _ _ iht _ _ ihbody _ =>
    have ht := iht γ hρ
    have hbody := fun x hx => ihbody (γ.snoc x) (hρ.snoc hx)
    refine ⟨?_, ?_⟩
    · change Aczel.lam _ _ = Aczel.lam _ _
      rw [← ht.eq]
      exact Aczel.lam_congr fun x hx => (hbody x hx).eq
    · refine Aczel.lam_mem_piMap fun x hx => ?_
      rw [app_map hx]
      exact (hbody x hx).mem
  | appDF _ _ _ _ _ _ _ ihf iha _ =>
    have hf := ihf γ hρ
    have ha := iha γ hρ
    refine ⟨congr(Aczel.app $hf.eq $ha.eq), ?_⟩
    simp only [Expr.denote_inst]
    have h := Aczel.app_mem hf.mem ha.mem
    rwa [app_map ha.mem] at h
  | @beta n Γ _ _ e t body bt _ _ _ _ _ _ _ _ ihbody ihe _ _ =>
    have he := ihe γ hρ
    have hbody := ihbody (γ.snoc ε[γ]⟦e⟧) (hρ.snoc he.mem)
    have heq : ε[γ]⟦Expr.app (.lam t body) e⟧ = ε[γ]⟦body.inst e⟧ := by
      simpa! using Aczel.app_lam he.mem
    exact ⟨heq, by simpa [heq] using hbody.mem⟩
  | zeta _ _ _ _ _ _ _ ihbody =>
    have hbody := ihbody γ hρ
    exact ⟨by simp!, by simpa! using hbody.mem⟩
  | @eta n Γ _ _ e t bt _ _ _ _ _ _ _ _ _ ihe =>
    have he := ihe γ hρ
    have heq : ε[γ]⟦Expr.lam t (.app e.wk (.var (Fin.last n)))⟧ = ε[γ]⟦e⟧ := by
      simpa! using Aczel.lam_app he.mem
    exact ⟨heq, heq ▸ he.mem⟩
  | @constDF _ _ _ _ η ls _ _ hK _ =>
    cases η with
    | there η₀ =>
      refine ⟨rfl, ?_⟩
      have hmem := m.sound.constMem η₀ ls
      have hhat : ε (.const (.there η₀) ls) = m.atoms (.const η₀ ls) := congrFun hatoms (.const η₀ ls)
      have hty : ((E₀.snoc (.inductive I)).get (.there η₀)).constType =
          (E₀.get η₀).constType.map step.sigs :=
        (Entry.constTypeNatTrans _ _).naturality_apply step.sigs (E₀.get η₀)
      simp only [Expr.denote, Expr.denote_wkClosed, hty, ← Expr.map_instL,
        Expr.denote_map step.sigs hatoms, hhat]
      exact hmem
  | @indDF _ _ ι₁ η s ls ps₁ ps₂ is₁ is₂ _ _ hK ihps ihis =>
    cases η with
    | here =>
      refine ⟨?_, ?_⟩
      · simp only [Expr.denote]
        rw [funext fun p => (ihps p γ hρ).eq, funext fun i => (ihis i γ hρ).eq]
      · exact hself s ls _ _
    | there η₀ =>
      exact (m.sound.inductiveRules η₀ ls step hatoms).ind
        (fun p => ihps p γ hρ) (fun i => ihis i γ hρ)
  | @ctorDF _ _ _ η _ _ ls _ _ _ _ _ _ _ _ _ _ _ _ _ _ hK ihps ihfields ihrecFields _ _ _ =>
    cases η with
    | here => cases hK
    | there η₀ =>
      exact (m.sound.inductiveRules η₀ ls step hatoms).ctor
        (fun p => ihps p γ hρ) (fun f => ihfields f γ hρ) (fun f => ihrecFields f γ hρ)
  | @recrDF _ _ _ η _ ls _ _ _ _ _ _ _ _ _ _ _ hallowed _ _ _ _ _ _ hK ihps ihms ihmins ihis ihmaj _ =>
    cases η with
    | here => cases hK
    | there η₀ =>
      exact (m.sound.inductiveRules η₀ ls step hatoms).recr hallowed
        (fun p => ihps p γ hρ) (fun s => ihms s γ hρ) (fun s c => ihmins s c γ hρ)
        (fun i => ihis i γ hρ) (ihmaj γ hρ)
  | @iota _ _ _ η _ _ ls _ _ _ _ _ _ hallowed _ _ _ _ _ _ _ _ hK ihps ihms ihmins ihfields ihrecFields _ _ _ =>
    cases η with
    | here => cases hK
    | there η₀ =>
      exact (m.sound.inductiveRules η₀ ls step hatoms).iota hallowed
        (fun p => ihps p γ hρ) (fun s => ihms s γ hρ) (fun s c => ihmins s c γ hρ)
        (fun f => ihfields f γ hρ) (fun f => ihrecFields f γ hρ)
  | @auxIota _ _ _ η _ _ ls _ _ _ _ _ _ hallowed _ _ _ _ _ _ _ _ hK ihps ihms ihmins ihfields ihrecFields _ _ _ =>
    cases η with
    | here => cases hK
    | there η₀ =>
      exact (m.sound.inductiveRules η₀ ls step hatoms).auxIota hallowed
        (fun p => ihps p γ hρ) (fun s => ihms s γ hρ) (fun s c => ihmins s c γ hρ)
        (fun f => ihfields f γ hρ) (fun f => ihrecFields f γ hρ)
  | @etaStruct _ _ _ η _ _ ls _ _ _ hstruct _ _ _ hK ihps ihmaj _ =>
    cases η with
    | here => cases hK
    | there η₀ =>
      exact (m.sound.inductiveRules η₀ ls step hatoms).etaStruct hstruct
        (fun p => ihps p γ hρ) (ihmaj γ hρ)
  | @quotDF _ _ η _ _ _ _ _ _ _ _ ihα ihr =>
    cases η with
    | there η₀ =>
      exact ((m.sound.quotientRules η₀).map step hatoms).rules .refl
        (funext fun a => congrArg ε ((Atom.functor _).map_id_apply _ a)) |>.quot (ihα γ hρ) (ihr γ hρ)
  | @quotMkDF _ _ η _ _ _ _ _ _ _ _ _ _ _ ihα ihr iha =>
    cases η with
    | there η₀ =>
      exact ((m.sound.quotientRules η₀).map step hatoms).rules .refl
        (funext fun a => congrArg ε ((Atom.functor _).map_id_apply _ a)) |>.quotMk
          (ihα γ hρ) (ihr γ hρ) (iha γ hρ)
  | quotLiftDF _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    cases ‹Head _ .quot› with
    | there η₀ =>
      exact ((m.sound.quotientRules η₀).map step hatoms).rules .refl
        (funext fun a => congrArg ε ((Atom.functor _).map_id_apply _ a)) |>.quotLift
          (ihα γ hρ) (ihr γ hρ) (ihβ γ hρ) (ihf γ hρ) (ihh γ hρ) (iha γ hρ)
  | quotIndDF _ _ _ _ _ _ _ ihα ihr ihβ ihf iha _ =>
    cases ‹Head _ .quot› with
    | there η₀ =>
      exact ((m.sound.quotientRules η₀).map step hatoms).rules .refl
        (funext fun a => congrArg ε ((Atom.functor _).map_id_apply _ a)) |>.quotInd
          (ihα γ hρ) (ihr γ hρ) (ihβ γ hρ) (ihf γ hρ) (iha γ hρ)
  | quotIota _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha ihlhs ihrhs =>
    cases ‹Head _ .quot› with
    | there η₀ =>
      exact ((m.sound.quotientRules η₀).map step hatoms).rules .refl
        (funext fun a => congrArg ε ((Atom.functor _).map_id_apply _ a)) |>.quotIota
          (ihα γ hρ) (ihr γ hρ) (ihβ γ hρ) (ihf γ hρ) (ihh γ hρ) (iha γ hρ)
          (ihlhs γ hρ) (ihrhs γ hρ)
  | @delta _ _ _ η ls _ _ _ hK _ _ =>
    cases η with
    | there η₀ =>
      have hmem := m.sound.constMem η₀ ls
      have hdef := m.sound.defEq η₀ ls
      have hhat : ε (.const (.there η₀) ls) = m.atoms (.const η₀ ls) := congrFun hatoms (.const η₀ ls)
      have hty : ((E₀.snoc (.inductive I)).get (.there η₀)).constType =
          (E₀.get η₀).constType.map step.sigs :=
        (Entry.constTypeNatTrans _ _).naturality_apply step.sigs (E₀.get η₀)
      have hval : ((E₀.snoc (.inductive I)).get (.there η₀)).defValue =
          (E₀.get η₀).defValue.map step.sigs :=
        (Entry.defValueNatTrans _).naturality_apply step.sigs (E₀.get η₀)
      refine ⟨?_, ?_⟩
      · simp only [Expr.denote, Expr.denote_wkClosed, hval, ← Expr.map_instL,
          Expr.denote_map step.sigs hatoms, hhat]
        exact hdef
      · simp only [Expr.denote, Expr.denote_wkClosed, hty, ← Expr.map_instL,
          Expr.denote_map step.sigs hatoms, hhat]
        exact hmem

theorem typeEq_noRec_denote {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (m : Env.Model.{u} E₀)
    {ε : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hatoms : AtomsMap (.step .refl) m.atoms ε)
    (hself : ∀ s ls vps vis, ε (.ind .here s ls vps vis) ∈ S_ (I.level{ls}.eval ![]))
    {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) 0 0 n}
    {t₁ t₂ : Expr (ζ₀.snoc (.inductive ι)) 0 n}
    (h : TypeEqNoRec E₀ I Γ t₁ t₂)
    (γ : Slots.{u} n) (hρ : ε[![]] ⊨ γ : Γ) :
    ε[γ]⟦t₁⟧ = ε[γ]⟦t₂⟧ := by
  induction h with
  | single h =>
    obtain ⟨_, hd⟩ := h
    exact (soundness_noRec m hatoms hself hd γ hρ).eq
  | tail _ h ih =>
    obtain ⟨_, hd⟩ := h
    exact ih.trans (soundness_noRec m hatoms hself hd γ hρ).eq

end Metalean
