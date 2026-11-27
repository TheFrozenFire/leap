/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Substitution

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ n m : Nat}
  {Γ : Ctx ζ ℓ 0 n} {u : Level ℓ}
  {e₁ e₂ t t₁ t₂ t₃ : Expr ζ ℓ n}

namespace TypeEqR

theorem mono {K₁ K₂ : HeadRuleSet ζ} (hK : K₁.Le K₂) :
    TypeEqR E K₁ Γ t₁ t₂ →
    TypeEqR E K₂ Γ t₁ t₂ := by
  intro h
  induction h using Relation.TransGen.trans_induction_on with
  | single h =>
    have ⟨u, h⟩ := h
    exact .single ⟨u, h.mono hK⟩
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem toTypeEq :
    TypeEqR E K Γ t₁ t₂ →
    E[Γ] ⊢ t₁ ≡ t₂ typ :=
  mono (HeadRuleSet.Le.all_right K)

theorem ofDefEq :
    E[Γ] ⊢[K] t₁ ≡ t₂ : .sort u →
    TypeEqR E K Γ t₁ t₂ :=
  fun h => .single ⟨u, h⟩

theorem symm :
    TypeEqR E K Γ t₁ t₂ →
    TypeEqR E K Γ t₂ t₁ := by
  intro h
  induction h using Relation.TransGen.trans_induction_on with
  | single h =>
    have ⟨u, h⟩ := h
    exact .single ⟨u, h.symm⟩
  | trans _ _ ih₁ ih₂ => exact ih₂.trans ih₁

theorem trans :
    TypeEqR E K Γ t₁ t₂ →
    TypeEqR E K Γ t₂ t₃ →
    TypeEqR E K Γ t₁ t₃ :=
  Relation.TransGen.trans

theorem conv :
    TypeEqR E K Γ t₁ t₂ →
    E[Γ] ⊢[K] e₁ ≡ e₂ : t₁ →
    E[Γ] ⊢[K] e₁ ≡ e₂ : t₂ := by
  intro h
  suffices goal : E[Γ] ⊢[K] e₁ ≡ e₂ : t₁ ↔ E[Γ] ⊢[K] e₁ ≡ e₂ : t₂ from goal.mp
  induction h using Relation.TransGen.trans_induction_on with
  | single h =>
    have ⟨_, h⟩ := h
    exact ⟨.defeqDF h, .defeqDF h.symm⟩
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem regularity :
    TypeEqR E K Γ t₁ t₂ →
    IsTypeR E K Γ t₁ ∧ IsTypeR E K Γ t₂ := by
  intro h
  induction h using Relation.TransGen.trans_induction_on with
  | single h =>
    have ⟨l, h⟩ := h
    exact ⟨⟨l, h.left⟩, ⟨l, h.right⟩⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.left, ih₂.right⟩

theorem left :
    TypeEqR E K Γ t₁ t₂ →
    IsTypeR E K Γ t₁ :=
  fun h => h.regularity.left

theorem right :
    TypeEqR E K Γ t₁ t₂ →
    IsTypeR E K Γ t₂ :=
  fun h => h.regularity.right

end TypeEqR

namespace TypeEq

theorem ofDefEq :
    E[Γ] ⊢ t₁ ≡ t₂ : .sort u →
    E[Γ] ⊢ t₁ ≡ t₂ typ :=
  TypeEqR.ofDefEq

theorem symm :
    E[Γ] ⊢ t₁ ≡ t₂ typ →
    E[Γ] ⊢ t₂ ≡ t₁ typ :=
  TypeEqR.symm

theorem trans :
    E[Γ] ⊢ t₁ ≡ t₂ typ →
    E[Γ] ⊢ t₂ ≡ t₃ typ →
    E[Γ] ⊢ t₁ ≡ t₃ typ :=
  TypeEqR.trans

theorem conv :
    E[Γ] ⊢ t₁ ≡ t₂ typ →
    E[Γ] ⊢ e₁ ≡ e₂ : t₁ →
    E[Γ] ⊢ e₁ ≡ e₂ : t₂ :=
  TypeEqR.conv

theorem left :
    E[Γ] ⊢ t₁ ≡ t₂ typ →
    E[Γ] ⊢ t₁ typ :=
  TypeEqR.left

theorem right :
    E[Γ] ⊢ t₁ ≡ t₂ typ →
    E[Γ] ⊢ t₂ typ :=
  TypeEqR.right

end TypeEq

theorem IsTypeR.typeEq {t : Expr ζ ℓ n} :
    IsTypeR E K Γ t →
    TypeEqR E K Γ t t :=
  fun ⟨_, h⟩ => .ofDefEq h

theorem IsType.typeEq {t : Expr ζ ℓ n} :
    E[Γ] ⊢ t typ →
    E[Γ] ⊢ t ≡ t typ :=
  IsTypeR.typeEq

theorem DefeqR.snocConvTy {t₁ t₂ : Expr ζ ℓ n} (h : TypeEqR E K Γ t₁ t₂)
    {e₁ e₂ t' : Expr ζ ℓ (n + 1)} :
    E[Γ.snoc t₁] ⊢[K] e₁ ≡ e₂ : t' →
    E[Γ.snoc t₂] ⊢[K] e₁ ≡ e₂ : t' := by
  induction h using Relation.TransGen.trans_induction_on with
  | single h => have ⟨_, h⟩ := h; exact h.snocConv
  | trans _ _ ih₁ ih₂ => exact fun d => ih₂ (ih₁ d)

theorem Defeq.snocConvTy {t₁ t₂ : Expr ζ ℓ n} (h : E[Γ] ⊢ t₁ ≡ t₂ typ)
    {e₁ e₂ t' : Expr ζ ℓ (n + 1)} :
    E[Γ.snoc t₁] ⊢ e₁ ≡ e₂ : t' →
    E[Γ.snoc t₂] ⊢ e₁ ≡ e₂ : t' :=
  DefeqR.snocConvTy h

theorem TypeEqR.snocConvTy {t₁ t₂ : Expr ζ ℓ n}
    {e₁ e₂ : Expr ζ ℓ (n + 1)} :
    TypeEqR E K Γ t₁ t₂ →
    TypeEqR E K (Γ.snoc t₁) e₁ e₂ →
    TypeEqR E K (Γ.snoc t₂) e₁ e₂ := by
  intro h he
  induction he using Relation.TransGen.trans_induction_on with
  | single he =>
    have ⟨_, he⟩ := he
    exact .ofDefEq (DefeqR.snocConvTy h he)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem TypeEq.snocConvTy {t₁ t₂ : Expr ζ ℓ n}
    {e₁ e₂ : Expr ζ ℓ (n + 1)} :
    E[Γ] ⊢ t₁ ≡ t₂ typ →
    E[Γ.snoc t₁] ⊢ e₁ ≡ e₂ typ →
    E[Γ.snoc t₂] ⊢ e₁ ≡ e₂ typ :=
  TypeEqR.snocConvTy

theorem TypeEqR.inst_congr₂ {t e₁ e₂ : Expr ζ ℓ n}
    {e₁' e₂' : Expr ζ ℓ (n + 1)} :
    TypeEqR E K (Γ.snoc t) e₁' e₂' →
    E[Γ] ⊢[K] e₁ ≡ e₂ : t →
    (hK : K.QuotRegular := by exact HeadRuleSet.all_quotRegular) →
    TypeEqR E K Γ (e₁'.inst e₁) (e₂'.inst e₂) := by
  intro h he₁ hK
  induction h using Relation.TransGen.trans_induction_on generalizing e₁ with
  | single h =>
    have ⟨_, h⟩ := h
    exact .ofDefEq (DefeqR.inst_congr₂ h he₁ hK)
  | trans _ _ ih₁ ih₂ => exact (ih₁ he₁).trans (ih₂ he₁.right)

theorem TypeEq.inst_congr₂ {t e₁ e₂ : Expr ζ ℓ n}
    {e₁' e₂' : Expr ζ ℓ (n + 1)} :
    E[Γ.snoc t] ⊢ e₁' ≡ e₂' typ →
    E[Γ] ⊢ e₁ ≡ e₂ : t →
    E[Γ] ⊢ e₁'.inst e₁ ≡ e₂'.inst e₂ typ :=
  fun h he₁ => TypeEqR.inst_congr₂ h he₁ HeadRuleSet.all_quotRegular

theorem TypeEqR.forallE_dom {t₁ t₂ : Expr ζ ℓ n} {t' : Expr ζ ℓ (n + 1)} {v : Level ℓ}
    (h : TypeEqR E K Γ t₁ t₂) :
    E[Γ.snoc t₁] ⊢[K] t' : .sort v →
    TypeEqR E K Γ (.forallE t₁ t') (.forallE t₂ t') := by
  induction h using Relation.TransGen.trans_induction_on with
  | single h =>
    have ⟨_, h⟩ := h
    exact fun hb => .ofDefEq (.forallEDF h hb (DefeqR.snocConvTy (.ofDefEq h) hb))
  | trans h₁ _ ih₁ ih₂ => exact fun hb => (ih₁ hb).trans (ih₂ (DefeqR.snocConvTy h₁ hb))

theorem TypeEq.forallE_dom {t₁ t₂ : Expr ζ ℓ n} {t' : Expr ζ ℓ (n + 1)} {v : Level ℓ}
    (h : E[Γ] ⊢ t₁ ≡ t₂ typ) :
    E[Γ.snoc t₁] ⊢ t' : .sort v →
    E[Γ] ⊢ .forallE t₁ t' ≡ .forallE t₂ t' typ :=
  TypeEqR.forallE_dom h

theorem TypeEqR.lam_dom {t₁ t₂ : Expr ζ ℓ n} {t' e' : Expr ζ ℓ (n + 1)} {v : Level ℓ}
    (h : TypeEqR E K Γ t₁ t₂) :
    E[Γ.snoc t₁] ⊢[K] t' : .sort v →
    E[Γ.snoc t₁] ⊢[K] e' : t' →
    E[Γ] ⊢[K] .lam t₁ e' ≡ .lam t₂ e' : .forallE t₁ t' := by
  induction h using Relation.TransGen.trans_induction_on with
  | single h =>
    have ⟨_, h⟩ := h
    exact fun ht' he' => .lamDF h ht' (DefeqR.snocConvTy (.ofDefEq h) ht') he'
      (DefeqR.snocConvTy (.ofDefEq h) he')
  | trans h₁ _ ih₁ ih₂ =>
    exact fun ht' he' => (ih₁ ht' he').trans ((TypeEqR.forallE_dom h₁ ht').symm.conv
      (ih₂ (DefeqR.snocConvTy h₁ ht') (DefeqR.snocConvTy h₁ he')))

theorem TypeEq.lam_dom {t₁ t₂ : Expr ζ ℓ n} {t' e' : Expr ζ ℓ (n + 1)} {v : Level ℓ}
    (h : E[Γ] ⊢ t₁ ≡ t₂ typ) :
    E[Γ.snoc t₁] ⊢ t' : .sort v →
    E[Γ.snoc t₁] ⊢ e' : t' →
    E[Γ] ⊢ .lam t₁ e' ≡ .lam t₂ e' : .forallE t₁ t' :=
  TypeEqR.lam_dom h

theorem TypeEqR.forallE_cod {t : Expr ζ ℓ n} {t₁' t₂' : Expr ζ ℓ (n + 1)} {u : Level ℓ} :
    E[Γ] ⊢[K] t : .sort u →
    TypeEqR E K (Γ.snoc t) t₁' t₂' →
    TypeEqR E K Γ (.forallE t t₁') (.forallE t t₂') := by
  intro ht h
  induction h using Relation.TransGen.trans_induction_on with
  | single h =>
    have ⟨_, h⟩ := h
    exact .ofDefEq (.forallEDF ht h h)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem TypeEq.forallE_cod {t : Expr ζ ℓ n} {t₁' t₂' : Expr ζ ℓ (n + 1)} {u : Level ℓ} :
    E[Γ] ⊢ t : .sort u →
    E[Γ.snoc t] ⊢ t₁' ≡ t₂' typ →
    E[Γ] ⊢ .forallE t t₁' ≡ .forallE t t₂' typ :=
  TypeEqR.forallE_cod

section

variable {Γ₁ : Ctx ζ ℓ 0 n} {Γ₂ : Ctx ζ ℓ 0 m}

theorem TypeEqR.substitution {σ : Subst ζ ℓ n m} {t₁ t₂ : Expr ζ ℓ n} :
    SubstWFR E K Γ₁ Γ₂ σ →
    TypeEqR E K Γ₁ t₁ t₂ →
    TypeEqR E K Γ₂ (t₁.subst σ) (t₂.subst σ) := by
  intro hσ h
  induction h using Relation.TransGen.trans_induction_on with
  | single h =>
    have ⟨_, h⟩ := h
    exact .ofDefEq (h.substitution hσ)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem TypeEq.substitution {σ : Subst ζ ℓ n m} {t₁ t₂ : Expr ζ ℓ n} :
    E[Γ₂] ⊢ σ ⊣ Γ₁ →
    E[Γ₁] ⊢ t₁ ≡ t₂ typ →
    E[Γ₂] ⊢ t₁.subst σ ≡ t₂.subst σ typ :=
  TypeEqR.substitution

theorem SubstWFR.snocConv {t₁ t₂ : Expr ζ ℓ m} {σ : Subst ζ ℓ n (m + 1)} :
    TypeEqR E K Γ₂ t₁ t₂ →
    SubstWFR E K Γ₁ (Γ₂.snoc t₁) σ →
    SubstWFR E K Γ₁ (Γ₂.snoc t₂) σ :=
  fun h hσ v => DefeqR.snocConvTy h (hσ v)

theorem SubstWF.snocConv {t₁ t₂ : Expr ζ ℓ m} {σ : Subst ζ ℓ n (m + 1)} :
    E[Γ₂] ⊢ t₁ ≡ t₂ typ →
    E[Γ₂.snoc t₁] ⊢ σ ⊣ Γ₁ →
    E[Γ₂.snoc t₂] ⊢ σ ⊣ Γ₁ :=
  SubstWFR.snocConv

end

end Metalean
