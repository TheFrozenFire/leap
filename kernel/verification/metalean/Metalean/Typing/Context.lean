/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.TypeEq
public import Metalean.Syntax.Weakening
import Metalean.Syntax.Substitution

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ n : Nat}
  {Γ : Ctx ζ ℓ 0 n} {t : Expr ζ ℓ n}

theorem IsTypeR.wk (t₁ : Expr ζ ℓ n) :
    IsTypeR E K Γ t →
    IsTypeR E K (Γ.snoc t₁) t.wk :=
  fun ⟨u, h⟩ => ⟨u, h.wk t₁⟩

theorem IsType.wk (t₁ : Expr ζ ℓ n) :
    E[Γ] ⊢ t typ →
    E[Γ.snoc t₁] ⊢ t.wk typ :=
  IsTypeR.wk t₁

theorem DefeqR.wkClosed {e₁ e₂ t : Expr ζ ℓ 0} :
    E[#t[]] ⊢[K] e₁ ≡ e₂ : t →
    E[Γ] ⊢[K] e₁.wkClosed ≡ e₂.wkClosed : t.wkClosed := by
  intro h
  induction Γ with
  | nil => exact h
  | snoc Γ t₃ ih => exact ih.wk t₃

theorem Defeq.wkClosed {e₁ e₂ t : Expr ζ ℓ 0} :
    E[#t[]] ⊢ e₁ ≡ e₂ : t →
    E[Γ] ⊢ e₁.wkClosed ≡ e₂.wkClosed : t.wkClosed :=
  DefeqR.wkClosed

theorem CtxWFR.get (v : Var n) :
    CtxWFR E K Γ →
    IsTypeR E K Γ (Γ.get v) := by
  intro hΓ
  induction hΓ with
  | nil => exact Fin.elim0 v
  | @snoc n Γ t _ ht ih =>
    by_cases hv : v.val = n
    · rw [show Ctx.get v (Γ.snoc t) = t.wk by simp! [hv]]
      exact ht.wk t
    · rw [show Ctx.get v (Γ.snoc t) =
          (Ctx.get (v.castLT (by omega)) Γ).wk by simp [hv]]
      exact (ih (v.castLT (by omega))).wk t

theorem CtxWF.get (v : Var n) :
    E[Γ] ⊢ ok →
    E[Γ] ⊢ Γ.get v typ :=
  CtxWFR.get v

theorem CtxWFR.var (v : Var n) :
    CtxWFR E K Γ →
    E[Γ] ⊢[K] .var v : Γ.get v :=
  fun hΓ => have ⟨_, hv⟩ := CtxWFR.get v hΓ; .var hv

theorem CtxWF.var (v : Var n) :
    E[Γ] ⊢ ok →
    E[Γ] ⊢ .var v : Γ.get v :=
  CtxWFR.var v

theorem SubstWFR.inst {t e : Expr ζ ℓ n} :
    CtxWFR E K Γ →
    E[Γ] ⊢[K] e : t →
    SubstWFR E K (Γ.snoc t) Γ (Subst.id.extend e) := by
  intro hΓ he v
  cases v using Fin.lastCases with
  | last =>
    simpa [Expr.wk_subst_extend] using he
  | cast v =>
    rw [Γ.get_snoc t v.castSucc (Nat.ne_of_lt v.isLt), Subst.extend_castSucc]
    change E[Γ] ⊢[K] .var v : (Γ.get v).wk.inst e
    rw [Expr.inst_wk]
    exact hΓ.var v

theorem SubstWF.inst {t e : Expr ζ ℓ n} :
    E[Γ] ⊢ ok →
    E[Γ] ⊢ e : t →
    E[Γ] ⊢ Subst.id.extend e ⊣ Γ.snoc t :=
  SubstWFR.inst

theorem CtxWFR.varLast :
    CtxWFR E K (Γ.snoc t) →
    E[Γ.snoc t] ⊢[K] .var (Fin.last n) : t.wk :=
  fun hΓ => by simpa using hΓ.var (Fin.last n)

theorem CtxWF.varLast :
    E[Γ.snoc t] ⊢ ok →
    E[Γ.snoc t] ⊢ .var (Fin.last n) : t.wk :=
  CtxWFR.varLast

theorem SubstWFR.id :
    CtxWFR E K Γ →
    SubstWFR E K Γ Γ Subst.id :=
  fun hΓ v => by simp; exact hΓ.var v

theorem SubstWF.id :
    E[Γ] ⊢ ok →
    E[Γ] ⊢ Subst.id ⊣ Γ :=
  SubstWFR.id

theorem SubstWFR.wk (t : Expr ζ ℓ n) :
    CtxWFR E K Γ →
    SubstWFR E K Γ (Γ.snoc t) Subst.wk := by
  intro hΓ v
  rw [Expr.subst_wk]
  have h := (hΓ.var v).wk t
  rw [Expr.var_wk] at h
  exact h

theorem SubstWF.wk (t : Expr ζ ℓ n) :
    E[Γ] ⊢ ok →
    E[Γ.snoc t] ⊢ Subst.wk ⊣ Γ :=
  SubstWFR.wk t

end Metalean
