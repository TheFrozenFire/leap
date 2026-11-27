/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Defs
import Metalean.Typing.Substitution
import Metalean.Syntax.Substitution
import Metalean.Meta.InductionCases

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ ℓ' n : Nat}
  {Γ : Ctx ζ ℓ 0 n} {e e₁ e₂ t : Expr ζ ℓ n}

private theorem auxParams_instL_fun {ι : IndSig} (I : Inductive ζ ι)
    (η : Head ζ (.inductive ι)) (a : Fin ι.nnested)
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n) (ls' : Param ℓ → Level ℓ') :
    (I.auxParams η a ls ps){ls'} = I.auxParams η a ls{ls'} ps{ls'} :=
  funext fun q => by simp

theorem DefeqR.instLevel (ls : Param ℓ → Level ℓ') :
    E[Γ] ⊢[K] e₁ ≡ e₂ : t →
    E[Γ{ls}] ⊢[K] e₁{ls} ≡ e₂{ls} : t{ls} := by
  intro d
  induction_cases d with c =>
    simp -failIfUnchanged [Ctx.get_instL, -Sum.forall, auxParams_instL_fun] at *
    apply c <;> solve_by_elim [Inductive.RecAllowed.instL]

theorem Defeq.instLevel (ls : Param ℓ → Level ℓ') :
    E[Γ] ⊢ e₁ ≡ e₂ : t →
    E[Γ{ls}] ⊢ e₁{ls} ≡ e₂{ls} : t{ls} :=
  DefeqR.instLevel ls

theorem TypeEqR.instLevel (ls : Param ℓ → Level ℓ') {t₁ t₂ : Expr ζ ℓ n} :
    TypeEqR E K Γ t₁ t₂ →
    TypeEqR E K Γ{ls} t₁{ls} t₂{ls} := by
  intro h
  induction h using Relation.TransGen.trans_induction_on with
  | single h =>
    have ⟨u, h⟩ := h
    exact .single ⟨u{ls}, by simpa using h.instLevel ls⟩
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem CtxWFR.instLevel (ls : Param ℓ → Level ℓ') :
    CtxWFR E K Γ →
    CtxWFR E K Γ{ls} := by
  intro hΓ
  induction hΓ with
  | nil => exact .nil
  | snoc _ ht ih =>
    have ⟨u, ht⟩ := ht
    exact .snoc ih ⟨u{ls}, ht.instLevel ls⟩

theorem CtxWF.instLevel (ls : Param ℓ → Level ℓ') :
    E[Γ] ⊢ ok →
    E[Γ{ls}] ⊢ ok :=
  CtxWFR.instLevel ls

end Metalean
