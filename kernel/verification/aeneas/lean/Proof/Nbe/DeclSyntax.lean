import Proof.Nbe.Judgments

namespace Kernel.Proof.Nbe

/-! # Source expressions of the declarative layer

De Bruijn expressions with parallel renaming and substitution. Substitution
constructs expressions; it never evaluates. A telescope lists binder types,
innermost first, each valid in the telescope after it. -/

/-- A source expression: a bound variable, a sort, an application, a λ or a Π. -/
inductive SExpr where
  | var (i : Nat)
  | sort (u : Lvl)
  | app (f a : SExpr)
  | lam (A b : SExpr)
  | pi (A B : SExpr)

namespace SExpr

/-- A renaming under one more binder. -/
def upRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => ρ i + 1

/-- Parallel renaming. -/
def rename (ρ : Nat → Nat) : SExpr → SExpr
  | var i => var (ρ i)
  | sort u => sort u
  | app f a => app (f.rename ρ) (a.rename ρ)
  | lam A b => lam (A.rename ρ) (b.rename (upRen ρ))
  | pi A B => pi (A.rename ρ) (B.rename (upRen ρ))

/-- A substitution under one more binder. -/
def upSub (σ : Nat → SExpr) : Nat → SExpr
  | 0 => var 0
  | i + 1 => (σ i).rename Nat.succ

/-- Parallel substitution. -/
def subst (σ : Nat → SExpr) : SExpr → SExpr
  | var i => σ i
  | sort u => sort u
  | app f a => app (f.subst σ) (a.subst σ)
  | lam A b => lam (A.subst σ) (b.subst (upSub σ))
  | pi A B => pi (A.subst σ) (B.subst (upSub σ))

/-- The substitution sending variable `0` to `a` and `i + 1` to `σ i`. -/
def scons (a : SExpr) (σ : Nat → SExpr) : Nat → SExpr
  | 0 => a
  | i + 1 => σ i

/-- Instantiation of the outermost bound variable. -/
def inst1 (b a : SExpr) : SExpr := b.subst (scons a var)

theorem upRen_comp (ρ ρ' : Nat → Nat) : upRen ρ' ∘ upRen ρ = upRen (ρ' ∘ ρ) := by
  funext i; cases i <;> rfl

theorem rename_rename (ρ ρ' : Nat → Nat) (a : SExpr) :
    (a.rename ρ).rename ρ' = a.rename (ρ' ∘ ρ) := by
  induction a generalizing ρ ρ' with
  | var => rfl
  | sort => rfl
  | app f a ihf iha => simp only [rename, ihf, iha]
  | lam A b ihA ihb => simp only [rename, ihA, ihb, upRen_comp]
  | pi A B ihA ihB => simp only [rename, ihA, ihB, upRen_comp]

theorem upSub_upRen (σ : Nat → SExpr) (ρ : Nat → Nat) : upSub σ ∘ upRen ρ = upSub (σ ∘ ρ) := by
  funext i; cases i <;> rfl

theorem subst_rename (ρ : Nat → Nat) (σ : Nat → SExpr) (a : SExpr) :
    (a.rename ρ).subst σ = a.subst (σ ∘ ρ) := by
  induction a generalizing ρ σ with
  | var => rfl
  | sort => rfl
  | app f a ihf iha => simp only [rename, subst, ihf, iha]
  | lam A b ihA ihb => simp only [rename, subst, ihA, ihb, upSub_upRen]
  | pi A B ihA ihB => simp only [rename, subst, ihA, ihB, upSub_upRen]

theorem upRen_succ (ρ : Nat → Nat) : upRen ρ ∘ Nat.succ = Nat.succ ∘ ρ := by
  funext i; rfl

theorem rename_upSub (ρ : Nat → Nat) (σ : Nat → SExpr) :
    rename (upRen ρ) ∘ upSub σ = upSub (rename ρ ∘ σ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => simp only [Function.comp, upSub, rename_rename, upRen_succ]

theorem rename_subst (ρ : Nat → Nat) (σ : Nat → SExpr) (a : SExpr) :
    (a.subst σ).rename ρ = a.subst (rename ρ ∘ σ) := by
  induction a generalizing ρ σ with
  | var => rfl
  | sort => rfl
  | app f a ihf iha => simp only [rename, subst, ihf, iha]
  | lam A b ihA ihb => simp only [rename, subst, ihA, ihb, rename_upSub]
  | pi A B ihA ihB => simp only [rename, subst, ihA, ihB, rename_upSub]

theorem upSub_subst (σ τ : Nat → SExpr) :
    (fun i => (upSub σ i).subst (upSub τ)) = upSub (fun i => (σ i).subst τ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [upSub, subst_rename, rename_subst]
    rfl

theorem subst_subst (σ τ : Nat → SExpr) (a : SExpr) :
    (a.subst σ).subst τ = a.subst (fun i => (σ i).subst τ) := by
  induction a generalizing σ τ with
  | var => rfl
  | sort => rfl
  | app f a ihf iha => simp only [subst, ihf, iha]
  | lam A b ihA ihb => simp only [subst, ihA, ihb, upSub_subst]
  | pi A B ihA ihB => simp only [subst, ihA, ihB, upSub_subst]

theorem upSub_var : upSub var = var := by
  funext i; cases i <;> rfl

theorem subst_var (a : SExpr) : a.subst var = a := by
  induction a with
  | var => rfl
  | sort => rfl
  | app f a ihf iha => simp only [subst, ihf, iha]
  | lam A b ihA ihb => simp only [subst, upSub_var, ihA, ihb]
  | pi A B ihA ihB => simp only [subst, upSub_var, ihA, ihB]

theorem upSub_ren (ρ : Nat → Nat) : upSub (var ∘ ρ) = var ∘ upRen ρ := by
  funext i; cases i <;> rfl

theorem rename_eq_subst (ρ : Nat → Nat) (a : SExpr) : a.rename ρ = a.subst (var ∘ ρ) := by
  induction a generalizing ρ with
  | var => rfl
  | sort => rfl
  | app f a ihf iha => simp only [rename, subst, ihf, iha]
  | lam A b ihA ihb => simp only [rename, subst, ihA, ihb, upSub_ren]
  | pi A B ihA ihB => simp only [rename, subst, ihA, ihB, upSub_ren]

/-- Substitution commutes with instantiation. -/
theorem inst1_subst (σ : Nat → SExpr) (b a : SExpr) :
    (b.inst1 a).subst σ = (b.subst (upSub σ)).inst1 (a.subst σ) := by
  simp only [inst1, subst_subst]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => simp only [upSub, subst_rename]; exact (subst_var _).symm

/-- Renaming commutes with instantiation. -/
theorem inst1_rename (ρ : Nat → Nat) (b a : SExpr) :
    (b.inst1 a).rename ρ = (b.rename (upRen ρ)).inst1 (a.rename ρ) := by
  simp only [rename_eq_subst, inst1_subst, upSub_ren]

/-- A weakened expression under a lifted substitution. -/
theorem rename_succ_upSub (σ : Nat → SExpr) (A : SExpr) :
    (A.rename Nat.succ).subst (upSub σ) = (A.subst σ).rename Nat.succ := by
  rw [subst_rename, rename_subst]; rfl

theorem rename_succ_upRen (ρ : Nat → Nat) (A : SExpr) :
    (A.rename Nat.succ).rename (upRen ρ) = (A.rename ρ).rename Nat.succ := by
  rw [rename_rename, rename_rename]; rfl

/-- Instantiating a weakened expression gives it back. -/
theorem inst1_rename_succ (A a : SExpr) : (A.rename Nat.succ).inst1 a = A := by
  simp only [inst1, subst_rename]; exact subst_var A

end SExpr

/-- A telescope: binder types, innermost first. -/
abbrev Tele := List SExpr

/-- The type of variable `i` in a telescope, weakened to the whole telescope. -/
def Tele.lookup : Tele → Nat → Option SExpr
  | [], _ => none
  | A :: _, 0 => some (A.rename Nat.succ)
  | _ :: Γ, i + 1 => (Tele.lookup Γ i).map (SExpr.rename Nat.succ)

end Kernel.Proof.Nbe
