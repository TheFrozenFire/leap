/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Inductive.Basic

@[expose] public section

namespace Metalean

open CategoryTheory

variable {ζ₁ ζ₂ : Sigs} {ℓ ℓ' n nfields arity : Nat}
  {ι : IndSig} {target : ι.SortIdx}

variable (fd : RecField ζ₁ ι nfields arity target)
  (I : Inductive ζ₁ ι)
  (pre : ζ₁ ⟶ ζ₂)
  (η : Head ζ₁ (.inductive ι))
  (ls : Fin ι.nlevels → Level ℓ)
  (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
  (σ : Subst ζ₁ ℓ (ι.nparams + nfields) n)
  (fieldSubst : Subst ζ₁ ℓ (ι.nparams + nfields) n)
  (ls' : Param ℓ → Level ℓ')

namespace RecField

def instantiatedTelescope :
    Ctx ζ₁ ℓ n (n + arity) :=
  Ctx.substN fieldSubst arity fd.tele{ls}

def instantiatedIndices :
    Fin (ι.allNindices target) → Expr ζ₁ ℓ (n + arity) :=
  fun i => ((fd.indices i).instSelf η){ls}.subst (fieldSubst.liftN arity)

@[simp] theorem instantiatedTelescope_id :
    fd.instantiatedTelescope ls Subst.id = fd.tele{ls} :=
  letI := Subst.category ζ₁ ℓ
  (Ctx.substFunctor _).map_id_apply _ _

@[simp] theorem instantiatedIndices_id :
    fd.instantiatedIndices η ls Subst.id = fun i => ((fd.indices i).instSelf η){ls} := by
  funext i
  simp [instantiatedIndices]

def instantiatedType : Expr ζ₁ ℓ n :=
  Ctx.pi
    (I.sortType η target ls (fun i => (ps i).wkN arity)
      (fd.instantiatedIndices η ls σ))
    (fd.instantiatedTelescope ls σ)

@[simp] theorem instantiatedTelescope_map
    (fd : RecField ζ₁ ι nfields arity target)
    (ls : Fin ι.nlevels → Level ℓ) (fieldSubst : Subst ζ₁ ℓ (ι.nparams + nfields) n) :
    (fd.instantiatedTelescope ls fieldSubst).map pre =
      (fd.map pre).instantiatedTelescope ls (fieldSubst.map pre) :=
  (Ctx.map_substN pre fieldSubst arity _).trans
    (congrArg (Ctx.substN _ _) (Ctx.map_instL pre ls fd.tele))

@[simp] theorem instantiatedIndices_map
    (fd : RecField ζ₁ ι nfields arity target)
    (η : Head ζ₁ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) (fieldSubst : Subst ζ₁ ℓ (ι.nparams + nfields) n)
    (i : Fin (ι.allNindices target)) :
    (fd.instantiatedIndices η ls fieldSubst i).map pre =
      (fd.map pre).instantiatedIndices (η.map pre) ls (fieldSubst.map pre) i := by
  simp only [instantiatedIndices, Expr.map_subst, Expr.map_instL, Expr.map_instSelf,
    Subst.map_liftN]
  rfl

theorem instantiatedType_of_arity_eq_zero
    (h : arity = 0)
    (I : Inductive ζ₁ ι)
    (η : Head ζ₁ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (σ : Subst ζ₁ ℓ (ι.nparams + nfields) n) :
    ∃ is : Fin (ι.allNindices target) → Expr ζ₁ ℓ n,
      fd.instantiatedType I η ls ps σ = I.sortType η target ls ps is := by
  subst h
  exact ⟨fd.instantiatedIndices η ls σ, by simp! [instantiatedType, instantiatedTelescope]⟩

theorem instantiatedType_of_arity_eq_zero_primary {s₀ : Fin ι.nsorts}
    (fd : RecField ζ₁ ι nfields arity (.inl s₀))
    (h : arity = 0)
    (I : Inductive ζ₁ ι)
    (η : Head ζ₁ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (σ : Subst ζ₁ ℓ (ι.nparams + nfields) n) :
    ∃ is : Fin (ι.nindices s₀) → Expr ζ₁ ℓ n,
      fd.instantiatedType I η ls ps σ = .ind η s₀ ls ps is :=
  fd.instantiatedType_of_arity_eq_zero h I η ls ps σ

@[simp] theorem instantiatedType_map :
    (fd.instantiatedType I η ls ps σ).map pre =
      (fd.map pre).instantiatedType (I.map pre) (η.map pre) ls
        (fun i => (ps i).map pre) (σ.map pre) := by
  refine (Ctx.map_pi pre _ _).trans (congrArg₂ Ctx.pi ?_ ?_)
  · rw [Inductive.sortType_map]
    congr 1
    · funext i
      exact Expr.map_wkN pre (ps i) arity
    · funext i
      exact instantiatedIndices_map pre fd η ls σ i
  · exact instantiatedTelescope_map pre fd ls σ

@[simp] theorem instantiatedTelescope_instL :
    (fd.instantiatedTelescope ls fieldSubst){ls'} =
      fd.instantiatedTelescope ls{ls'} fieldSubst{ls'} := by
  simp [instantiatedTelescope, InstLevel.inst_tuple]

@[simp] theorem instantiatedIndices_instL (i : Fin (ι.allNindices target)) :
    (fd.instantiatedIndices η ls fieldSubst i){ls'} =
      fd.instantiatedIndices η ls{ls'} fieldSubst{ls'} i := by
  simp [instantiatedIndices]

@[simp] theorem instantiatedType_instL :
    (fd.instantiatedType I η ls ps fieldSubst){ls'} =
      fd.instantiatedType I η ls{ls'} ps{ls'} fieldSubst{ls'} := by
  simp [instantiatedType, InstLevel.inst_tuple]

end RecField

end Metalean
