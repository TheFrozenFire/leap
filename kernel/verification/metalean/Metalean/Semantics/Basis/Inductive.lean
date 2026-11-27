/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Semantics.Basis.Coherence

@[expose] public section

namespace Metalean

open CategoryTheory

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {Γ Γ₁ Γ₂ : CtxCat E ℓ}

namespace CtorHead

variable {α β : Type*} (head : CtorHead ζ)

def projectFields (fields : Fin head.arity → α)
    (project : Fin head.sig.nrecFields → Fin head.ι.nsorts → α) :
    Fin head.arity → α :=
  Fin.append (fun f => fields (f.castAdd head.sig.nrecFields))
    fun f =>
      match head.sig.recursiveTarget f with
      | .inl s' =>
        if head.sig.recursiveArity f = 0 then project f s'
        else fields (Fin.natAdd head.sig.nfields f)
      | .inr _ => fields (Fin.natAdd head.sig.nfields f)

variable {head}

@[simp] theorem projectFields_castAdd (fields : Fin head.arity → α)
    (project : Fin head.sig.nrecFields → Fin head.ι.nsorts → α) (f : Fin head.sig.nfields) :
    head.projectFields fields project (f.castAdd head.sig.nrecFields) = fields (f.castAdd _) :=
  Fin.append_left _ _ f

@[simp] theorem projectFields_natAdd (fields : Fin head.arity → α)
    (project : Fin head.sig.nrecFields → Fin head.ι.nsorts → α) (f : Fin head.sig.nrecFields) :
    head.projectFields fields project (Fin.natAdd head.sig.nfields f) =
      match head.sig.recursiveTarget f with
      | .inl s' =>
        if head.sig.recursiveArity f = 0 then project f s'
        else fields (Fin.natAdd _ f)
      | .inr _ => fields (Fin.natAdd _ f) :=
  Fin.append_right _ _ f

theorem projectFields_rel₂ {R : α → β → Prop} {fields : Fin head.arity → α}
    {fields' : Fin head.arity → β}
    {project : Fin head.sig.nrecFields → Fin head.ι.nsorts → α}
    {project' : Fin head.sig.nrecFields → Fin head.ι.nsorts → β}
    (hfields : ∀ i, R (fields i) (fields' i))
    (hproject : ∀ f s', head.sig.recursiveArity f = 0 → head.sig.recursiveTarget f = .inl s' →
      R (project f s') (project' f s'))
    (i : Fin head.arity) :
    R (head.projectFields fields project i) (head.projectFields fields' project' i) := by
  refine Fin.addCases (fun f => ?_) (fun f => ?_) i
  · rw [projectFields_castAdd, projectFields_castAdd]
    exact hfields _
  · rw [projectFields_natAdd, projectFields_natAdd]
    cases ht : head.sig.recursiveTarget f with
    | inl s' =>
      split_ifs with h
      · exact hproject f s' h ht
      · exact hfields _
    | inr _ => exact hfields _

@[simp] theorem projectFields_self (fields : Fin head.arity → α) :
    head.projectFields fields (fun f _ => fields (Fin.natAdd head.sig.nfields f)) = fields := by
  funext i
  refine Fin.addCases (fun f => ?_) (fun f => ?_) i
  · rw [projectFields_castAdd]
  · rw [projectFields_natAdd]
    cases head.sig.recursiveTarget f <;> simp

theorem projectFields_rel {R : α → β → Prop} {fields : Fin head.arity → α}
    {fields' : Fin head.arity → β}
    {project : Fin head.sig.nrecFields → Fin head.ι.nsorts → α}
    (hfields : ∀ i, R (fields i) (fields' i))
    (hproject : ∀ f s', head.sig.recursiveArity f = 0 → head.sig.recursiveTarget f = .inl s' →
      R (project f s') (fields' (Fin.natAdd head.sig.nfields f)))
    (i : Fin head.arity) : R (head.projectFields fields project i) (fields' i) := by
  simpa using projectFields_rel₂ (project' := fun f _ => fields' (Fin.natAdd head.sig.nfields f))
    hfields hproject i

end CtorHead

def Shape.indProjection (target : IndHead ζ) : Shape Γ → Shape Γ
  | .ctor head names fields =>
    if head.toIndHead = target then
      .ctor head names (head.projectFields fields fun f s' =>
        indProjection ⟨head.η, s'⟩ (fields (Fin.natAdd head.sig.nfields f)))
    else .bot
  | _ => .bot

theorem Basis.IsBottom.indProjection (target : IndHead ζ) {a : Shape Γ} :
    Basis.IsBottom a →
    Basis.IsBottom (a.indProjection target)
  | .bot | .lam _ => .bot
  | .ctor (head := head) (fields := fields) hs hf => by
    simp only [Shape.indProjection]
    split_ifs
    · exact .ctor hs (head.projectFields_rel (R := fun x _ => IsBottom x)
        (fields' := fields) hf fun _ _ _ _ => indProjection _ (hf _))
    · exact .bot

namespace Shape

theorem indProjection_le (target : IndHead ζ) (a : Shape Γ) : a.indProjection target ≤ a := by
  induction a generalizing target with
  | ctor head names fields ih =>
    simp only [indProjection]
    split_ifs
    · exact .ctor (head.projectFields_rel (fun _ => Basis.Le.refl _)
        fun _ _ _ _ => ih _ _)
    · exact Basis.Le.bot _
  | _ => exact Basis.Le.bot _

theorem indProjection_mono (target : IndHead ζ) {a b : Shape Γ} :
    a ≤ b →
    a.indProjection target ≤ b.indProjection target
  | .collapse h => .collapse (h.indProjection target)
  | .ctor (head := head) hf => by
    simp only [indProjection]
    split_ifs
    · exact .ctor (head.projectFields_rel₂ (R := (· ≤ ·)) hf fun _ _ _ _ =>
        indProjection_mono _ (hf _))
    · exact Basis.Le.bot _
  | .sort _ | .forallE _ _ | .lam _ | .ind _ | .quot _ | .quotMk _ => Basis.Le.bot _

@[simp] theorem indProjection_idempotent (target : IndHead ζ) (a : Shape Γ) :
    (a.indProjection target).indProjection target = a.indProjection target := by
  induction a generalizing target with
  | ctor head names fields ih =>
    simp only [indProjection]
    split_ifs
    · simp only [indProjection]
      split_ifs
      refine congrArg _ (funext (head.projectFields_rel (fun _ => rfl) fun f s' hf ht => ?_))
      simpa [hf, ht] using ih _ _
    · rfl
  | _ => rfl

theorem indProjection_map (target : IndHead ζ)
    (arg : (Tm_ Γ₁) → Tm_ Γ₂)
    (pi : Ty.Pair Γ₁ → Ty.Pair Γ₂) (a : Shape Γ₁) :
    (a.map arg pi).indProjection target = (a.indProjection target).map arg pi := by
  induction a generalizing target with
  | ctor head names fields ih =>
    simp only [map, indProjection]
    split_ifs
    · exact congrArg _ (funext (head.projectFields_rel₂
        (R := fun x (y : Shape Γ₁) => x = y.map arg pi) (fun _ => rfl) fun _ _ _ _ => ih _ _))
    · rfl
  | _ => rfl

theorem IsCoherent.indProjection (target : IndHead ζ) {a : Shape Γ} (ha : IsCoherent Γ a) :
    IsCoherent Γ (a.indProjection target) := by
  induction ha generalizing target with
  | @ctor _ _ fields hf ih =>
    simp only [Shape.indProjection]
    split_ifs
    · exact .ctor (CtorHead.projectFields_rel (R := fun x _ => IsCoherent Γ x)
        (fields' := fields) hf fun _ _ _ _ => ih _ _)
    · exact .bot
  | _ => exact .bot

end Shape

end Metalean
