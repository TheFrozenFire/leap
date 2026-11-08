import Proof.Nbe.DeclSubst

namespace Kernel.Proof.Nbe

/-! # Conversion chains and inversion of typing

A typing derivation ends in its expression's rule followed by conversions.
Conversions are kept as chains of typed type equalities: chaining them needs no
uniqueness of universes. -/

open SExpr

/-- A chain of typed type equalities from `A` to `B`. -/
inductive TyConv (Γ : Tele) : SExpr → SExpr → Prop
  | refl {A} : TyConv Γ A A
  | step {A B C u} : TyConv Γ A B → TyEq Γ B C u → TyConv Γ A C

namespace TyConv

theorem trans {Γ A B C} (h : TyConv Γ A B) (h' : TyConv Γ B C) : TyConv Γ A C := by
  induction h' with
  | refl => exact h
  | step _ hs ih => exact .step ih hs

theorem head {Γ A B C u} (hs : TyEq Γ A B u) (h : TyConv Γ B C) : TyConv Γ A C :=
  (TyConv.step .refl hs).trans h

theorem symm {Γ A B} (h : TyConv Γ A B) : TyConv Γ B A := by
  induction h with
  | refl => exact .refl
  | step _ hs ih => exact head (DJ.symm hs) ih

theorem subst {Γ A B Δ σ} (h : TyConv Γ A B) (hS : SubOK Δ Γ σ) :
    TyConv Δ (A.subst σ) (B.subst σ) := by
  induction h with
  | refl => exact .refl
  | step _ hs ih => exact .step ih (TmEq.subst hs hS)

/-- Typing transports along a chain. -/
theorem typed {Γ a A B} (h : TyConv Γ A B) (ha : Typed Γ a A) : Typed Γ a B := by
  induction h with
  | refl => exact ha
  | step _ hs ih => exact .conv ih hs

/-- Equality transports along a chain. -/
theorem tmEq {Γ a b A B} (h : TyConv Γ A B) (ha : TmEq Γ a b A) : TmEq Γ a b B := by
  induction h with
  | refl => exact ha
  | step _ hs ih => exact .eqConv ih hs

end TyConv

/-- What a typing derivation reveals about its expression. -/
def DForm.InvMotive : DForm → Prop
  | .typed Γ (.var i) T => ∃ A, Γ.lookup i = some A ∧ TyConv Γ A T
  | .typed Γ (.sort u) T => TyConv Γ (.sort u.succ) T
  | .typed Γ (.app F A) T => ∃ Ad B u v, Formed Γ Ad u ∧ Formed (Ad :: Γ) B v ∧
      Typed Γ F (.pi Ad B) ∧ Typed Γ A Ad ∧ TyConv Γ (B.inst1 A) T
  | .typed Γ (.lam D b) T => ∃ C u v, Formed Γ D u ∧ Formed (D :: Γ) C v ∧
      Typed (D :: Γ) b C ∧ TyConv Γ (.pi D C) T
  | .typed Γ (.pi D C) T => ∃ u v, Formed Γ D u ∧ Formed (D :: Γ) C v ∧
      TyConv Γ (.sort (u.imax v)) T
  | _ => True

theorem DJ.invMotive {f} (h : DJ f) : f.InvMotive := by
  induction h with
  | var _ hl => exact ⟨_, hl, .refl⟩
  | sort => exact .refl
  | pi hA hB => exact ⟨_, _, hA, hB, .refl⟩
  | lam hA hB hb => exact ⟨_, _, _, hA, hB, hb, .refl⟩
  | app hA hB hf ha => exact ⟨_, _, _, _, hA, hB, hf, ha, .refl⟩
  | @conv Γ a A B u _ hAB ih =>
    cases a with
    | var => obtain ⟨A', h1, h2⟩ := ih; exact ⟨A', h1, .step h2 hAB⟩
    | sort => exact .step ih hAB
    | app => obtain ⟨Ad, B', u', v', h1, h2, h3, h4, h5⟩ := ih
             exact ⟨Ad, B', u', v', h1, h2, h3, h4, .step h5 hAB⟩
    | lam => obtain ⟨C, u', v', h1, h2, h3, h4⟩ := ih; exact ⟨C, u', v', h1, h2, h3, .step h4 hAB⟩
    | pi => obtain ⟨u', v', h1, h2, h3⟩ := ih; exact ⟨u', v', h1, h2, .step h3 hAB⟩
  | _ => trivial

theorem Typed.var_inv {Γ i T} (h : Typed Γ (.var i) T) :
    ∃ A, Γ.lookup i = some A ∧ TyConv Γ A T := h.invMotive

theorem Typed.sort_inv {Γ u T} (h : Typed Γ (.sort u) T) : TyConv Γ (.sort u.succ) T :=
  h.invMotive

theorem Typed.app_inv {Γ F A T} (h : Typed Γ (.app F A) T) :
    ∃ Ad B u v, Formed Γ Ad u ∧ Formed (Ad :: Γ) B v ∧ Typed Γ F (.pi Ad B) ∧ Typed Γ A Ad ∧
      TyConv Γ (B.inst1 A) T := h.invMotive

theorem Typed.lam_inv {Γ D b T} (h : Typed Γ (.lam D b) T) :
    ∃ C u v, Formed Γ D u ∧ Formed (D :: Γ) C v ∧ Typed (D :: Γ) b C ∧ TyConv Γ (.pi D C) T :=
  h.invMotive

theorem Typed.pi_inv {Γ D C T} (h : Typed Γ (.pi D C) T) :
    ∃ u v, Formed Γ D u ∧ Formed (D :: Γ) C v ∧ TyConv Γ (.sort (u.imax v)) T :=
  h.invMotive

/-- Instantiating a lifted substitution is extending it. -/
theorem SExpr.inst1_upSub (C a : SExpr) (s : Nat → SExpr) :
    (C.subst (upSub s)).inst1 a = C.subst (scons a s) := by
  simp only [inst1, subst_subst]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => simp only [upSub, subst_rename]; exact subst_var _

/-- Extending a substitution by a term of the next binder's type. -/
theorem SubOK.cons {Δ Γ s D a} (hS : SubOK Δ Γ s) (ha : Typed Δ a (D.subst s)) :
    SubOK Δ (D :: Γ) (SExpr.scons a s) := by
  refine ⟨hS.1, fun i B hB => ?_⟩
  cases i with
  | zero =>
    simp only [Tele.lookup, Option.some.injEq] at hB
    subst hB
    rw [subst_rename]; exact ha
  | succ i =>
    simp only [Tele.lookup, Option.map_eq_some_iff] at hB
    obtain ⟨B', hB', rfl⟩ := hB
    rw [subst_rename]; exact hS.2 i B' hB'

/-- Equal instances of a family at equal arguments. -/
theorem Formed.inst1_eq {Δ X Y v a a'} (hY : Formed (X :: Δ) Y v) (ha : Typed Δ a X)
    (haa : TmEq Δ a a' X) : TyEq Δ (Y.inst1 a) (Y.inst1 a') v := by
  have hc : DJ (.ctx Δ) := ha.valid
  have hS : SubEq Δ (X :: Δ) (scons a var) (scons a' var) := by
    refine ⟨SubOK.scons hc ha, fun i B hB => ?_⟩
    cases i with
    | zero =>
      simp only [Tele.lookup, Option.some.injEq] at hB
      subst hB
      rw [← SExpr.inst1, inst1_rename_succ]; exact haa
    | succ i =>
      simp only [Tele.lookup, Option.map_eq_some_iff] at hB
      obtain ⟨B', hB', rfl⟩ := hB
      rw [← SExpr.inst1, inst1_rename_succ]; exact .refl (.var hc hB')
  exact Typed.subst_eq hY hS

end Kernel.Proof.Nbe
