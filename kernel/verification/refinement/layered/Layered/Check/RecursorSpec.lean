import Layered.Nbe.Sound.MetaleanHelpers

/-!
# The Public Recursor Head Is Well Typed

`recrHeadSpecWithPerm` presents a block's recursor with each minor premise's fields in the source order
`IndBlockDecor.ctorPerm` gives, and its inductive hypotheses in `publicIhOrder`. Its telescope is well formed
and its body has its return type whenever the source field telescopes are well formed and match the canonical
field telescopes along the permutations: the canonical recursor (`recrHeadSpec_wf`) substitutes into the public
telescope, each canonical minor premise becoming the adaptor that reorders the public minor's arguments.
-/

set_option autoImplicit false

open Metalean Metalean.Checker.Value
open Leap.EndStatement (IndBlockDecor publicCaseTele publicCaseType publicPrimaryCaseBinders
  publicAuxCaseBinders publicRecrTele recrHeadSpecWithPerm allIhType publicIhCoreIdx publicIhOrder)

namespace Layered.Check

variable {ζ : Sigs} {ℓ : Nat}

/-! ### Substitutions under binders -/

theorem subst_liftN_apply_lt {a n k : Nat} (σ : Subst ζ ℓ a n) (v : Fin (a + k)) (h : v.val < a) :
    σ.liftN k v = (σ ⟨v.val, h⟩).wkN k := by
  exact Subst.liftN_castAdd σ ⟨v.val, h⟩ k

theorem subst_liftN_apply_ge {a n k : Nat} (σ : Subst ζ ℓ a n) (v : Fin (a + k)) (h : a ≤ v.val) :
    σ.liftN k v = .var ⟨n + (v.val - a), by omega⟩ := by
  obtain ⟨v, hv⟩ := v
  simp only at h
  obtain ⟨i, rfl⟩ : ∃ i, v = a + i := ⟨v - a, by omega⟩
  have := Subst.liftN_var σ (⟨i, by omega⟩ : Fin k)
  simpa [Fin.natAdd] using this

/-! ### Context lookups outside a replaced segment -/

theorem ctx_get_append_left_irrel {a b : Nat} (Γ : Ctx ζ ℓ 0 a) (Δ Δ' : Ctx ζ ℓ a b) (v : Var b)
    (hv : v.val < a) : Ctx.get v (Γ ++ Δ) = Ctx.get v (Γ ++ Δ') := by
  rw [Ctx.get_eq_entry_rename (Γ ++ Δ) v v.val v.isLt rfl,
    Ctx.get_eq_entry_rename (Γ ++ Δ') v v.val v.isLt rfl,
    Ctx.entry_append_left Γ Δ (Nat.zero_le _) hv v.isLt,
    Ctx.entry_append_left Γ Δ' (Nat.zero_le _) hv v.isLt]

theorem ctx_get_append_right_irrel {a b : Nat} (Γ Γ' : Ctx ζ ℓ 0 a) (Δ : Ctx ζ ℓ a b) (v : Var b)
    (hv : a ≤ v.val) : Ctx.get v (Γ ++ Δ) = Ctx.get v (Γ' ++ Δ) := by
  rw [Ctx.get_eq_entry_rename (Γ ++ Δ) v v.val v.isLt rfl,
    Ctx.get_eq_entry_rename (Γ' ++ Δ) v v.val v.isLt rfl,
    Ctx.entry_append_right Γ Δ (Nat.zero_le _) hv v.isLt,
    Ctx.entry_append_right Γ' Δ (Nat.zero_le _) hv v.isLt]

/-! ### Permutation matches under substitution -/

theorem perm_toRen_lt {a k : Nat} (p : Perm k) (v : Fin (a + k)) (h : v.val < a) : p.toRen v = v := by
  unfold Perm.toRen
  exact dite_eq_left_of_eq_true (eq_true h)

/-- A permutation match of two telescopes survives substituting the same terms for their base. -/
theorem teleMatch_substN {a n k : Nat} (p : Perm k) {Δ Δ' : Ctx ζ ℓ a (a + k)} (σ : Subst ζ ℓ a n)
    (h : p.TeleMatch Δ Δ') : p.TeleMatch (Ctx.substN σ k Δ) (Ctx.substN σ k Δ') := by
  intro j
  have hj := congrArg (fun e => e.subst (σ.liftN k)) (h j)
  simp only [Expr.rename_subst] at hj
  rw [Ctx.entry_substN (j := j.val) (hb' := by omega) (hp' := by omega),
    Ctx.entry_substN (j := (p.toMeta j).val) (hb' := by omega) (hp' := by omega)]
  simp only [Expr.subst_rename]
  have hL : (σ.liftN k).precomp (fun v : Fin (a + j.val) => (⟨v.val, by omega⟩ : Fin (a + k))) =
      Subst.rename (fun v : Fin (n + j.val) => (⟨v.val, by omega⟩ : Fin (n + k))) (σ.liftN j.val) := by
    funext v
    simp only [Subst.precomp, Subst.rename]
    by_cases hv : v.val < a
    · rw [subst_liftN_apply_lt (k := k) σ _ hv, subst_liftN_apply_lt (k := j.val) σ _ hv,
        Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename]
      rfl
    · rw [subst_liftN_apply_ge (k := k) σ _ (by simp; omega), subst_liftN_apply_ge (k := j.val) σ _ (by omega)]
      simp only [Expr.rename]
  have hR : ((σ.liftN k).precomp p.toRen).precomp
        (fun v : Fin (a + (p.toMeta j).val) => (⟨v.val, by omega⟩ : Fin (a + k))) =
      Subst.rename p.toRen (Subst.rename
        (fun v : Fin (n + (p.toMeta j).val) => (⟨v.val, by omega⟩ : Fin (n + k)))
        (σ.liftN (p.toMeta j).val)) := by
    funext v
    simp only [Subst.precomp, Subst.rename]
    by_cases hv : v.val < a
    · have hr : (p.toRen (a := a) ⟨v.val, by omega⟩ : Fin (a + k)) = ⟨v.val, by omega⟩ := by
        simp [Perm.toRen, hv]
      rw [hr, subst_liftN_apply_lt (k := k) σ _ hv, subst_liftN_apply_lt (k := (p.toMeta j).val) σ _ hv,
        Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename, Expr.rename_rename]
      congr 1
      funext w
      apply Fin.ext
      simp only [Ren.comp]
      rw [perm_toRen_lt p _ (by simp [Ren.wkN])]
      simp [Ren.wkN]
    · have hr : (p.toRen (a := a) ⟨v.val, by omega⟩ : Fin (a + k)) =
          ⟨a + (p.toLean ⟨v.val - a, by omega⟩).val, by omega⟩ := by
        simp [Perm.toRen, hv]
      rw [hr, subst_liftN_apply_ge (k := k) σ _ (by simp),
        subst_liftN_apply_ge (k := (p.toMeta j).val) σ _ (by omega)]
      simp only [Expr.rename]
      congr 1
      apply Fin.ext
      simp [Perm.toRen]
  rw [hL, hR] at hj
  exact hj

end Layered.Check
