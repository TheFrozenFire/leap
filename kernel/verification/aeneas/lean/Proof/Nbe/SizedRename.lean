import Proof.Nbe.Rename
import Proof.Nbe.Sized

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- Renaming preserves the exact cost of a judgment derivation. -/
theorem DerivesS.rename {W Δ f s} (h : DerivesS W Δ f s) {ρ : Nat → Nat} (hρ : Function.Injective ρ) :
    DerivesS W (Δ.rename ρ) (f.rename ρ) s := by
  induction h
  all_goals
    simp only [Form.rename, List.map_cons, List.map_nil, List.map_append, List.map_take,
      List.map_drop, CVal.rename_neutral, CVal.rename_lam,
      CVal.rename_pi, CVal.rename_lamType, CVal.rename_sort, CVal.rename_nat, CVal.rename_str,
      CVal.rename_unused, CHead.rename_rigid, CHead.rename_loc, CHead.rename_const,
      CVal.rename_rigidVar, CElim.renameAll_nil, CElim.renameAll_cons, CElim.renameAll_append,
      CElim.rename_app, CElim.rename_proj, CEnv.push_rename, CEnv.root_rename, CEnv.mk_nil_rename,
      LocalCode.code_rename, Ctx.rescope_rename, CVal.snoc_rename, renameAll_appElims] at *
    apply_case_rule DerivesS
  all_goals
    first
    | exact named_rename (ρ := ρ) ‹_›
    | exact natCtor_rename (ρ := ρ) ‹_›
    | assumption
    | exact CVal.Fresh.rename hρ ‹_›
    | exact CEnv.Fresh.rename hρ ‹_›
    | (have := CVal.Fresh.rename hρ ‹CVal.Fresh _ (CVal.neutral _ _)›; simpa using this)
    | exact NoProj.rename ‹_›
    | exact getElem_renameAll ‹_›
    | exact appArgs_rename ‹_›
    | exact notSuccLit_rename ‹_›
    | exact projStuck_rename ‹_›
    | exact isPi_rename ‹_›
    | exact not_isPi_rename ‹_›
    | exact isLam_rename ‹_›
    | exact not_isTypeV_rename ‹_›
    | exact not_isTypeOrLit_rename ‹_›
    | exact not_isCtorV_rename ‹_›
    | exact isNeutral_rename ‹_›
    | exact reducible_rename ‹_›
    | exact not_reducible_rename ‹_›
    | exact piUses_rename ‹_›
    | exact piAvoids_rename ‹_›
    | exact sameHead_rename ‹_›
    | exact agree_rename ‹_›
    | exact sameClosure_rename ‹_›
    | exact natPred_rename ‹_›
    | exact natZero_rename ‹_›
    | exact nativeResult_rename ‹_›
    | exact tagVariant_rename ‹_›
    | (simp only [Ctx.locals_rename]; rw [‹Ctx.locals _ _ = _›]; rfl)
    | (simp only [CEnv.cell_rename]; rw [‹CEnv.cell _ _ = _›]; rfl)
    | (simp only [leadingArgs_fst_renameAll, List.getElem?_map]; rw [‹(leadingArgs _).1[_]? = _›]; rfl)
    | (simp only [leadingArgs_fst_renameAll, leadingArgs_snd_renameAll, Lvl.under_rename,
        List.length_map]; assumption)
    | (simp_all [Lvl.under_rename])


/-- Binder renaming preserves the exact derivation size. -/
theorem DerivesS.alpha {W : World} {Δ : Ctx} {g : Grade} {σ : CEnv} {b : Std.U32} {d β : CVal}
    {k k' s : Nat} (h : DerivesS W Δ (.infer g (σ.push (.rigidVar k d)) b β) s)
    (hσ : σ.Fresh k ∧ σ.Fresh k') (hd : d.Fresh k ∧ d.Fresh k')
    (hl : ∀ i l, Δ.locals i = some l → l.ty.Fresh k ∧ l.ty.Fresh k') :
    DerivesS W Δ (.infer g (σ.push (.rigidVar k' d)) b (β.rename (Equiv.swap k k'))) s := by
  have hr := h.rename (Equiv.swap k k').injective
  have hσ' : σ.rename (Equiv.swap k k') = σ :=
    CEnv.rename_eq_self fun j hj => by rcases swap_moved hj with rfl | rfl <;> simp [hσ]
  have hd' : d.rename (Equiv.swap k k') = d :=
    CVal.rename_eq_self fun j hj => by rcases swap_moved hj with rfl | rfl <;> simp [hd]
  have hΔ : Δ.rename (Equiv.swap k k') = Δ :=
    Ctx.rename_eq_self fun j hj i l hil => by
      rcases swap_moved hj with rfl | rfl <;> simp [hl i l hil]
  simpa only [Form.rename, CEnv.push_rename, CVal.rename_rigidVar, hσ', hd', hΔ,
    Equiv.swap_apply_left] using hr


end Kernel.Proof.Nbe
