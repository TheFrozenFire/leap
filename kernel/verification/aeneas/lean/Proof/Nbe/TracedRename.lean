import Proof.Nbe.Traced
import Proof.Nbe.Rename

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # Renaming recorded derivations

A strictly monotone renaming of rigid levels maps a recorded derivation to a
recorded derivation of the renamed judgment at the same node: the trace
records nodes and dependencies, not judgments, so a renamed derivation has the
same support. -/

/-- **Recorded derivations are equivariant** under strictly monotone renamings,
node by node. -/
theorem DerivesT.rename {W tr Δ f n} (h : DerivesT W tr Δ f n) {ρ : Nat → Nat} (hρ : StrictMono ρ) :
    DerivesT W tr (Δ.rename ρ) (f.rename ρ) n := by
  induction h
  all_goals
    simp only [Form.rename, List.map_cons, List.map_nil, List.map_append, List.map_take,
      List.map_drop, CVal.rename_neutral, CVal.rename_lam,
      CVal.rename_pi, CVal.rename_lamType, CVal.rename_sort, CVal.rename_nat, CVal.rename_str,
      CVal.rename_unused, CHead.rename_rigid, CHead.rename_loc, CHead.rename_const,
      CVal.rename_rigidVar, CElim.renameAll_nil, CElim.renameAll_cons, CElim.renameAll_append,
      CElim.rename_app, CElim.rename_proj, CEnv.push_rename, CEnv.root_rename, CEnv.mk_nil_rename,
      LocalCode.code_rename, Ctx.rescope_rename, CVal.snoc_rename, renameAll_appElims] at *
    apply_case_rule DerivesT
  all_goals
    first
    | exact named_rename (ρ := ρ) ‹_›
    | exact natCtor_rename (ρ := ρ) ‹_›
    | assumption
    | exact CVal.Below.rename hρ ‹_›
    | exact CEnv.Below.rename hρ ‹_›
    | (have := CVal.Below.rename hρ ‹CVal.Below _ (CVal.neutral _ _)›; simpa using this)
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
    | (simp_all [CElim.renameAll_eq_map])
  all_goals assumption

end Kernel.Proof.Nbe
