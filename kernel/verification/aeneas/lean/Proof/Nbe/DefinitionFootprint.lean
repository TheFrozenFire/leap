import Proof.Nbe.ConstantFootprintBT
import Proof.Nbe.LocalStepFootprint
import Proof.Nbe.ReductionDefinition

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A definition's optional value lies in every prefix and its evaluation creates no term local. -/
def DefinitionFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → U32 → nbe.List →
      Result (core.result.Result (Option nbe.V) nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self constant levels out, f self constant levels = ok out → ∀ G Δ us,
    Inv W G Δ names self → (Rd.ofEngine names self).LvlsReads levels us →
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → StepFootprintPost W names n self out

/-- Definition evaluation bounds fresh results by source syntax and memo hits by independent origin. -/
theorem definition_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (root : NeedsBR.SubstRootSpec W names) (hsyntax : NeedsBR.DefinitionSyntaxSpec W names) :
    DefinitionFootprintContract W names (Proof.Core.definition (Proof.Core.body fs)) := by
  intro self constant levels out call G Δ us inv read n prefixes
  dsimp only [Proof.Core.definition, Proof.Core.body] at call
  rw [Terms.map_get_lookup name_list_eq_spec] at call
  simp only [bind_ok] at call
  cases found : self.s.unfolded.contents.lookup (constant, levels) with
  | some v =>
    simp only [found] at call
    cases Result.ok_injective call
    obtain ⟨_, _, _, _, a, _, ha, _, _, _, _, _, independent, _⟩ :=
      inv.cache.unfolded constant levels v found
    exact ⟨.refl _ _, prefixes, fun v hv => by
      cases hv
      exact ⟨a, ha, ha.independentPrefix inv.handles independent n⟩⟩
  | none =>
    simp only [found] at call
    obtain ⟨view, viewed, call⟩ := bind_eq_ok call
    cases Result.ok_injective viewed
    obtain ⟨decl, declared, call⟩ := bind_eq_ok call
    cases decl with
    | Err err =>
      dsimp! at call
      cases Result.ok_injective call
      exact ⟨.refl _ _, prefixes, fun _ hv => by cases hv⟩
    | Ok decl =>
      obtain ⟨di, hdi, reading⟩ := inv.world.declRead declared
      cases kind : decl.kind <;> simp only [kind] at call
      all_goals try
        cases Result.ok_injective call
        exact ⟨.refl _ _, prefixes, fun _ hv => by cases hv⟩
      rename_i value hints
      split at call
      · cases Result.ok_injective call
        exact ⟨.refl _ _, prefixes, fun _ hv => by cases hv⟩
      · split at call
        · cases Result.ok_injective call
          exact ⟨.refl _ _, prefixes, fun _ hv => by cases hv⟩
        · obtain ⟨ls, listed, call⟩ := bind_eq_ok call
          split at call
          · cases Result.ok_injective call
            exact ⟨.refl _ _, prefixes, fun _ hv => by cases hv⟩
          · rename_i hlen
            have harity : di.params.length = us.length := by
              have hh : decl.params.val.length = ls.val.length := by simpa using hlen
              exact reading.params.length_eq.symm.trans (hh.trans (view_levels_spec read listed).length_eq)
            have free := hsyntax self G Δ constant di value hints inv hdi (reading.kind.trans kind)
            obtain ⟨⟨r, en⟩, rooted, call⟩ := bind_eq_ok call
            obtain ⟨G1, Δ1, _, frame1, inv1, growth1, result1⟩ :=
              root self constant levels _ rooted G Δ us di inv read hdi harity
            have same := subst_root_prefix_state rooted
            have prefixes1 := prefixes.transfer growth1.toStoreExtends same.2.1 same.2.2
            have foot1 : LocalFootprint n self en := .of_eq (congrArg (·.contents) same.1)
            cases r with
            | Err err =>
              dsimp! at call
              cases Result.ok_injective call
              exact ⟨foot1, prefixes1, fun _ hv => by cases hv⟩
            | Ok env =>
              obtain ⟨henv, independent⟩ := result1 env rfl
              dsimp! at call
              obtain ⟨⟨r2, en2⟩, evaluated, call⟩ := bind_eq_ok call
              obtain ⟨foot2, prefixes2, bounded⟩ := ih.eval_footprint en env value _ evaluated
                G1 Δ1 (CEnv.root di.params us) inv1 henv trivial
                (by change (G1.handles.env env).Allows Δ1; rw [independent]; trivial)
                (.of_no_free free) n prefixes1 (.of_no_free free) trivial
              cases r2 with
              | Err err =>
                dsimp! at call
                cases Result.ok_injective call
                exact ⟨foot1.trans foot2, prefixes2, fun _ hv => by cases hv⟩
              | Ok v =>
                dsimp! at call
                obtain ⟨⟨_, memo⟩, _, call⟩ := bind_eq_ok call
                cases Result.ok_injective call
                have write := StoreExtends.setUnfolded (Rd.ofEngine names en2) memo
                exact ⟨(foot1.trans foot2).trans (.of_eq rfl), prefixes2.transfer write rfl rfl,
                  fun v hv => by cases hv; exact (bounded _ rfl).mono write⟩

end Kernel.Proof.Nbe
