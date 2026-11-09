import Proof.Nbe.IotaChoiceFootprint
import Proof.Nbe.ReductionIotaRule
import Proof.Nbe.ConstantFootprintBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Rule replay uses an independent cached body; a miss evaluates local-free installed syntax. -/
theorem iotaRuleChoice_footprint {W names fs} (ih : CoreSpec W names fs)
    (root : NeedsBR.SubstRootSpec W names) (hsyntax : NeedsBR.RuleSyntaxSpec W names)
    {self n levels rule choice} (call : iotaRuleChoice fs self n levels rule = ok choice)
    {G Δ us d np ni nm nmin rules k induct} (inv : Inv W G Δ names self)
    (read : (Rd.ofEngine names self).LvlsReads levels us) (decl : W.decl n = some d)
    (kind : d.kind = .Recursor np ni nm nmin rules k induct) (member : rule ∈ rules.val)
    (arity : d.params.length = us.length) (bound : Nat)
    (prefixes : StorePrefixInv W (Rd.ofEngine names self)) :
    IotaChoiceFootprint W names bound self choice := by
  unfold iotaRuleChoice at call
  rw [Terms.map_get_lookup rule_key_eq_spec] at call
  simp only [bind_ok] at call
  cases found : self.s.rules.contents.lookup (n, rule.rhs, levels) with
  | some value =>
    simp only [found] at call
    cases Result.ok_injective call
    obtain ⟨d0, np0, ni0, nm0, nmin0, rs0, k0, ind0, us0, a, hd0, hk0, hr0, hus0, hl0, ha, hb0, independent, hev0⟩ :=
      inv.cache.rules n rule.rhs levels value found
    exact ⟨.refl _ _, prefixes, fun v hv => by
      cases hv
      exact ⟨a, ha, ha.independentPrefix inv.handles independent bound⟩⟩
  | none =>
    simp only [found] at call
    obtain ⟨⟨r, en⟩, rooted, call⟩ := bind_eq_ok call
    obtain ⟨G1, Δ1, _, _, inv1, growth1, result1⟩ := root self n levels _ rooted G Δ us d inv read decl arity
    have same := subst_root_prefix_state rooted
    have prefixes1 := prefixes.transfer growth1.toStoreExtends same.2.1 same.2.2
    have foot1 : LocalFootprint bound self en := .of_eq (congrArg (·.contents) same.1)
    cases r with
    | Err err =>
      dsimp! at call
      cases Result.ok_injective call
      exact ⟨foot1, prefixes1, fun _ hv => by cases hv⟩
    | Ok env =>
      obtain ⟨henv, independent⟩ := result1 env rfl
      have free := hsyntax self G Δ n d np ni nm nmin rules k induct rule inv decl kind member
      dsimp! at call
      obtain ⟨⟨r2, en2⟩, evaluated, call⟩ := bind_eq_ok call
      obtain ⟨foot2, prefixes2, bounded⟩ := ih.eval_footprint en env rule.rhs _ evaluated G1 Δ1
        (CEnv.root d.params us) inv1 henv trivial
        (by change (G1.handles.env env).Allows Δ1; rw [independent]; trivial)
        (.of_no_free free) bound prefixes1 (.of_no_free free) trivial
      cases r2 with
      | Err err =>
        dsimp! at call
        cases Result.ok_injective call
        exact ⟨foot1.trans foot2, prefixes2, fun _ hv => by cases hv⟩
      | Ok value =>
        dsimp! at call
        obtain ⟨⟨_, memo⟩, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        have write := StoreExtends.setRules (Rd.ofEngine names en2) memo
        exact ⟨(foot1.trans foot2).trans (.of_eq rfl), prefixes2.transfer write rfl rfl,
          fun v hv => by cases hv; exact (bounded _ rfl).mono write⟩

end Kernel.Proof.Nbe
