import Proof.Nbe.ReductionIotaCheck

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Installed recursor rule bodies contain no free term-level locals. -/
def NeedsBR.RuleSyntaxSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self G Δ n d np ni nm nmin rules k induct rule,
    Inv W G Δ names self → W.decl n = some d →
    d.kind = .Recursor np ni nm nmin rules k induct → rule ∈ rules.val → ¬ HasFree W rule.rhs

/-- The rule cache is indexed by recursor owner, rule body and universe-list handle. -/
noncomputable def iotaRuleChoice (fs : Proof.Core.Functions) (self : nbe.Engine)
    (n : U32) (levels : nbe.List) (rule : env.Rule) :
    Result (Sum (nbe.Engine × nbe.V)
      (core.result.Result (Option nbe.V) nbe.Failure × nbe.Engine)) := do
  let cached ← std.collections.hash.map.HashMap.get
    (TupleVUT.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32 core.cmp.EqU32)
    (TupleTBC.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
    (core.borrow.Borrow.Blanket (U32 × U32 × U32))
    (TupleTBC.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
    (TupleVUT.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32 core.cmp.EqU32)
    self.s.rules (n, rule.rhs, levels)
  match cached with
  | none =>
    let (r1, en1) ← nbe.Engine.subst_root self n levels
    match r1 with
    | .Ok root =>
      let (r2, en2) ← Proof.Core.eval fs en1 root rule.rhs
      match r2 with
      | .Ok value =>
        let (_, memo) ← std.collections.hash.map.HashMap.insert
          (TupleVUT.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32 core.cmp.EqU32)
          (TupleTBC.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
          rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher en2.s.rules (n, rule.rhs, levels) value
        ok (.inl ({en2 with s := {en2.s with rules := memo}}, value))
      | .Err e => ok (.inr (.Err e, en2))
    | .Err e => ok (.inr (.Err e, en1))
  | some v => ok (.inl (self, v))

/-- Cache hits replay the owning recursor's evaluation; misses establish and record that evidence. -/
theorem iotaRuleChoice_spec {W names fs} (ih : CoreSpec W names fs)
    (hroot : NeedsBR.SubstRootSpec W names) (hsyntax : NeedsBR.RuleSyntaxSpec W names)
    {self n levels rule choice} (h : iotaRuleChoice fs self n levels rule = ok choice)
    {G Δ us d np ni nm nmin rules k induct} (hi : Inv W G Δ names self)
    (hls : (Rd.ofEngine names self).LvlsReads levels us) (hd : W.decl n = some d)
    (hk : d.kind = .Recursor np ni nm nmin rules k induct) (hr : rule ∈ rules.val)
    (harity : d.params.length = us.length) :
    IotaChoicePost W names G Δ self
      (fun d' g => ValOut (fun _ => True) .independent
        (fun d'' a => EvalD W d'' (CEnv.root d.params us) rule.rhs a) d' g) choice := by
  unfold iotaRuleChoice at h
  rw [Terms.map_get_lookup rule_key_eq_spec] at h
  simp only [bind_ok] at h
  cases hm : self.s.rules.contents.lookup (n, rule.rhs, levels) with
  | some value =>
    simp only [hm] at h
    cases Result.ok_injective h
    obtain ⟨d', np', ni', nm', nmin', rs', k', ind', us', a, hd', hk', hr', hus', hl, ha, hb, ho, hev⟩ :=
      hi.cache.rules n rule.rhs levels value hm
    rw [hd] at hd'; cases hd'
    have hus := Rd.LvlsReads.functional hls hus'
    subst us'
    exact ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun _ hv => by
      cases hv
      exact ⟨a, ha, fun j _ => hb j, by rw [ho]; exact .refl _, fun d hc ho _ _ => hev d hc ho⟩⟩
  | none =>
    simp only [hm] at h
    obtain ⟨⟨r1, en1⟩, hsub, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hx1, hq1⟩ := hroot self n levels _ hsub G Δ us d hi hls hd harity
    cases r1 with
    | Err err =>
      dsimp! at h
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hx1, fun _ hv => by cases hv⟩
    | Ok root =>
      obtain ⟨henv, hoenv⟩ := hq1 root rfl
      have hnofree := hsyntax self G Δ n d np ni nm nmin rules k induct rule hi hd hk hr
      have horigin : G1.termOrigin W Δ1 root rule.rhs = .independent := by
        unfold Ghost.termOrigin
        rw [hoenv, termOrigin_closed hnofree]
        rfl
      dsimp! at h
      obtain ⟨⟨r2, en2⟩, heval, h⟩ := bind_eq_ok h
      obtain ⟨G2, Δ2, hg2, hf2, hi2, hx2, hq2⟩ :=
        ih.eval en1 root rule.rhs _ heval G1 Δ1 (CEnv.root d.params us) hi1 henv trivial
          (by unfold Ghost.UsableEnv; rw [hoenv]; trivial) (TermScoped.of_no_free hnofree)
      cases r2 with
      | Err err =>
        dsimp! at h
        cases Result.ok_injective h
        exact ⟨G2, Δ2, hg1.trans hg2 hx1, hf1.trans hf2, hi2, hx1.trans hx2, fun _ hv => by cases hv⟩
      | Ok value =>
        dsimp! at h
        obtain ⟨⟨old, memo⟩, hput, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        obtain ⟨a, ha, hb, ho, hat⟩ := hq2 value rfl
        rw [horigin] at ho hat
        have hclosed : Closed a := fun j => hb j trivial
        have hmem := hi2.setRules hput
          ⟨d, np, ni, nm, nmin, rules, k, induct, us, a, hd, hk, ⟨rule, hr, rfl⟩,
            (hx1.trans hx2).lvls hls, harity, ha, hclosed, ho.eq_independent, hat.evidence trivial⟩
        have hxmem := StoreExtends.setRules (Rd.ofEngine names en2) memo
        exact ⟨G2, Δ2, hg1.trans hg2 hx1, hf1.trans hf2, hmem, (hx1.trans hx2).trans hxmem.issued,
          fun _ hv => by cases hv; exact ⟨a, ha.mono hxmem, hb, ho, hat⟩⟩

end Kernel.Proof.Nbe
