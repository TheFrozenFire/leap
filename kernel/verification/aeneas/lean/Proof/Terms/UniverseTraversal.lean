import Proof.Terms.UniverseMemo

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint
open Kernel.Proof.Levels (NamesInjective ParamsRead)

namespace Kernel.Proof.Terms

/-- The generated whole-term universe traversal preserves the store and memo invariant and implements substitution up to universe values. Reachable free locals are excluded by the caller. -/
theorem instantiate_levels_go_spec (env : env.Environment) (locals : U32 → Option ConLeche.Expr)
    (ps us : Slice U32) (ks : List ConLeche.Name) (vs : List ConLeche.Level)
    (hi : NamesInjective env.name_keys) (hp : ParamsRead env.name_keys ps.val ks) :
    ∀ t e cache result t' cache' x,
      TermsWF t env locals →
      List.Forall₂ (LevelReads env.name_keys t.u.levels) us.val vs →
      UniverseMemoWF t env locals ks vs cache → ExprReads t env locals e x → x.hasFvar = false →
      term.Terms.instantiate_levels.go t e ps us cache = ok (result, t', cache') →
      TermsWF t' env locals ∧ ReadingExtends t t' env env ∧
        UniverseMemoWF t' env locals ks vs cache' ∧
        EvalExprReads t' env locals result (x.instantiateLevelParams ks vs) := by
  partial_induct term.Terms.instantiate_levels.go
  intro rec ih t e cache result t' cache' x hw ha hm hr hf h
  dsimp only at h
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
  obtain ⟨metadata, hmeta, h⟩ := bind_eq_ok h
  have hmetadata := hw.metadata.index hw.metas hr hmeta
  cases hpoly : metadata.polymorphic with
  | false =>
    simp only [hpoly, Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
    rw [instantiateLevelParams_nonpolymorphic hf (hmetadata.polymorphic.symm.trans hpoly)]
    exact ⟨hw, readingExtends_refl _ _, hm, .of_reads hr⟩
  | true =>
    simp only [hpoly, ↓reduceIte] at h
    obtain ⟨cached, hcached, h⟩ := bind_eq_ok h
    cases cached with
    | some found =>
      cases Result.ok_injective h
      exact ⟨hw, readingExtends_refl _ _, hm, hm.sound hr hcached⟩
    | none =>
      obtain ⟨node, hnode, h⟩ := bind_eq_ok h
      rw [clone_node node] at h
      simp only [bind_ok] at h
      obtain ⟨⟨next, memo, rebuilt⟩, hrebuilt, h⟩ := bind_eq_ok h
      have hnode' : (arenaData t.scope.nodes)[e.val]? = some node := by simpa using node_index hnode hw.nodes
      have hn : NodeReads t env locals node x := by
        obtain ⟨old, hold, hread⟩ := exprReads_node hr
        rw [hold] at hnode'
        cases Option.some.inj hnode'
        exact hread
      have hb : TermsWF next env locals ∧ ReadingExtends t next env env ∧
          UniverseMemoWF next env locals ks vs memo ∧
          EvalNodeReads next env locals rebuilt (x.instantiateLevelParams ks vs) := by
        cases hn with
        | bound =>
          cases Result.ok_injective hrebuilt
          exact ⟨hw, readingExtends_refl _ _, hm, .of_reads .bound⟩
        | free hl => simp [ConLeche.Expr.hasFvar] at hf
        | sort hu =>
          obtain ⟨⟨index, univs⟩, hu', hrebuilt⟩ := bind_eq_ok hrebuilt
          cases Result.ok_injective hrebuilt
          obtain ⟨hw', hg, hr'⟩ := terms_subst_level_wf hi hw hu hp ha hu'
          exact ⟨hw', hg, hm.mono hg, .sort hr'⟩
        | const hn hu =>
          obtain ⟨slice, hslice, hrebuilt⟩ := bind_eq_ok hrebuilt
          obtain ⟨⟨args, univs⟩, hu', hrebuilt⟩ := bind_eq_ok hrebuilt
          cases Result.ok_injective hrebuilt
          have hargs := universe_args_slice hslice
          obtain ⟨hw', hg, hr'⟩ := subst_levels_spec hi hw hp ha
            (by simpa only [hargs] using hu) hu'
          exact ⟨hw', hg, hm.mono hg, .const hn hr'⟩
        | @app a b A B hA hB =>
          obtain ⟨⟨ia, ta, ma⟩, hca, hrebuilt⟩ := bind_eq_ok hrebuilt
          have hf' : A.hasFvar = false ∧ B.hasFvar = false := by
            simpa only [ConLeche.Expr.hasFvar, Bool.or_eq_false_iff] using hf
          obtain ⟨hwa, hga, hma, hra⟩ := ih t a cache ia ta ma A hw ha hm hA hf'.1 hca
          obtain ⟨⟨ib, tb, mb⟩, hcb, hrebuilt⟩ := bind_eq_ok hrebuilt
          obtain ⟨hwb, hgb, hmb, hrb⟩ := ih ta b ma ib tb mb B hwa
            (ha.imp fun _ _ h => h.mono (.refl _) hga.levels) hma (hB.mono hga) hf'.2 hcb
          cases Result.ok_injective hrebuilt
          exact ⟨hwb, readingExtends_trans hga hgb, hmb, .app (hra.mono hgb) hrb⟩
        | @lam a b A B hA hB =>
          obtain ⟨⟨ia, ta, ma⟩, hca, hrebuilt⟩ := bind_eq_ok hrebuilt
          have hf' : A.hasFvar = false ∧ B.hasFvar = false := by
            simpa only [ConLeche.Expr.hasFvar, Bool.or_eq_false_iff] using hf
          obtain ⟨hwa, hga, hma, hra⟩ := ih t a cache ia ta ma A hw ha hm hA hf'.1 hca
          obtain ⟨⟨ib, tb, mb⟩, hcb, hrebuilt⟩ := bind_eq_ok hrebuilt
          obtain ⟨hwb, hgb, hmb, hrb⟩ := ih ta b ma ib tb mb B hwa
            (ha.imp fun _ _ h => h.mono (.refl _) hga.levels) hma (hB.mono hga) hf'.2 hcb
          cases Result.ok_injective hrebuilt
          exact ⟨hwb, readingExtends_trans hga hgb, hmb, .lam (hra.mono hgb) hrb⟩
        | @pi a b A B hA hB =>
          obtain ⟨⟨ia, ta, ma⟩, hca, hrebuilt⟩ := bind_eq_ok hrebuilt
          have hf' : A.hasFvar = false ∧ B.hasFvar = false := by
            simpa only [ConLeche.Expr.hasFvar, Bool.or_eq_false_iff] using hf
          obtain ⟨hwa, hga, hma, hra⟩ := ih t a cache ia ta ma A hw ha hm hA hf'.1 hca
          obtain ⟨⟨ib, tb, mb⟩, hcb, hrebuilt⟩ := bind_eq_ok hrebuilt
          obtain ⟨hwb, hgb, hmb, hrb⟩ := ih ta b ma ib tb mb B hwa
            (ha.imp fun _ _ h => h.mono (.refl _) hga.levels) hma (hB.mono hga) hf'.2 hcb
          cases Result.ok_injective hrebuilt
          exact ⟨hwb, readingExtends_trans hga hgb, hmb, .pi (hra.mono hgb) hrb⟩
        | @letE a v b A V B hA hV hB =>
          obtain ⟨⟨ia, ta, ma⟩, hca, hrebuilt⟩ := bind_eq_ok hrebuilt
          have hf' : A.hasFvar = false ∧ V.hasFvar = false ∧ B.hasFvar = false := by
            simpa only [ConLeche.Expr.hasFvar, Bool.or_eq_false_iff, and_assoc] using hf
          obtain ⟨hwa, hga, hma, hra⟩ := ih t a cache ia ta ma A hw ha hm hA hf'.1 hca
          obtain ⟨⟨iv, tv, mv⟩, hcv, hrebuilt⟩ := bind_eq_ok hrebuilt
          obtain ⟨hwv, hgv, hmv, hrv⟩ := ih ta v ma iv tv mv V hwa
            (ha.imp fun _ _ h => h.mono (.refl _) hga.levels) hma (hV.mono hga) hf'.2.1 hcv
          obtain ⟨⟨ib, tb, mb⟩, hcb, hrebuilt⟩ := bind_eq_ok hrebuilt
          have hga' := readingExtends_trans hga hgv
          obtain ⟨hwb, hgb, hmb, hrb⟩ := ih tv b mv ib tb mb B hwv
            (ha.imp fun _ _ h => h.mono (.refl _) hga'.levels) hmv (hB.mono hga') hf'.2.2 hcb
          cases Result.ok_injective hrebuilt
          exact ⟨hwb, readingExtends_trans hga' hgb, hmb,
            .letE (hra.mono (readingExtends_trans hgv hgb)) (hrv.mono hgb) hrb⟩
        | @proj n index a nm A hn hA =>
          obtain ⟨⟨ia, ta, ma⟩, hca, hrebuilt⟩ := bind_eq_ok hrebuilt
          obtain ⟨hwa, hga, hma, hra⟩ := ih t a cache ia ta ma A hw ha hm hA hf hca
          cases Result.ok_injective hrebuilt
          exact ⟨hwa, hga, hma, .proj hn hra⟩
        | nat hn =>
          cases Result.ok_injective hrebuilt
          exact ⟨hw, readingExtends_refl _ _, hm, .of_reads (.nat hn)⟩
        | str =>
          cases Result.ok_injective hrebuilt
          exact ⟨hw, readingExtends_refl _ _, hm, .of_reads .str⟩
      obtain ⟨hw', hg, hm', hread⟩ := hb
      obtain ⟨old, hold, h⟩ := bind_eq_ok h
      obtain ⟨same, hsame, h⟩ := bind_eq_ok h
      cases same with
      | true =>
        obtain ⟨⟨discarded, final⟩, hsave, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have hout : EvalExprReads t' env locals e (x.instantiateLevelParams ks vs) := by
          obtain ⟨y, hy, he⟩ := hread
          exact ⟨y, (same_node_reads_left hy hsame).at (by simpa using node_index hold hw'.nodes), he⟩
        exact ⟨hw', hg, hm'.insert (hr.mono hg) hf hout hsave, hout⟩
      | false =>
        obtain ⟨⟨index, finalTerms⟩, hconstruct, h⟩ := bind_eq_ok h
        obtain ⟨hw'', hg', hout⟩ := eval_node_spec hi hw' hread hconstruct
        obtain ⟨⟨discarded, final⟩, hsave, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have hg'' := readingExtends_trans hg hg'
        exact ⟨hw'', hg'', (hm'.mono hg').insert (hr.mono hg'') hf hout hsave, hout⟩

end Kernel.Proof.Terms
