import Proof.Terms.RangeMemo

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint
open Kernel.Proof.Levels (NamesInjective)

namespace Kernel.Proof.Terms

private theorem range_construct {start current env locals lo hi depth e x node memo result t' memo'}
    (hiNames : NamesInjective env.name_keys) (hw : TermsWF current env locals)
    (hg : ReadingExtends start current env env) (hm : RangeMemoWF current env locals lo hi memo)
    (hr : ExprReads start env locals e x)
    (hn : NodeReads current env locals node (abstractRange lo hi depth x))
    (h : (do
      let (r, next) ← term.Terms.node current node
      let (_, cache) ← std.collections.hash.map.HashMap.insert
        (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
        (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher memo (e, depth) r
      ok (r, next, cache)) = ok (result, t', memo')) :
    TermsWF t' env locals ∧ ReadingExtends start t' env env ∧
      RangeMemoWF t' env locals lo hi memo' ∧ ExprReads t' env locals result (abstractRange lo hi depth x) := by
  obtain ⟨⟨index, next⟩, hc, h⟩ := bind_eq_ok h
  obtain ⟨hg', hout⟩ := node_spec hw.nodes hn hc
  have hw' := node_wf hiNames hw hn hc
  obtain ⟨⟨old, final⟩, hs, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have he := readingExtends_trans hg hg'
  exact ⟨hw', he, (hm.mono hg').insert (hr.mono he) hout hs, hout⟩

/-- The generated memoized local-range abstraction refines con-leche abstraction and preserves the store and depth-indexed memo. -/
theorem abstract_range_go_spec (env : env.Environment) (locals : U32 → Option ConLeche.Expr)
    (range : U32 × U32) (hiNames : NamesInjective env.name_keys) :
    ∀ t e depth cache result t' cache' x,
      TermsWF t env locals → RangeMemoWF t env locals range.1 range.2 cache →
      ExprReads t env locals e x →
      term.Terms.abstract_range.go t e range depth cache = ok (result, t', cache') →
      TermsWF t' env locals ∧ ReadingExtends t t' env env ∧
        RangeMemoWF t' env locals range.1 range.2 cache' ∧
        ExprReads t' env locals result (abstractRange range.1 range.2 depth x) := by
  partial_induct term.Terms.abstract_range.go
  intro rec ih t e depth cache result t' cache' x hw hm hr h
  dsimp only at h
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
  obtain ⟨metadata, hmeta, h⟩ := bind_eq_ok h
  have hmetadata := hw.metadata.index hw.metas hr hmeta
  have hfree := hmetadata.free
  split at h
  · next hclosed =>
    cases Result.ok_injective h
    rw [abstractRange_closed (by scalar_tac : x.fvarRange ≤ range.1.val)]
    exact ⟨hw, readingExtends_refl _ _, hm, hr⟩
  · next hnotclosed =>
    obtain ⟨cached, hcached, h⟩ := bind_eq_ok h
    cases cached with
    | some found =>
      cases Result.ok_injective h
      exact ⟨hw, readingExtends_refl _ _, hm, hm.sound hr hcached⟩
    | none =>
      obtain ⟨node, hnode, h⟩ := bind_eq_ok h
      rw [clone_node node] at h
      simp only [bind_ok] at h
      have hnode' : (arenaData t.scope.nodes)[e.val]? = some node := by simpa using node_index hnode hw.nodes
      have hn : NodeReads t env locals node x := by
        obtain ⟨old, hold, hread⟩ := exprReads_node hr
        rw [hold] at hnode'
        cases Option.some.inj hnode'
        exact hread
      cases hn with
      | @free var ty hl =>
        simp only at h
        simp only [ConLeche.Expr.fvarRange] at hfree
        have hlo : range.1.val ≤ var.val := by scalar_tac
        split at h
        · next hhi =>
          obtain ⟨distance, hdistance, h⟩ := bind_eq_ok h
          obtain ⟨index, hindex, h⟩ := bind_eq_ok h
          have hs := UScalar.sub_equiv range.2 var
          rw [hdistance] at hs
          simp only [Result.match.ok] at hs
          have hs' := UScalar.add_equiv depth distance
          rw [hindex] at hs'
          simp only [Result.match.ok] at hs'
          have hx : abstractRange range.1 range.2 depth (.fvar var.val ty) = .bvar index.val := by
            unfold abstractRange ConLeche.Expr.abstractRange
            rw [ite_eq_left (by constructor <;> scalar_tac)]
            congr 1
            scalar_tac
          exact range_construct hiNames hw (readingExtends_refl _ _) hm hr
            (by rw [hx]; exact .bound) h
        · next hhi =>
          cases Result.ok_injective h
          have hx : abstractRange range.1 range.2 depth (.fvar var.val ty) = .fvar var.val ty := by
            unfold abstractRange ConLeche.Expr.abstractRange
            apply ite_eq_right
            scalar_tac
          exact ⟨hw, readingExtends_refl _ _, hm, by rw [hx]; exact hr⟩
      | @app a b A B hA hB =>
        simp only at h
        obtain ⟨⟨ia, ta, ma⟩, hca, h⟩ := bind_eq_ok h
        obtain ⟨hwa, hga, hma, hra⟩ := ih t a depth cache ia ta ma A hw hm hA hca
        obtain ⟨⟨ib, tb, mb⟩, hcb, h⟩ := bind_eq_ok h
        obtain ⟨hwb, hgb, hmb, hrb⟩ := ih ta b depth ma ib tb mb B hwa hma (hB.mono hga) hcb
        exact range_construct hiNames hwb (readingExtends_trans hga hgb) hmb hr
          (.app (hra.mono hgb) hrb) h
      | @lam a b A B hA hB =>
        simp only at h
        obtain ⟨⟨ia, ta, ma⟩, hca, h⟩ := bind_eq_ok h
        obtain ⟨hwa, hga, hma, hra⟩ := ih t a depth cache ia ta ma A hw hm hA hca
        obtain ⟨nextDepth, hd, h⟩ := bind_eq_ok h
        have hds := UScalar.add_equiv depth 1#u32
        rw [hd] at hds
        simp only [Result.match.ok] at hds
        have hdepth : nextDepth.val = depth.val + 1 := hds.2.1
        obtain ⟨⟨ib, tb, mb⟩, hcb, h⟩ := bind_eq_ok h
        obtain ⟨hwb, hgb, hmb, hrb⟩ := ih ta b nextDepth ma ib tb mb B hwa hma (hB.mono hga) hcb
        apply range_construct hiNames hwb (readingExtends_trans hga hgb) hmb hr (h := h)
        simpa only [abstractRange, ConLeche.Expr.abstractRange, hdepth] using
          NodeReads.lam (hra.mono hgb) hrb
      | @pi a b A B hA hB =>
        simp only at h
        obtain ⟨⟨ia, ta, ma⟩, hca, h⟩ := bind_eq_ok h
        obtain ⟨hwa, hga, hma, hra⟩ := ih t a depth cache ia ta ma A hw hm hA hca
        obtain ⟨nextDepth, hd, h⟩ := bind_eq_ok h
        have hds := UScalar.add_equiv depth 1#u32
        rw [hd] at hds
        simp only [Result.match.ok] at hds
        have hdepth : nextDepth.val = depth.val + 1 := hds.2.1
        obtain ⟨⟨ib, tb, mb⟩, hcb, h⟩ := bind_eq_ok h
        obtain ⟨hwb, hgb, hmb, hrb⟩ := ih ta b nextDepth ma ib tb mb B hwa hma (hB.mono hga) hcb
        apply range_construct hiNames hwb (readingExtends_trans hga hgb) hmb hr (h := h)
        simpa only [abstractRange, ConLeche.Expr.abstractRange, hdepth] using
          NodeReads.pi (hra.mono hgb) hrb
      | @letE a v b A V B hA hV hB =>
        simp only at h
        obtain ⟨⟨ia, ta, ma⟩, hca, h⟩ := bind_eq_ok h
        obtain ⟨hwa, hga, hma, hra⟩ := ih t a depth cache ia ta ma A hw hm hA hca
        obtain ⟨⟨iv, tv, mv⟩, hcv, h⟩ := bind_eq_ok h
        obtain ⟨hwv, hgv, hmv, hrv⟩ := ih ta v depth ma iv tv mv V hwa hma (hV.mono hga) hcv
        obtain ⟨nextDepth, hd, h⟩ := bind_eq_ok h
        have hds := UScalar.add_equiv depth 1#u32
        rw [hd] at hds
        simp only [Result.match.ok] at hds
        have hdepth : nextDepth.val = depth.val + 1 := hds.2.1
        obtain ⟨⟨ib, tb, mb⟩, hcb, h⟩ := bind_eq_ok h
        have hga' := readingExtends_trans hga hgv
        obtain ⟨hwb, hgb, hmb, hrb⟩ := ih tv b nextDepth mv ib tb mb B hwv hmv (hB.mono hga') hcb
        apply range_construct hiNames hwb (readingExtends_trans hga' hgb) hmb hr (h := h)
        simpa only [abstractRange, ConLeche.Expr.abstractRange, hdepth] using
          NodeReads.letE (hra.mono (readingExtends_trans hgv hgb)) (hrv.mono hgb) hrb
      | @proj n index a nm A hn hA =>
        simp only at h
        obtain ⟨⟨ia, ta, ma⟩, hca, h⟩ := bind_eq_ok h
        obtain ⟨hwa, hga, hma, hra⟩ := ih t a depth cache ia ta ma A hw hm hA hca
        exact range_construct hiNames hwa hga hma hr (.proj hn hra) h
      | bound | sort | const | nat | str =>
        simp only at h
        cases Result.ok_injective h
        exact ⟨hw, readingExtends_refl _ _, hm, hr⟩

/-- The public inclusive-range abstraction starts with an empty memo and depth zero. -/
theorem abstract_range_spec {t env locals e x lo hi result t'}
    (hiNames : NamesInjective env.name_keys) (hw : TermsWF t env locals)
    (hr : ExprReads t env locals e x)
    (h : term.Terms.abstract_range t e lo hi = ok (result, t')) :
    TermsWF t' env locals ∧ ReadingExtends t t' env env ∧
      ExprReads t' env locals result (x.abstractRange lo.val (hi.val + 1 - lo.val) 0) := by
  unfold term.Terms.abstract_range at h
  obtain ⟨memo, hm, h⟩ := bind_eq_ok h
  obtain ⟨⟨index, next, final⟩, hgo, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hm' : RangeMemoWF t env locals lo hi memo := by
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hm
    obtain ⟨_, _, hm⟩ := bind_eq_ok hm
    cases Result.ok_injective hm
    intro key r hr
    simp [Model.FiniteMap.empty] at hr
  obtain ⟨hw', hg, _, hout⟩ := abstract_range_go_spec env locals (lo, hi) hiNames
    t e 0#u32 memo result t' final x hw hm' hr hgo
  exact ⟨hw', hg, hout⟩

end Kernel.Proof.Terms
