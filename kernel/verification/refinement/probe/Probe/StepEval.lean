import Probe.EngineHelpers

/-!
# Vertical-Cut Step Proofs — Eval, WHNF, Step, Types, and Instantiate (18 of 34 components)

Proves the `stepFn_all` preservation step for 18 mutual components of `scoped_whnf.mutual`:
`eval`, `eval_leaf`, `eval_memo`, `eval_memo_c`, `eval_memo_c1`, `eval_memo_c2`, `eval_compound`,
`whnf`, `whnf_walk`, `whnf_walk_loop0`, `step`, `step_c`, `sort_level`, `source_sort_level`,
`head_type`, `value_type`, `lam_domain`, `instantiate`.
-/

open Aeneas Aeneas.Std Result Metalean
open Probe.Mutual

namespace Probe

/-! ### Small local helpers -/

theorem cutExprDenotes_closed_zero {ζ : Sigs}
    {nodes : Nat → Option Kernel.expr_ast.Node}
    {srcLevels : Nat → Option Kernel.level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} :
    ∀ {k : Nat} {e : U32} {r : Expr ζ ps.length k},
      CutExprDenotes nodes srcLevels ps hnodup e r →
      ∀ (m : Nat), (∀ i, i ≥ m → ¬ LooseIn nodes e i) →
        ∃ r' : Expr ζ ps.length m, CutExprDenotes nodes srcLevels ps hnodup e r' := by
  intro k e r h
  induction h with
  | @bound n e' idx hlt hn =>
    intro m hcl
    by_cases hm : idx.val < m
    · exact ⟨_, .bound hm hn⟩
    · exact (hcl idx.val (Nat.le_of_not_lt hm) (.bound hn)).elim
  | sort hn hu =>
    intro m _; exact ⟨_, CutExprDenotes.sort (n := m) hn hu⟩
  | lam hn hd hb ihd ihb =>
    intro m hcl
    obtain ⟨d', hd'⟩ := ihd m (fun i hi hli => hcl i hi (.lamDom hn hli))
    obtain ⟨b', hb'⟩ := ihb (m + 1) (fun i hi hli => by
      cases i with
      | zero => omega
      | succ j => exact hcl j (by omega) (.lamBody hn hli))
    exact ⟨_, .lam hn hd' hb'⟩
  | pi hn hd hb ihd ihb =>
    intro m hcl
    obtain ⟨d', hd'⟩ := ihd m (fun i hi hli => hcl i hi (.piDom hn hli))
    obtain ⟨b', hb'⟩ := ihb (m + 1) (fun i hi hli => by
      cases i with
      | zero => omega
      | succ j => exact hcl j (by omega) (.piBody hn hli))
    exact ⟨_, .pi hn hd' hb'⟩

theorem subst_zero_eq_of_closed {ζ : Sigs}
    {nodes : Nat → Option Kernel.expr_ast.Node}
    {srcLevels : Nat → Option Kernel.level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {k n : Nat} {e : U32} {r₀ : Expr ζ ps.length 0} {r : Expr ζ ps.length k}
    {σ : Subst ζ ps.length k n}
    (h₀ : CutExprDenotes nodes srcLevels ps hnodup e r₀)
    (hr : CutExprDenotes nodes srcLevels ps hnodup e r)
    (hcl : ∀ i, ¬ LooseIn nodes e i) :
    r₀.subst (fun i : Fin 0 => Fin.elim0 i) = r.subst σ :=
  CutExprDenotes.subst_eq_of_loose_agree_het h₀ hr (fun _ _ _ hli => (hcl _ hli).elim)

theorem root_consChain {W : EvalWorld} {s : Kernel.nbe.Store} (hinv : StoreInv W s) :
    ConsChainEnv s.envs.val Kernel.nbe.ROOT 0 := by
  obtain ⟨h0, hl, hs, hf, _⟩ := hinv.rootEnv
  have hroot : (Kernel.nbe.ROOT).val = 0 := by unfold Kernel.nbe.ROOT; rfl
  exact .root (by simpa [hroot] using h0) (by simpa [hroot] using hl) (by simpa [hroot] using hs) (by simpa [hroot] using hf)

theorem envNodesInv_get {W : EvalWorld} {s : Kernel.nbe.Store} (hinv : StoreInv W s) :
    ∀ {e : Kernel.nbe.EnvId} {k i : Nat} {u : Kernel.nbe.V},
      ConsChainEnv s.envs.val e k → EnvChainGet s.envs.val e i u → u ≠ Kernel.nbe.UNUSED →
      u.val < s.vals.val.length := by
  intro e k i u hc hg hne
  induction hg generalizing k with
  | @zero e he hlen _ =>
    have he_ne : e.val ≠ 0 := by
      intro h0; obtain ⟨_, hl0, _⟩ := hinv.rootEnv
      have : (0#u32).val = 0 := rfl; simp only [h0, hl0] at hlen; omega
    exact (hinv.envNodesInv _ he he_ne).2.2.1
  | succ he hlen _ _ ih =>
    cases hc with
    | root _ hl0 _ _ => have : (0#u32).val = 0 := rfl; rw [hl0] at hlen; omega
    | cons _ _ _ _ _ hpar => exact ih hpar hne

theorem consChainEnv_len_eq {s : Kernel.nbe.Store} {e : Kernel.nbe.EnvId}
    {k₁ k₂ : Nat} (h₁ : ConsChainEnv s.envs.val e k₁) (h₂ : ConsChainEnv s.envs.val e k₂) : k₁ = k₂ := by
  obtain ⟨_, hl1, _, _⟩ := consChainEnv_fields h₁
  obtain ⟨_, hl2, _, _⟩ := consChainEnv_fields h₂
  omega

private theorem v_ne_unused_iff (a : Kernel.nbe.V) :
    core.cmp.PartialEq.ne.trait_default Kernel.nbe.V.Insts.CoreCmpPartialEqV a Kernel.nbe.UNUSED =
      Result.ok (decide (a ≠ Kernel.nbe.UNUSED)) := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
  simp only [Kernel.nbe.V.Insts.CoreCmpPartialEqV.eq]
  by_cases h : a = Kernel.nbe.UNUSED <;> simp [h]

theorem ne_unused_of_val_var {W : EvalWorld} {s : Kernel.nbe.Store} (hinv : StoreInv W s)
    {a lvl dv : U32} (ha : a.val < s.vals.val.length)
    (hv : (s.vals.val[a.val]'ha).val = .Neutral (.Var lvl dv) 0#u32) : a ≠ Kernel.nbe.UNUSED := by
  rintro rfl
  obtain ⟨h0lt, huz⟩ := hinv.unusedZero
  have h0 : Kernel.nbe.UNUSED.val = 0 := by unfold Kernel.nbe.UNUSED; rfl
  have h1 : s.vals.val[0]? = some (s.vals.val[0]'h0lt) := List.getElem?_eq_getElem h0lt
  have h2 : s.vals.val[0]? = some (s.vals.val[Kernel.nbe.UNUSED.val]'ha) := by rw [← h0]; exact List.getElem?_eq_getElem ha
  have heq := Option.some.inj (h1.symm.trans h2)
  rw [← heq, huz] at hv; cases hv

theorem eval_val_of_cutClosed {W : EvalWorld} {en : Kernel.nbe.Engine}
    {bd : Nat} {e : U32} (hc : CutExprClosedComp (engineMetas en) W.nodes bd e)
    (hd : ∃ d b, W.nodes e.val = some (.Lam d b) ∨ W.nodes e.val = some (.Pi d b)) :
    ∀ m, engineMetas en e.val = some m → m.key_support = .Closed := by
  cases hc with
  | bound hn | sort hn => rcases hd with ⟨_, _, h1 | h1⟩ <;> rw [hn] at h1 <;> cases h1
  | lam _ hcl _ _ | pi _ hcl _ _ => intro m hm; obtain ⟨m', hm', hk⟩ := hcl; rw [hm] at hm'; cases hm'; exact hk

/-! ### 1. `eval` -/

theorem step_eval_proof {W : EvalWorld} {f : MutualTuple} (ih : CutContract W f) :
    EvalSpec W (step_eval f) := by
  intro en env e hwf ⟨bd, hc⟩ hcc res en' h
  unfold step_eval at h
  rw [engine_view_spec, bind_ok] at h
  obtain ⟨nd, hnd, h⟩ := bind_eq_ok h
  have hW := view_node_spec hwf hnd
  cases hc with
  | @bound _ _ idx hn =>
    rw [hn] at hW; cases hW
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨k₀, hcc₀⟩ := hcc
    refine ⟨.refl en, hwf, fun v hv => ⟨fun {k n Γ r' σ} hcc' hden hbr => ?_, fun hwh => ?_⟩⟩
    · subst hv
      obtain ⟨hlt, hget⟩ := view_lookup_spec hwf hcc' hr
      cases hden with
      | bound _ hnb =>
        rw [hn] at hnb; cases hnb
        simp only [Expr.subst]
        have hli : LooseIn W.nodes e (k - 1 - (k - 1 - idx.val)) := by
          have : k - 1 - (k - 1 - idx.val) = idx.val := by omega
          rw [this]; exact .bound hn
        have hget' : EnvChainGet en.s.envs.val env (k - 1 - (k - 1 - idx.val)) v := by
          have : k - 1 - (k - 1 - idx.val) = idx.val := by omega
          rwa [this]
        exact (hbr ⟨k - 1 - idx.val, by omega⟩ hli).2 v hget'
      | sort hnb _ | lam hnb _ _ | pi hnb _ _ => rw [hn] at hnb; cases hnb
    · subst hv
      obtain ⟨_, hget⟩ := view_lookup_spec hwf hcc₀ hr
      exact hwh idx.val v (.bound hn) hget
  | @sort _ _ l hn =>
    rw [hn] at hW; cases hW
    obtain ⟨hext, hwf', hok⟩ := ih.eval_leaf en env e hwf ⟨l, hn⟩ hcc res en' h
    exact ⟨hext, hwf', fun v hv => ⟨(hok v hv).1, fun _ => (hok v hv).2⟩⟩
  | @lam _ _ d b hn hcl hd hb =>
    rw [hn] at hW; cases hW
    obtain ⟨hext, hwf', hok⟩ := ih.eval_memo en env e hwf ⟨_, .lam hn hcl hd hb⟩ ⟨d, b, Or.inl hn⟩ hcc res en' h
    exact ⟨hext, hwf', fun v hv => ⟨(hok v hv).1, fun _ => (hok v hv).2⟩⟩
  | @pi _ _ d b hn hcl hd hb =>
    rw [hn] at hW; cases hW
    obtain ⟨hext, hwf', hok⟩ := ih.eval_memo en env e hwf ⟨_, .pi hn hcl hd hb⟩ ⟨d, b, Or.inr hn⟩ hcc res en' h
    exact ⟨hext, hwf', fun v hv => ⟨(hok v hv).1, fun _ => (hok v hv).2⟩⟩

/-! ### 2. `eval_leaf` -/

theorem step_eval_leaf_proof {W : EvalWorld} {f : MutualTuple} (_ih : CutContract W f) :
    EvalLeafSpec W (step_eval_leaf f) := by
  intro en env e hwf ⟨l, hln⟩ ⟨k₀, hcc₀⟩ res en' h
  unfold step_eval_leaf at h
  rw [engine_view_spec, bind_ok] at h
  obtain ⟨nd, hnd, h⟩ := bind_eq_ok h
  have hW := view_node_spec hwf hnd
  rw [hln] at hW; cases hW
  dsimp only at h
  by_cases hl0 : l = 0#u32
  · subst hl0
    change (do
      let b ← core.cmp.PartialEq.ne.trait_default Kernel.nbe.V.Insts.CoreCmpPartialEqV en.s.prop_val Kernel.nbe.UNUSED
      if b then Result.ok (core.result.Result.Ok en.s.prop_val, en)
      else do
        let (v1, self1) ← Kernel.nbe.Engine.sort en 0#u32
        Result.ok (core.result.Result.Ok v1, { self1 with s := { self1.s with prop_val := v1 } })) = Result.ok (res, en') at h
    rw [v_ne_unused_iff, bind_ok] at h
    split at h
    · rename_i hne
      have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hne' : en.s.prop_val ≠ Kernel.nbe.UNUSED := of_decide_eq_true hne
      obtain ⟨hv, hval⟩ := hwf.storeInv.propVal hne'
      refine ⟨.refl en, hwf, fun v hv0 => ⟨fun {_ _ Γ r σ} _ hden _ => ?_, ?_⟩⟩
      · cases hv0
        cases hden with
        | sort hns hu =>
          rw [hln] at hns; cases hns
          have hu0 : UnivDenotes W.srcLevels W.ps W.hnodup 0#u32 .zero := ⟨.zero, .zero W.srcZeroLevel, rfl⟩
          have hueq := UnivDenotes.functional hu hu0; subst hueq
          exact .sort hv hval ⟨.zero, .zero hwf.storeInv.zeroLevel, rfl⟩
        | bound _ hns | lam hns _ _ | pi hns _ _ => rw [hln] at hns; cases hns
      · cases hv0; exact ⟨hv, by rw [hval]; trivial⟩
    · obtain ⟨⟨v1, en1⟩, hsort, h⟩ := bind_eq_ok h
      have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have h0lt : (0#u32).val < en.s.u.levels.tail.val.length := by
        have hz := hwf.storeInv.zeroLevel
        rw [uLevels_inMem_arenaCell hwf.storeInv.uLevelsInMem] at hz
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt (by simpa using hge))] at hz; cases hz
      obtain ⟨hext1, hwf1, hv1, hv1_val⟩ := engine_sort_spec hwf h0lt hsort
      obtain ⟨hsext2, hsinv2⟩ := hwf1.storeInv.of_same_vecs (s' := { en1.s with prop_val := v1 })
        rfl rfl rfl hwf1.storeInv.instsEpoch (fun _ => ⟨hv1, hv1_val⟩) hwf1.storeInv.sortsInv
        hwf1.storeInv.varsInv hwf1.storeInv.importedInv hwf1.storeInv.constsInv
        hwf1.storeInv.evalInv hwf1.storeInv.inferInv hwf1.storeInv.instsInv
        hwf1.storeInv.equalInv hwf1.storeInv.levelEqsInv hwf1.storeInv.extendedInv
      have hext2 : EngineExtends en1 { en1 with s := { en1.s with prop_val := v1 } } := {
        store := hsext2, tEq := rfl, nodesEq := rfl, metaEq := rfl, envEq := rfl,
        localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl, dEq := rfl }
      refine ⟨hext1.trans hext2, hwf1.of_ext hext2.toLoose hsinv2, fun v hv0 => ⟨fun {_ _ Γ r σ} _ hden _ => ?_, ?_⟩⟩
      · cases hv0
        cases hden with
        | sort hns hu =>
          rw [hln] at hns; cases hns
          have hu0 : UnivDenotes W.srcLevels W.ps W.hnodup 0#u32 .zero := ⟨.zero, .zero W.srcZeroLevel, rfl⟩
          have hueq := UnivDenotes.functional hu hu0; subst hueq
          exact .sort hv1 hv1_val ⟨.zero, .zero hwf1.storeInv.zeroLevel, rfl⟩
        | bound _ hns | lam hns _ _ | pi hns _ _ => rw [hln] at hns; cases hns
      · cases hv0; exact ⟨hv1, by rw [hv1_val]; trivial⟩
  · have hbv_ne : l.bv ≠ 0#32 := fun hb => hl0 (uscalar_eq_of_bv hb)
    have hcase : (do
        let i ← lift (UScalar.cast .Usize env)
        let en_1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Kernel.nbe.EnvNode) en.s.envs i
        let key ← Kernel.table.pack en_1.subst e
        let o ← Kernel.table.Table.get Kernel.nbe.V.Insts.CoreMarkerCopy Kernel.nbe.V.Insts.CoreDefaultDefault en.s.consts key
        match o with
        | none => do
          let (l1, self1) ← Kernel.nbe.Engine.import_level en l
          let (l2, self2) ← Kernel.nbe.Engine.subst_level self1 env l1
          let (v1, self3) ← Kernel.nbe.Engine.sort self2 l2
          let i1 ← lift (UScalar.cast .Usize e)
          let s ← Kernel.term.Terms.Insts.CoreOpsDerefDerefStorage.deref self3.t
          let i2 ← Kernel.verified_arena.Arena.base_len s.nodes
          if i1 < i2 then do
            let t ← Kernel.table.Table.insert Kernel.nbe.V.Insts.CoreMarkerCopy Kernel.nbe.V.Insts.CoreDefaultDefault self3.s.consts key v1
            Result.ok (core.result.Result.Ok v1, { self3 with s := { self3.s with consts := t } })
          else Result.ok (core.result.Result.Ok v1, self3)
        | some v1 => Result.ok (core.result.Result.Ok v1, en)) = Result.ok (res, en') := by
      split at h
      · exact (hl0 rfl).elim
      · exact h
    simp only [lift, bind_ok] at hcase
    obtain ⟨en1_nd, hen1_nd, hcase⟩ := bind_eq_ok hcase
    obtain ⟨he_lt, he_eq⟩ := vec_index_eq_ok hen1_nd
    simp only [U32.cast_Usize_val_eq] at he_lt he_eq
    obtain ⟨_, _, hsub, _⟩ := consChainEnv_fields hcc₀
    have hsub_nd : en1_nd.subst = Kernel.nbe.NONE := by rw [← he_eq]; exact hsub
    obtain ⟨key, hkey, hcase⟩ := bind_eq_ok hcase
    have hkw := table_words_pack en1_nd.subst e hkey
    obtain ⟨o, ho, hcase⟩ := bind_eq_ok hcase
    cases o with
    | some v1 =>
      have heq := Result.ok_injective hcase; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hfound := table_get_spec hwf.storeInv.constsInv ho _ hkw
      obtain ⟨u₀, hu₀⟩ := W.sortLevelsValid e.val l hln
      obtain ⟨hv₀, l'₀, hl'₀, _⟩ := hfound e (by rw [← hsub_nd]) l u₀ hln hu₀
      refine ⟨.refl en, hwf, fun v hv0 => ⟨fun {_ _ Γ r σ} _ hden _ => ?_, ?_⟩⟩
      · cases hv0
        cases hden with
        | sort hns hu =>
          rw [hln] at hns; cases hns
          obtain ⟨hv, l', hl', hu'⟩ := hfound e (by rw [← hsub_nd]) l _ hln hu
          exact .sort hv hl' hu'
        | bound _ hns | lam hns _ _ | pi hns _ _ => rw [hln] at hns; cases hns
      · cases hv0; exact ⟨hv₀, by rw [hl'₀]; trivial⟩
    | none =>
      obtain ⟨⟨l1, en1⟩, himp, hcase⟩ := bind_eq_ok hcase
      obtain ⟨⟨l2, en2⟩, hsub_l, hcase⟩ := bind_eq_ok hcase
      obtain ⟨u₀, hu₀⟩ := W.sortLevelsValid e.val l hln
      obtain ⟨he1, hwf1, hl1_lt, hl1_den⟩ := engine_import_level_spec hwf hu₀ himp
      have hsub_eq := engine_subst_level_spec (l := l1) (hcc₀.mono he1.store)
      rw [hsub_eq] at hsub_l
      have heq2 := Result.ok_injective hsub_l; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
      change (do
        let (v1, self3) ← en1.sort l1
        let s ← Kernel.term.Terms.Insts.CoreOpsDerefDerefStorage.deref self3.t
        let i2 ← Kernel.verified_arena.Arena.base_len s.nodes
        if UScalar.cast .Usize e < i2 then do
          let t ← Kernel.table.Table.insert Kernel.nbe.V.Insts.CoreMarkerCopy Kernel.nbe.V.Insts.CoreDefaultDefault self3.s.consts key v1
          Result.ok (core.result.Result.Ok v1, { self3 with s := { self3.s with consts := t } })
        else Result.ok (core.result.Result.Ok v1, self3)) = Result.ok (res, en') at hcase
      obtain ⟨⟨v1, en3⟩, hsort, hcase⟩ := bind_eq_ok hcase
      obtain ⟨_, _, hcase⟩ := bind_eq_ok hcase
      obtain ⟨i2, _, hcase⟩ := bind_eq_ok hcase
      obtain ⟨he3, hwf3, hv1, hv1_val⟩ := engine_sort_spec hwf1 hl1_lt hsort
      have hl1_den3 := hl1_den.mono_ext he3.store.uLevelsExt
      split at hcase
      · obtain ⟨t', ht', hcase⟩ := bind_eq_ok hcase
        have heq3 := Result.ok_injective hcase; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq3
        have hconsts' := table_insert_spec hwf3.storeInv.constsInv (fun kw hkw' e' heq_kw l' u' hln' hu' => by
          have hkw_eq : kw = Std.Array.make 2#usize [en1_nd.subst, e] := Result.ok_injective (hkw'.symm.trans hkw)
          have hlt := congrArg (fun a : Std.Array U32 2#usize => a.val) (heq_kw.symm.trans hkw_eq)
          have he_eq' : e' = e := (List.cons.inj (List.cons.inj hlt).2).1
          subst he_eq'; rw [hln] at hln'; cases hln'
          have hu_eq : u' = u₀ := UnivDenotes.functional hu' hu₀
          subst hu_eq; exact ⟨hv1, l1, hv1_val, hl1_den3⟩) ht'
        obtain ⟨hsext4, hsinv4⟩ := hwf3.storeInv.of_same_vecs (s' := { en3.s with consts := t' })
          rfl rfl rfl hwf3.storeInv.instsEpoch hwf3.storeInv.propVal hwf3.storeInv.sortsInv
          hwf3.storeInv.varsInv hwf3.storeInv.importedInv hconsts'
          hwf3.storeInv.evalInv hwf3.storeInv.inferInv hwf3.storeInv.instsInv
          hwf3.storeInv.equalInv hwf3.storeInv.levelEqsInv hwf3.storeInv.extendedInv
        have hext4 : EngineExtends en3 { en3 with s := { en3.s with consts := t' } } := {
          store := hsext4, tEq := rfl, nodesEq := rfl, metaEq := rfl, envEq := rfl,
          localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl, dEq := rfl }
        refine ⟨(he1.trans he3).trans hext4, hwf3.of_ext hext4.toLoose hsinv4, fun v hv0 => ⟨fun {_ _ Γ r σ} _ hden _ => ?_, ?_⟩⟩
        · cases hv0
          cases hden with
          | sort hns hu =>
            rw [hln] at hns; cases hns
            have hueq := UnivDenotes.functional hu hu₀; subst hueq
            exact .sort hv1 hv1_val hl1_den3
          | bound _ hns | lam hns _ _ | pi hns _ _ => rw [hln] at hns; cases hns
        · cases hv0; exact ⟨hv1, by rw [hv1_val]; trivial⟩
      · have heq3 := Result.ok_injective hcase; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq3
        refine ⟨he1.trans he3, hwf3, fun v hv0 => ⟨fun {_ _ Γ r σ} _ hden _ => ?_, ?_⟩⟩
        · cases hv0
          cases hden with
          | sort hns hu =>
            rw [hln] at hns; cases hns
            have hueq := UnivDenotes.functional hu hu₀; subst hueq
            exact .sort hv1 hv1_val hl1_den3
          | bound _ hns | lam hns _ _ | pi hns _ _ => rw [hln] at hns; cases hns
        · cases hv0; exact ⟨hv1, by rw [hv1_val]; trivial⟩

/-! ### 3–6. `eval_memo` and its 3 closure wrappers -/

theorem step_eval_memo_c_proof {W : EvalWorld} {f : MutualTuple} (ih : CutContract W f) :
    EvalMemoCSpec W id (step_eval_memo_c f) := by
  intro ⟨env, e⟩ en hwf hc hlp hcc res en' h
  exact ih.eval_compound en env e hwf hc hlp hcc res en' h

theorem step_eval_memo_c1_proof {W : EvalWorld} {f : MutualTuple} (ih : CutContract W f) :
    EvalMemoCSpec W id (step_eval_memo_c1 f) := by
  intro ⟨env, e⟩ en hwf hc hlp hcc res en' h
  exact ih.eval_compound en env e hwf hc hlp hcc res en' h

theorem step_eval_memo_c2_proof {W : EvalWorld} {f : MutualTuple} (ih : CutContract W f) :
    EvalMemoCSpec W id (step_eval_memo_c2 f) := by
  intro ⟨env, e⟩ en hwf hc hlp hcc res en' h
  exact ih.eval_compound en env e hwf hc hlp hcc res en' h

theorem step_eval_memo_proof {W : EvalWorld} {f : MutualTuple} (ih : CutContract W f) :
    EvalCompSpec W (step_eval_memo f) := by
  intro en env e hwf ⟨bd, hc⟩ hlp ⟨k₀, hcc₀⟩ res en' h
  unfold step_eval_memo at h
  rw [engine_view_spec, bind_ok, view_has_free_spec hwf.noLocals e, bind_ok] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨r0, en1⟩, hfke, h⟩ := bind_eq_ok h
  have hcl_m := eval_val_of_cutClosed hc hlp
  obtain ⟨hen1_eq, hr0_eq, m, hm⟩ := engine_fast_key_env_closed_spec hcc₀ hcl_m hfke
  rw [hen1_eq, hr0_eq] at h
  have hcl : ∀ i, ¬ LooseIn W.nodes e i := (hwf.metaWF e m hm).1 (hcl_m m hm)
  have hnot_ge : ¬ (Kernel.nbe.ROOT ≥ en.first_trial_env) := by
    rw [hwf.firstTrial]; unfold Kernel.nbe.ROOT Kernel.nbe.NONE; decide
  change (if Kernel.nbe.ROOT ≥ en.first_trial_env then _ else _) = Result.ok (res, en') at h
  simp only [hnot_ge, ↓reduceIte] at h
  obtain ⟨key, hkey, h⟩ := bind_eq_ok h
  have hkw := table_words_pack Kernel.nbe.ROOT e hkey
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have hroot := root_consChain hwf.storeInv
  cases o with
  | some v1 =>
    have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    refine ⟨.refl en, hwf, fun v hv => ⟨fun {_ _ Γ r σ} _ hden _ => ?_, ?_⟩⟩
    · cases hv
      obtain ⟨r₀, hr₀⟩ := cutExprDenotes_closed_zero hden 0 (fun i _ => hcl i)
      rw [← subst_zero_eq_of_closed hr₀ hden hcl]
      exact (table_get_spec hwf.storeInv.evalInv ho _ hkw Kernel.nbe.ROOT e rfl (.refl en.s)).1 hroot hr₀ (fun i => Fin.elim0 i)
    · cases hv
      exact (table_get_spec hwf.storeInv.evalInv ho _ hkw Kernel.nbe.ROOT e rfl (.refl en.s)).2
  | none =>
    obtain ⟨⟨r1, en2⟩, hguard, h⟩ := bind_eq_ok h
    have hcall_wf : ∀ en0 res0 en1, EngineWF W en0 → en0.s = en.s → EngineExtends en en0 →
        proj_eval_memo_c2 f (Kernel.nbe.ROOT, e) en0 = Result.ok (res0, en1) →
        EngineExtends en0 en1 ∧ EngineWF W en1 := fun en0 res0 en1 hwf0 _ hext0 hc0 =>
      let hres := ih.eval_memo_c2 (Kernel.nbe.ROOT, e) en0 hwf0
        ⟨bd, by have hm : engineMetas en0 = engineMetas en := (by unfold engineMetas; rw [hext0.toLoose.metaEq, hext0.toLoose.tEq]); rw [hm]; exact hc⟩ hlp ⟨0, root_consChain hwf0.storeInv⟩ res0 en1 hc0
      ⟨hres.1, hres.2.1⟩
    obtain ⟨hext2, hwf2, hok2⟩ := engine_guarded_spec hwf hcall_wf hguard
    cases r1 with
    | Err err =>
      have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨hext2, hwf2, fun _ hc => by cases hc⟩
    | Ok val1 =>
      obtain ⟨t', ht', h⟩ := bind_eq_ok h
      have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      obtain ⟨en0, en1', hext0, hwf0, hs0, hc0, hs1', _, hext1'⟩ := hok2 val1 rfl
      have hres0 := ih.eval_memo_c2 (Kernel.nbe.ROOT, e) en0 hwf0
        ⟨bd, by have hm : engineMetas en0 = engineMetas en := (by unfold engineMetas; rw [hext0.toLoose.metaEq, hext0.toLoose.tEq]); rw [hm]; exact hc⟩ hlp ⟨0, root_consChain hwf0.storeInv⟩ (.Ok val1) en1' hc0
      have hrep_any : ∀ {s'' : Kernel.nbe.Store}, StoreExtends en2.s s'' →
          ∀ {k n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n}
            {r : Expr W.ζ W.ps.length k} {σ : Subst W.ζ W.ps.length k n},
            CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup e r →
            RepR W s'' Γ val1 (r.subst σ) := by
        intro s'' hext'' k n Γ r σ hden
        obtain ⟨r₀, hr₀⟩ := cutExprDenotes_closed_zero hden 0 (fun i _ => hcl i)
        rw [← subst_zero_eq_of_closed hr₀ hden hcl]
        have hrep1 := (hres0.2.2 val1 rfl).1 (Γ := Γ) (σ := fun i => Fin.elim0 i) (root_consChain hwf0.storeInv) hr₀ (fun i => Fin.elim0 i)
        exact RepR.mono (hext1'.store.trans hext'') hrep1
      have hwhnf_val1 : IsCutWhnfVal en2.s val1 := (hres0.2.2 val1 rfl).2.mono hext1'.store
      have heval' := table_insert_spec hwf2.storeInv.evalInv (fun kw hkw' env' e' heq_kw {_} hext'' => ⟨fun {_ _ _ _ _} _ hden _ => by
        have hkw_eq : kw = Std.Array.make 2#usize [Kernel.nbe.ROOT, e] := Result.ok_injective (hkw'.symm.trans hkw)
        have hlt := congrArg (fun a : Std.Array U32 2#usize => a.val) (heq_kw.symm.trans hkw_eq)
        have he_eq : e' = e := (List.cons.inj (List.cons.inj hlt).2).1
        subst he_eq
        exact hrep_any hext'' hden, hwhnf_val1.mono hext''⟩) ht'
      obtain ⟨hsext3, hsinv3⟩ := hwf2.storeInv.of_same_vecs (s' := { en2.s with eval := t' })
        rfl rfl rfl hwf2.storeInv.instsEpoch hwf2.storeInv.propVal hwf2.storeInv.sortsInv
        hwf2.storeInv.varsInv hwf2.storeInv.importedInv hwf2.storeInv.constsInv
        heval' hwf2.storeInv.inferInv hwf2.storeInv.instsInv
        hwf2.storeInv.equalInv hwf2.storeInv.levelEqsInv hwf2.storeInv.extendedInv
      have hext3 : EngineExtends en2 { en2 with s := { en2.s with eval := t' } } := {
        store := hsext3, tEq := rfl, nodesEq := rfl, metaEq := rfl, envEq := rfl,
        localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl, dEq := rfl }
      exact ⟨hext2.trans hext3, hwf2.of_ext hext3.toLoose hsinv3,
        fun v hv => ⟨fun {_ _ Γ r σ} _ hden _ => by cases hv; exact hrep_any hsext3 hden, by cases hv; exact hwhnf_val1.mono hsext3⟩⟩

/-! ### 7. `eval_compound` -/

theorem step_eval_compound_proof {W : EvalWorld} {f : MutualTuple} (_ih : CutContract W f) :
    EvalCompSpec W (step_eval_compound f) := by
  intro en env e hwf hc hlp ⟨k₀, hcc₀⟩ res en' h
  unfold step_eval_compound at h
  rw [engine_view_spec, bind_ok] at h
  obtain ⟨nd, hnd, h⟩ := bind_eq_ok h
  have hW := view_node_spec hwf hnd
  rcases hlp with ⟨d, b, hlam | hpi⟩
  · rw [hlam] at hW; cases hW
    obtain ⟨⟨v1, en1⟩, hpush, h⟩ := bind_eq_ok h
    have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hacyc : ∀ i u, EnvChainGet en.s.envs.val env i u → u ≠ Kernel.nbe.UNUSED → u.val < en.s.vals.val.length :=
      fun i u hgu hne => envNodesInv_get hwf.storeInv hcc₀ hgu hne
    obtain ⟨hext1, hwf1, hv1, hv1_val⟩ := engine_push_spec hwf hacyc (consChainEnv_in_bounds hcc₀) (fun _ h => by cases h) hpush
    refine ⟨hext1, hwf1, fun v hv => ⟨fun {k n Γ r σ} hcc hden hbr => ?_, ?_⟩⟩
    · cases hv
      cases hden with
      | lam hnl hd hb =>
        rw [hlam] at hnl; cases hnl
        have hli_to : ∀ (i : Fin k), LooseIn W.nodes d (k - 1 - i.val) ∨ LooseIn W.nodes b (k - 1 - i.val + 1) → LooseIn W.nodes e (k - 1 - i.val) :=
          fun _ hli => hli.elim (.lamDom hlam) (.lamBody hlam)
        exact .lam hv1 hv1_val (hcc.mono hext1.store) hd hb
          (fun i hli => let h1 := (hbr i (hli_to i hli)).1; ⟨h1.choose, h1.choose_spec.1.mono hext1.store, h1.choose_spec.2⟩)
          (fun i hli u hgu => RepR.mono hext1.store ((hbr i (hli_to i hli)).2 u (envChainGet_restrict hwf.storeInv hext1.store (consChainEnv_in_bounds hcc) hgu).1))
      | bound _ hnl | sort hnl _ | pi hnl _ _ => rw [hlam] at hnl; cases hnl
    · cases hv; exact ⟨hv1, by rw [hv1_val]; trivial⟩
  · rw [hpi] at hW; cases hW
    obtain ⟨⟨v1, en1⟩, hpush, h⟩ := bind_eq_ok h
    have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hacyc : ∀ i u, EnvChainGet en.s.envs.val env i u → u ≠ Kernel.nbe.UNUSED → u.val < en.s.vals.val.length :=
      fun i u hgu hne => envNodesInv_get hwf.storeInv hcc₀ hgu hne
    obtain ⟨hext1, hwf1, hv1, hv1_val⟩ := engine_push_spec hwf hacyc (consChainEnv_in_bounds hcc₀) (fun _ h => by cases h) hpush
    refine ⟨hext1, hwf1, fun v hv => ⟨fun {k n Γ r σ} hcc hden hbr => ?_, ?_⟩⟩
    · cases hv
      cases hden with
      | pi hnp hd hb =>
        rw [hpi] at hnp; cases hnp
        have hli_to : ∀ (i : Fin k), LooseIn W.nodes d (k - 1 - i.val) ∨ LooseIn W.nodes b (k - 1 - i.val + 1) → LooseIn W.nodes e (k - 1 - i.val) :=
          fun _ hli => hli.elim (.piDom hpi) (.piBody hpi)
        exact .pi hv1 hv1_val (hcc.mono hext1.store) hd hb
          (fun i hli => let h1 := (hbr i (hli_to i hli)).1; ⟨h1.choose, h1.choose_spec.1.mono hext1.store, h1.choose_spec.2⟩)
          (fun i hli u hgu => RepR.mono hext1.store ((hbr i (hli_to i hli)).2 u (envChainGet_restrict hwf.storeInv hext1.store (consChainEnv_in_bounds hcc) hgu).1))
      | bound _ hnp | sort hnp _ | lam hnp _ _ => rw [hpi] at hnp; cases hnp
    · cases hv; exact ⟨hv1, by rw [hv1_val]; trivial⟩

/-! ### 8–12. `whnf`, `whnf_walk`, `whnf_walk_loop0`, `step`, `step_c` -/

theorem step_step_c_proof {W : EvalWorld} {f : MutualTuple} (_ih : CutContract W f) :
    StepCSpec W (step_step_c f) := by
  intro hd sp v b en hwf ⟨lvl, ty, hhd⟩ res en' h
  subst hhd
  unfold step_step_c at h
  have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  exact ⟨.refl en, hwf, fun opt hopt => by cases hopt; rfl⟩

theorem step_step_proof {W : EvalWorld} {f : MutualTuple} (ih : CutContract W f) :
    StepSpec W (step_step f) := by
  intro en v b hwf ⟨hv, lvl, ty, hval⟩ res en' h
  unfold step_step at h
  rw [engine_view_spec, bind_ok] at h
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  obtain ⟨hv', hv2_eq⟩ := view_val_spec hv2
  rw [hval] at hv2_eq; subst hv2_eq
  simp only [lift, bind_ok] at h
  obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
  obtain ⟨hv'', hsl_eq⟩ := vec_index_eq_ok hsl
  simp only [U32.cast_Usize_val_eq] at hv'' hsl_eq
  have hred := hwf.storeInv.redInv v.val hv
  dsimp only at hred
  rw [hval] at hred
  have hred_cases := hred rfl
  rw [hsl_eq] at hred_cases
  rcases hred_cases with hnone | hstuck
  · have hnone' : sl.red = 4294967295#u32 := by rw [hnone]; unfold Kernel.nbe.NONE; rfl
    rw [hnone'] at h
    obtain ⟨⟨r0, en1⟩, hcp, h⟩ := bind_eq_ok h
    obtain ⟨hext1, hwf1, hs1⟩ := engine_charge_probe_spec hwf hcp
    cases r0 with
    | Err e =>
      have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨hext1, hwf1, fun _ hc => by cases hc⟩
    | Ok _ =>
      obtain ⟨⟨r1, en2⟩, hguard, h⟩ := bind_eq_ok h
      have hcall_wf : ∀ en0 res0 en1', EngineWF W en0 → en0.s = en1.s → EngineExtends en1 en0 →
          proj_step_c f (.Var lvl ty, 0#u32, v, b) en0 = Result.ok (res0, en1') →
          EngineExtends en0 en1' ∧ EngineWF W en1' := fun en0 res0 en1' hwf0 _ _ hc0 =>
        let hr := ih.step_c (.Var lvl ty) 0#u32 v b en0 hwf0 ⟨lvl, ty, rfl⟩ res0 en1' hc0
        ⟨hr.1, hr.2.1⟩
      obtain ⟨hext2, hwf2, hok2⟩ := engine_guarded_spec hwf1 hcall_wf hguard
      cases r1 with
      | Err e =>
        have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨hext1.trans hext2, hwf2, fun _ hc => by cases hc⟩
      | Ok opt =>
        obtain ⟨en0, en1', _, hwf0, _, hc0, _, _, _⟩ := hok2 opt rfl
        have hopt_none : opt = none := (ih.step_c (.Var lvl ty) 0#u32 v b en0 hwf0 ⟨lvl, ty, rfl⟩ (.Ok opt) en1' hc0).2.2 opt rfl
        subst hopt_none
        obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
        obtain ⟨⟨s1, back⟩, him, h⟩ := bind_eq_ok h
        have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hi1_eq : i1 = 4294967294#u32 := by
          unfold Kernel.nbe.STUCK at hi1
          have hsub : (core.num.U32.MAX - 1#u32 : Result U32) = Result.ok 4294967294#u32 := by
            have hmax : core.num.U32.MAX = 4294967295#u32 := by
              apply UScalar.eq_of_val_eq; simp [core.num.U32.MAX, U32.rMax]
            rw [hmax]; simp only [HSub.hSub, Sub.sub, UScalar.sub]; rfl
          rw [hsub] at hi1; exact (Result.ok_injective hi1).symm
        have hi2_eq : i2 = 4294967294#u32 := by
          simp [core.option.Option.map_or, hi1_eq] at hi2; exact hi2.symm
        obtain ⟨hidx, hs1_eq, hback⟩ := vec_index_mut_eq_ok him
        simp only [U32.cast_Usize_val_eq] at hidx hs1_eq hback
        have hval2 : (en2.s.vals.val[v.val]'hidx).val = .Neutral (.Var lvl ty) 0#u32 :=
          ((hext1.store.trans hext2.store).valsSame v.val hv).trans hval
        have hnew_val : ({ s1 with red := i2 }).val = (en2.s.vals.val[v.val]'hidx).val := by simp [hs1_eq]
        obtain ⟨hsext3, hsinv3⟩ := hwf2.storeInv.set_slot_meta hidx (hback { s1 with red := i2 }) hnew_val
          (by
            have hwd := hwf2.storeInv.whnfDomainInv v.val hidx
            dsimp only at hwd ⊢
            intro hne
            have hwd' := hwd (by simpa [hs1_eq] using hne)
            rw [hnew_val, hval2]; rw [hval2] at hwd'
            simpa [hs1_eq] using hwd')
          (by rw [hnew_val, hval2]; intro _; exact Or.inr hi2_eq)
        have hext3 : EngineExtends en2 { en2 with s := { en2.s with vals := back { s1 with red := i2 } } } := {
          store := hsext3, tEq := rfl, nodesEq := rfl, metaEq := rfl, envEq := rfl,
          localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl, dEq := rfl }
        exact ⟨(hext1.trans hext2).trans hext3, hwf2.of_ext hext3.toLoose hsinv3, fun _ hopt => by cases hopt; rfl⟩
  · rw [hstuck] at h
    have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨.refl en, hwf, fun _ hopt => by cases hopt; rfl⟩

theorem step_whnf_walk_loop0_proof {W : EvalWorld} {f : MutualTuple} (ih : CutContract W f) :
    WhnfWalkLoop0Spec W (step_whnf_walk_loop0 f) := by
  intro en v0 v1 trail env0 hwf hvar htr res h
  unfold step_whnf_walk_loop0 at h
  simp only [lift, bind_ok] at h
  obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
  obtain ⟨hv1, hsl_eq⟩ := vec_index_eq_ok hsl
  simp only [U32.cast_Usize_val_eq] at hv1 hsl_eq
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  split at hs1
  · rename_i hne
    obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
    obtain ⟨hv2, hs2_eq⟩ := vec_index_eq_ok hs2
    simp only [U32.cast_Usize_val_eq] at hv2 hs2_eq
    have heq1 := Result.ok_injective hs1; subst heq1
    have heq2 := Result.ok_injective h; subst heq2
    obtain ⟨_, lvl, ty, hval⟩ := hvar
    have hwd := hwf.storeInv.whnfDomainInv v1.val hv1
    dsimp only at hwd
    have hne' : (en.s.vals.val[v1.val]'hv1).whnf_or_domain ≠ Kernel.nbe.NONE := by
      rw [hsl_eq]; simpa using hne
    have hwd' := hwd hne'
    rw [hval] at hwd'
    have hcur_eq : s2.whnf_or_domain = v1 := UScalar.eq_of_val_eq (by rw [← hs2_eq]; exact hwd' rfl)
    exact ⟨.refl en, hwf, hcur_eq, htr⟩
  · obtain ⟨⟨r0, en1⟩, hstep, hs1⟩ := bind_eq_ok hs1
    obtain ⟨hext1, hwf1, hopt1⟩ := ih.step en v1 true hwf hvar r0 en1 hstep
    cases r0 with
    | Err e =>
      have heq1 := Result.ok_injective hs1; subst heq1
      have heq2 := Result.ok_injective h; subst heq2
      exact ⟨hext1, hwf1, fun _ hc => by cases hc⟩
    | Ok opt =>
      have hopt_none := hopt1 opt rfl; subst hopt_none
      obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
      obtain ⟨trail1, hpush, hs2⟩ := bind_eq_ok hs2
      have heq2 := Result.ok_injective hs2; subst heq2
      have heq1 := Result.ok_injective hs1; subst heq1
      have heq0 := Result.ok_injective h; subst heq0
      unfold smallvec.SmallVec.push at hpush
      obtain ⟨data', hdata', hpush⟩ := bind_eq_ok hpush
      have htr_eq := Result.ok_injective hpush; subst htr_eq
      have hdp := vec_push_eq_ok hdata'
      refine ⟨hext1, hwf1, rfl, fun x hx => ?_⟩
      rw [hdp] at hx; simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact htr x hx
      · rfl

theorem step_whnf_walk_proof {W : EvalWorld} {f : MutualTuple} (ih : CutContract W f) :
    WhnfWalkSpec W (step_whnf_walk f) := by
  intro en v hwf hvar res en' h
  unfold step_whnf_walk at h
  obtain ⟨trail, htrail, h1⟩ := bind_eq_ok h
  have htr_empty : trail.data.val = [] := by
    unfold smallvec.SmallVec.new at htrail
    have := Result.ok_injective htrail; rw [← this]; rfl
  obtain ⟨s, hs, h2⟩ := bind_eq_ok h1
  have hloop := ih.whnf_walk_loop0 en v v trail en.env hwf hvar (fun x hx => by rw [htr_empty] at hx; cases hx) s hs
  cases s with
  | inr p =>
    have heq := Result.ok_injective h2; subst heq
    exact hloop
  | inl t =>
    obtain ⟨e1, cur, trail1, _⟩ := t
    obtain ⟨hext1, hwf1, hcur, htr1⟩ := hloop
    subst hcur
    change (do
      let iter ← smallvec.SmallVec.Insts.CoreIterTraitsCollectIntoIteratorClause0_ItemIntoIter.into_iter
        (Kernel.ArrayT8.Insts.SmallvecArray Kernel.nbe.V) trail1
      let (e2, cur1) ← Kernel.nbe.Engine.whnf_walk_loop1 iter e1 cur
      Result.ok (core.result.Result.Ok cur1, e2)) = Result.ok (res, en') at h2
    obtain ⟨iter, hiter, h3⟩ := bind_eq_ok h2
    obtain ⟨⟨e2, cur1⟩, hloop1, h4⟩ := bind_eq_ok h3
    have heq := Result.ok_injective h4; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hrem : iter.remaining = trail1.data.val := by
      simp [smallvec.SmallVec.Insts.CoreIterTraitsCollectIntoIteratorClause0_ItemIntoIter.into_iter] at hiter
      rw [← hiter]
    obtain ⟨hext2, hwf2, hcur1⟩ := engine_whnf_walk_loop1_spec hwf1 (IsVarVal.mono hext1.store hvar)
      (fun x hx => htr1 x (hrem ▸ hx)) hloop1
    exact ⟨hext1.trans hext2, hwf2, fun v' hv' => by cases hv'; exact hcur1⟩

theorem step_whnf_proof {W : EvalWorld} {f : MutualTuple} (ih : CutContract W f) :
    WhnfSpec W (step_whnf f) := by
  intro en v hwf ⟨hv, hcut⟩ res en' h
  unfold step_whnf at h
  rw [engine_view_spec, bind_ok] at h
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  obtain ⟨hv', hv2_eq⟩ := view_val_spec hv2
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases hval : v2 with
  | «Sort» _ | Pi _ _ _ | Lam _ _ _ | LamType _ _ _ =>
    rw [hval] at hb; have hb_eq := Result.ok_injective hb; subst hb_eq
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨.refl en, hwf, fun v' hv' => by cases hv'; rfl⟩
  | Neutral hd sp =>
    rw [hv2_eq, hval] at hcut
    cases hd with
    | Var lvl ty =>
      subst hcut
      rw [hval] at hb; have hb_eq := Result.ok_injective hb; subst hb_eq
      simp only [↓reduceIte] at h
      simp only [lift, bind_ok] at h
      obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
      obtain ⟨hv'', hsl_eq⟩ := vec_index_eq_ok hsl
      simp only [U32.cast_Usize_val_eq] at hv'' hsl_eq
      have hvar : IsVarVal en.s v := ⟨hv, lvl, ty, hv2_eq.trans hval⟩
      split at h
      · rename_i hne
        obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
        obtain ⟨hv3, hs1_eq⟩ := vec_index_eq_ok hs1
        simp only [U32.cast_Usize_val_eq] at hv3 hs1_eq
        have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hwd := hwf.storeInv.whnfDomainInv v.val hv
        dsimp only at hwd
        have hne' : (en.s.vals.val[v.val]'hv).whnf_or_domain ≠ Kernel.nbe.NONE := by
          rw [hsl_eq]; simpa using hne
        have hwd' := hwd hne'; rw [hv2_eq.trans hval] at hwd'
        exact ⟨.refl en, hwf, fun v' hv' => by
          cases hv'; exact UScalar.eq_of_val_eq (by rw [← hs1_eq]; exact hwd' rfl)⟩
      · have hrun_in : ∀ (en1 : Kernel.nbe.Engine) (res1 : core.result.Result Kernel.nbe.V Kernel.nbe.Failure),
            proj_whnf_walk f { en with in_whnf := true } v = Result.ok (res1, en1) →
            EngineExtends en { en1 with in_whnf := false } ∧ EngineWF W { en1 with in_whnf := false } ∧
            (∀ v', res1 = .Ok v' → v' = v) := by
          intro en1 res1 hwalk
          have hext_in : EngineExtends en { en with in_whnf := true } := {
            store := .refl en.s, tEq := rfl, nodesEq := rfl, metaEq := rfl, envEq := rfl,
            localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl, dEq := rfl }
          have hwf_in := hwf.of_ext hext_in.toLoose hwf.storeInv
          obtain ⟨hext1, hwf1, hv1⟩ := ih.whnf_walk { en with in_whnf := true } v hwf_in hvar res1 en1 hwalk
          have hext_out : EngineExtends en1 { en1 with in_whnf := false } := {
            store := .refl en1.s, tEq := rfl, nodesEq := rfl, metaEq := rfl, envEq := rfl,
            localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl, dEq := rfl }
          exact ⟨(hext_in.trans hext1).trans hext_out, hwf1.of_ext hext_out.toLoose hwf1.storeInv, hv1⟩
        split at h
        · exact ih.whnf_walk en v hwf hvar res en' h
        · split at h
          · split at h
            · rw [engine_view_spec, bind_ok] at h
              obtain ⟨v4, hv4, h⟩ := bind_eq_ok h
              obtain ⟨_, hv4_eq⟩ := view_val_spec hv4
              rw [hv2_eq.trans hval] at hv4_eq; subst hv4_eq
              obtain ⟨⟨res1, en1⟩, hwalk, h⟩ := bind_eq_ok h
              have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              exact hrun_in en1 res1 hwalk
            · obtain ⟨⟨res1, en1⟩, hwalk, h⟩ := bind_eq_ok h
              have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              exact hrun_in en1 res1 hwalk
          · obtain ⟨⟨res1, en1⟩, hwalk, h⟩ := bind_eq_ok h
            have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            exact hrun_in en1 res1 hwalk
    | Local _ | Const _ _ _ | Proj _ _ _ => exact hcut.elim
  | _ => rw [hv2_eq, hval] at hcut; exact hcut.elim

/-! ### 13–17. `sort_level`, `source_sort_level`, `head_type`, `value_type`, `lam_domain` -/

theorem step_sort_level_proof {W : EvalWorld} {f : MutualTuple} (ih : CutContract W f) :
    SortLevelSpec W (step_sort_level f) := by
  intro en t hwf hcut res en' h
  unfold step_sort_level at h
  obtain ⟨⟨r0, en1⟩, hwhnf, h1⟩ := bind_eq_ok h
  obtain ⟨hext1, hwf1, hval1⟩ := ih.whnf en t hwf hcut r0 en1 hwhnf
  cases r0 with
  | Err e =>
    have heq := Result.ok_injective h1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨hext1, hwf1, fun _ hc => by cases hc⟩
  | Ok v0 =>
    have hv0 := hval1 v0 rfl; subst hv0
    change (do
      let v ← en1.view
      let v1 ← v.val v0
      match v1 with
      | Kernel.nbe.Val.Sort l => Result.ok (core.result.Result.Ok l, en1)
      | _ => do
        let f ← core.convert.IntoFrom.into Kernel.nbe.Failure.Insts.CoreConvertFromShared0Str (toStr "type expected")
        Result.ok (core.result.Result.Err f, en1)) = Result.ok (res, en') at h1
    rw [engine_view_spec, bind_ok] at h1
    obtain ⟨v1, hv1, h1⟩ := bind_eq_ok h1
    obtain ⟨ht, ht_eq⟩ := view_val_spec hv1
    cases hval : v1 with
    | «Sort» l =>
      rw [hval] at h1
      have heq := Result.ok_injective h1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨hext1, hwf1, fun l' hl' => by cases hl'; exact ⟨ht, ht_eq.trans hval⟩⟩
    | _ =>
      rw [hval] at h1
      obtain ⟨_, _, h1⟩ := bind_eq_ok h1
      have heq := Result.ok_injective h1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨hext1, hwf1, fun _ hc => by cases hc⟩

theorem step_source_sort_level_proof {W : EvalWorld} {f : MutualTuple} (ih : CutContract W f) :
    SourceSortLevelSpec W (step_source_sort_level f) := by
  intro en t env src hwf hcut res en' h
  unfold step_source_sort_level at h
  obtain ⟨⟨r0, en1⟩, hsl, h⟩ := bind_eq_ok h
  obtain ⟨hext1, hwf1, hok1⟩ := ih.sort_level en t hwf hcut r0 en1 hsl
  cases r0 with
  | Ok l =>
    have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨hext1, hwf1, hok1⟩
  | Err fail1 =>
    cases fail1 with
    | Diagnostic _ =>
      have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨hext1, hwf1, fun _ hc => by cases hc⟩
    | Error err1 =>
      obtain ⟨ke, _, h⟩ := bind_eq_ok h
      obtain ⟨b, _, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨f1, _, h⟩ := bind_eq_ok h
        have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨hext1, hwf1, fun _ hc => by cases hc⟩
      · have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨hext1, hwf1, fun _ hc => by cases hc⟩

theorem step_head_type_proof {W : EvalWorld} {f : MutualTuple} (_ih : CutContract W f) :
    HeadTypeSpec W (step_head_type f) := by
  intro en lvl ty hwf res en' h
  unfold step_head_type at h
  have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  exact ⟨.refl en, hwf, rfl⟩

theorem step_value_type_proof {W : EvalWorld} {f : MutualTuple} (ih : CutContract W f) :
    ValueTypeSpec W (step_value_type f) := by
  intro en v lvl ty hwf ⟨hv, hval⟩ res en' h
  unfold step_value_type at h
  rw [engine_view_spec, bind_ok] at h
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  obtain ⟨_, hv2_eq⟩ := view_val_spec hv2
  rw [hval] at hv2_eq; subst hv2_eq
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  dsimp only at hs
  obtain ⟨b, hb, hs⟩ := bind_eq_ok hs
  have hb_eq : b = false := (Result.ok_injective hb).symm; subst hb_eq
  simp only [Bool.false_eq_true, ↓reduceIte] at hs
  obtain ⟨⟨r0, en1⟩, hht, hs⟩ := bind_eq_ok hs
  have hs_eq := Result.ok_injective hs; subst hs_eq
  have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  obtain ⟨hext1, hwf1, hr0⟩ := ih.head_type en lvl ty hwf r0 en1 hht
  exact ⟨hext1, hwf1, fun t ht => by rw [hr0] at ht; exact (core.result.Result.Ok.inj ht).symm⟩

theorem step_lam_domain_proof {W : EvalWorld} {f : MutualTuple} (ih : CutContract W f) :
    LamDomainSpec W (step_lam_domain f) := by
  intro en v hwf ⟨hv, hpi⟩ res en' h
  unfold step_lam_domain at h
  simp only [lift, bind_ok] at h
  obtain ⟨slot, hslot, h⟩ := bind_eq_ok h
  obtain ⟨hv', hsl_eq⟩ := vec_index_eq_ok hslot
  simp only [U32.cast_Usize_val_eq] at hv' hsl_eq
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases hval : (en.s.vals.val[v.val]'hv).val with
  | LamType dv env body =>
    rw [← hsl_eq, hval] at hs
    have hs_eq := Result.ok_injective hs; subst hs_eq
    have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨.refl en, hwf, fun d hd hv1 => by cases hd; rw [hval]⟩
  | Pi dom env body =>
    rw [hval] at hpi
    obtain ⟨k₀, bd, _, hcc₀, hcd, _, _, _⟩ := hpi
    rw [← hsl_eq, hval] at hs
    have hs_eq := Result.ok_injective hs; subst hs_eq
    dsimp only at h
    split at h
    · rename_i hne
      have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hwd := hwf.storeInv.whnfDomainInv v.val hv
      dsimp only at hwd
      have hne' : (en.s.vals.val[v.val]'hv).whnf_or_domain ≠ Kernel.nbe.NONE := by
        rw [hsl_eq]; simpa using hne
      have hwd' := hwd hne'; rw [hval] at hwd'
      refine ⟨.refl en, hwf, fun d hd hv1 => ?_⟩
      cases hd; rw [hval]
      intro k n Γ r σ hcc hden hbr
      rw [← hsl_eq]; exact hwd' (.refl en.s) hcc hden hbr
    · obtain ⟨⟨r0, en1⟩, heval, h⟩ := bind_eq_ok h
      obtain ⟨hext1, hwf1, hok1⟩ := ih.eval en env dom hwf ⟨bd, hcd⟩ ⟨k₀, hcc₀⟩ r0 en1 heval
      cases r0 with
      | Err e =>
        have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨hext1, hwf1, fun _ hc => by cases hc⟩
      | Ok d =>
        obtain ⟨⟨s1, back⟩, him, h⟩ := bind_eq_ok h
        have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        obtain ⟨hidx, hs1_eq, hback⟩ := vec_index_mut_eq_ok him
        simp only [U32.cast_Usize_val_eq] at hidx hs1_eq hback
        have hval1 : (en1.s.vals.val[v.val]'hidx).val = .Pi dom env body :=
          (hext1.store.valsSame v.val hv).trans hval
        have hnew_val : ({ s1 with whnf_or_domain := d }).val = (en1.s.vals.val[v.val]'hidx).val := by simp [hs1_eq]
        have hwd_new : ∀ {s'' : Kernel.nbe.Store}, StoreExtends en1.s s'' →
            ∀ {k n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n}
              {r : Expr W.ζ W.ps.length k} {σ : Subst W.ζ W.ps.length k n},
              ConsChainEnv s''.envs.val env k → CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup dom r →
              EnvBoundRep W s'' Γ env k dom σ → RepR W s'' Γ d (r.subst σ) := by
          intro s'' hext'' k n Γ r σ hcc hden hbr
          have henb := hwf.storeInv.valEnvsInBounds v.val hv; rw [hval] at henb
          have hcc_en := consChainEnv_restrict hwf.storeInv (hext1.store.trans hext'') henb hcc
          have hbr_en : EnvBoundRep W en.s Γ env k dom σ := fun i hli => by
            obtain ⟨⟨u, hgu, hne⟩, hrep⟩ := hbr i hli
            obtain ⟨hgu', _⟩ := envChainGet_restrict hwf.storeInv (hext1.store.trans hext'') henb hgu
            refine ⟨⟨u, hgu', hne⟩, fun u' hgu'' => ?_⟩
            have hgu_s'' := hgu''.mono (hext1.store.trans hext'')
            exact RepR.restrict hwf.storeInv (hext1.store.trans hext'')
              (envNodesInv_get hwf.storeInv hcc_en hgu'' (by
                have hu_eq : u' = u := EnvChainGet.functional hgu_s'' hgu
                exact hu_eq ▸ hne))
              (hrep u' hgu_s'')
          exact RepR.mono hext'' ((hok1 d rfl).1 hcc_en hden hbr_en)
        have hsext_pre : StoreExtends en1.s { en1.s with vals := back { s1 with whnf_or_domain := d } } := {
          valsLen := by rw [hback { s1 with whnf_or_domain := d }, List.length_set],
          valsSame := fun j hj => by
            simp only [hback { s1 with whnf_or_domain := d }]
            by_cases hje : j = v.val
            · subst hje; rw [List.getElem_set_self]; exact hnew_val
            · rw [List.getElem_set_ne (Ne.symm hje)],
          envsLen := Nat.le_refl _, envsSame := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, uLevelsExt := fun _ _ h => h }
        obtain ⟨hsext2, hsinv2⟩ := hwf1.storeInv.set_slot_meta hidx (hback { s1 with whnf_or_domain := d }) hnew_val
          (fun _ => by rw [hnew_val, hval1] at hsext_pre ⊢; exact fun {_} hext'' => hwd_new (hsext_pre.trans hext''))
          (by rw [hnew_val, hval1]; trivial)
        have hext2 : EngineExtends en1 { en1 with s := { en1.s with vals := back { s1 with whnf_or_domain := d } } } := {
          store := hsext2, tEq := rfl, nodesEq := rfl, metaEq := rfl, envEq := rfl,
          localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl, dEq := rfl }
        refine ⟨hext1.trans hext2, hwf1.of_ext hext2.toLoose hsinv2, fun d' hd' hv1 => ?_⟩
        cases hd'
        have hval2 : ({ en1 with s := { en1.s with vals := back { s1 with whnf_or_domain := d } } }.s.vals.val[v.val]'hv1).val = .Pi dom env body :=
          (hsext2.valsSame v.val hidx).trans hval1
        rw [hval2]
        exact fun {_ _ _ _ _} hcc hden hbr => hwd_new hsext2 hcc hden hbr
  | _ => rw [hval] at hpi; exact hpi.elim

/-! ### 18. `instantiate` -/

theorem step_instantiate_proof {W : EvalWorld} {f : MutualTuple} (ih : CutContract W f) :
    InstantiateSpec W (step_instantiate f) := by
  intro en p a hwf ⟨hp, hpi⟩ ha res en' h
  unfold step_instantiate at h
  rw [engine_view_spec, bind_ok] at h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨_, hv1_eq⟩ := view_val_spec hv1
  have ha_lt_en : a.val < en.s.vals.val.length := by
    rcases ha with ⟨rfl, _⟩ | ⟨ha_lt, _, _, _, _⟩
    · unfold Kernel.nbe.UNUSED; exact hwf.storeInv.unusedZero.1
    · exact ha_lt
  cases hval : (en.s.vals.val[p.val]'hp).val with
  | Pi dom env body =>
    rw [hval] at hpi hv1_eq; subst hv1_eq
    obtain ⟨k₀, bd, hk₀, hcc₀, _, hcb, _, _⟩ := hpi
    obtain ⟨key, hkey, h⟩ := bind_eq_ok h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    cases o with
    | some v2 =>
      have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      refine ⟨.refl en, hwf, fun val hval0 hp' => ?_⟩
      cases hval0; rw [hval]
      exact fun hcc hden h1 h2 h3 =>
        lossy_get_spec hwf.storeInv.instsInv ho p a hkey (.refl en.s) hp hval hcc hden h1 h2 h3
    | none =>
      obtain ⟨⟨env2, en1⟩, hext_e, h⟩ := bind_eq_ok h
      obtain ⟨hext1, hwf1, hcc2, hget0, hgetS, _⟩ := engine_extend_spec hwf hk₀ hcc₀ ha_lt_en hext_e
      obtain ⟨⟨r0, en2⟩, heval, h⟩ := bind_eq_ok h
      obtain ⟨hext2, hwf2, hok2⟩ := ih.eval en1 env2 body hwf1 ⟨bd, (by have hm : engineMetas en1 = engineMetas en := (by unfold engineMetas; rw [hext1.toLoose.metaEq, hext1.toLoose.tEq]); rw [hm]; exact hcb)⟩ ⟨k₀ + 1, hcc2⟩ r0 en2 heval
      cases r0 with
      | Err e =>
        have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨hext1.trans hext2, hwf2, fun _ hc => by cases hc⟩
      | Ok val =>
        obtain ⟨l', hl', h⟩ := bind_eq_ok h
        have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hpost : ∀ {s'' : Kernel.nbe.Store}, StoreExtends en2.s s'' →
            ∀ {k n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n}
              {b : Expr W.ζ W.ps.length (k + 1)}
              {σ : Subst W.ζ W.ps.length k n} {arg : Expr W.ζ W.ps.length n},
              ConsChainEnv s''.envs.val env k →
              CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup body b →
              (∀ i : Fin k, LooseIn W.nodes body (k - 1 - i.val + 1) →
                ∃ w, EnvChainGet s''.envs.val env (k - 1 - i.val) w ∧ w ≠ Kernel.nbe.UNUSED) →
              (∀ i : Fin k, LooseIn W.nodes body (k - 1 - i.val + 1) →
                ∀ w, EnvChainGet s''.envs.val env (k - 1 - i.val) w → RepR W s'' Γ w (σ i)) →
              (LooseIn W.nodes body 0 → a ≠ Kernel.nbe.UNUSED ∧ RepR W s'' Γ a arg) →
              RepR W s'' Γ val ((b.subst σ.lift).inst arg) := by
          intro s'' hext'' k n Γ b σ arg hcc hden h1 h2 h3
          have henb := hwf.storeInv.valEnvsInBounds p.val hp; rw [hval] at henb
          have hcc_en := consChainEnv_restrict hwf.storeInv ((hext1.store.trans hext2.store).trans hext'') henb hcc
          have hk_eq : k = k₀ := consChainEnv_len_eq hcc_en hcc₀
          subst hk_eq
          let σ' : Subst W.ζ W.ps.length (k + 1) n := σ.extend arg
          have hsub_eq : (b.subst σ.lift).inst arg = b.subst σ' := by
            unfold Expr.inst
            rw [Expr.subst_subst]; congr 1; funext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [Subst.comp, Subst.lift, Subst.extend, Subst.id, σ']
            · simp only [Subst.comp, Subst.lift_castSucc, Subst.extend_castSucc, σ', Expr.wk, Expr.wkFrom]
              have hvar : (Subst.id.extend arg).precomp (Ren.wkFrom n) = Subst.id := funext fun v => by
                simp [Subst.precomp, Ren.wkFrom, v.isLt, Subst.extend, Subst.id]
              rw [Expr.rename_subst, hvar, Expr.subst_id]
          rw [hsub_eq]
          have hbr : EnvBoundRep W en1.s Γ env2 (k + 1) body σ' := by
            intro i
            refine Fin.lastCases (fun hli => ?_) (fun j hli => ?_) i
            · have h0 : k + 1 - 1 - (Fin.last k).val = 0 := by simp
              rw [h0] at hli ⊢
              obtain ⟨hne_a, hrep_a⟩ := h3 hli
              refine ⟨⟨a, hget0, hne_a⟩, fun u hgu => ?_⟩
              rw [EnvChainGet.functional hgu hget0]
              simp only [σ', Subst.extend_last]
              exact RepR.restrict hwf1.storeInv (hext2.store.trans hext'')
                (Nat.lt_of_lt_of_le ha_lt_en hext1.store.valsLen) hrep_a
            · have hidx : k + 1 - 1 - j.castSucc.val = (k - 1 - j.val) + 1 := by
                have := j.isLt; simp only [Fin.val_castSucc]; omega
              rw [hidx] at hli ⊢
              obtain ⟨w, hgw, hne_w⟩ := h1 j hli
              obtain ⟨hgw_en, _⟩ := envChainGet_restrict hwf.storeInv ((hext1.store.trans hext2.store).trans hext'') henb hgw
              refine ⟨⟨w, hgetS _ w hgw_en, hne_w⟩, fun u hgu => ?_⟩
              rw [EnvChainGet.functional hgu (hgetS _ w hgw_en)]
              simp only [σ', Subst.extend_castSucc]
              exact RepR.restrict hwf1.storeInv (hext2.store.trans hext'')
                (Nat.lt_of_lt_of_le (envNodesInv_get hwf.storeInv hcc_en hgw_en hne_w) hext1.store.valsLen)
                (h2 j hli w hgw)
          exact RepR.mono hext'' ((hok2 val rfl).1 hcc2 hden hbr)
        obtain ⟨hinsts', hep_eq⟩ := lossy_insert_spec hwf2.storeInv.instsInv hwf2.storeInv.instsEpoch (fun p' a' hpk' {_} hext'' _ _ _ _ _ _ _ _ _ hp' hval' hcc hden h1 h2 h3 => by
          have hkw1 := table_words_pack p a hkey
          have hkw2 := table_words_pack p' a' hpk'
          have heq_arr := Result.ok_injective (hkw2.symm.trans hkw1)
          have hlt := congrArg (fun x : Std.Array U32 2#usize => x.val) heq_arr
          have hp_eq : p' = p := (List.cons.inj hlt).1
          have ha_eq : a' = a := (List.cons.inj (List.cons.inj hlt).2).1
          cases hp_eq; cases ha_eq
          have hv2 := ((hext1.store.trans hext2.store).trans hext'').valsSame p.val hp
          rw [hv2, hval] at hval'; cases hval'
          exact hpost hext'' hcc hden h1 h2 h3) hl'
        obtain ⟨hsext3, hsinv3⟩ := hwf2.storeInv.of_same_vecs (s' := { en2.s with insts := l' })
          rfl rfl rfl (hep_eq ▸ hwf2.storeInv.instsEpoch) hwf2.storeInv.propVal hwf2.storeInv.sortsInv
          hwf2.storeInv.varsInv hwf2.storeInv.importedInv hwf2.storeInv.constsInv
          hwf2.storeInv.evalInv hwf2.storeInv.inferInv hinsts'
          hwf2.storeInv.equalInv hwf2.storeInv.levelEqsInv hwf2.storeInv.extendedInv
        have hext3 : EngineExtends en2 { en2 with s := { en2.s with insts := l' } } := {
          store := hsext3, tEq := rfl, nodesEq := rfl, metaEq := rfl, envEq := rfl,
          localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl, dEq := rfl }
        refine ⟨(hext1.trans hext2).trans hext3, hwf2.of_ext hext3.toLoose hsinv3, fun val' hval' hp' => ?_⟩
        cases hval'
        have hval_fin : ({ en2 with s := { en2.s with insts := l' } }.s.vals.val[p.val]'hp').val = .Pi dom env body :=
          (((hext1.store.trans hext2.store).trans hsext3).valsSame p.val hp).trans hval
        rw [hval_fin]
        exact fun {_ _ _ _ _ _} hcc hden h1 h2 h3 => hpost hsext3 hcc hden h1 h2 h3
  | LamType dv env body =>
    rw [hval] at hpi hv1_eq; subst hv1_eq
    obtain ⟨k₀, bd, hk₀, hcc₀, hdv, hcb, hnol⟩ := hpi
    obtain ⟨⟨env2, en1⟩, hext_e, h⟩ := bind_eq_ok h
    obtain ⟨hext1, hwf1, hcc2, hget0, hgetS, _⟩ := engine_extend_spec hwf (by omega) hcc₀ ha_lt_en hext_e
    have hvar_pre : ∀ i u, LooseIn W.nodes body i → EnvChainGet en1.s.envs.val env2 i u →
        ∃ (hu : u.val < en1.s.vals.val.length) (lvl : U32) (dv' : Kernel.nbe.V),
          (en1.s.vals.val[u.val]'hu).val = .Neutral (.Var lvl dv') 0#u32 ∧ IsCutWhnfVal en1.s dv' := by
      intro i u hli hgu
      cases i with
      | succ j => exact (hnol j hli).elim
      | zero =>
        rw [EnvChainGet.functional hgu hget0]
        rcases ha with ⟨_, hno0⟩ | ⟨ha0, lvl, dv', ha_val, hdv'⟩
        · have := hno0 hp; rw [hval] at this; exact (this hli).elim
        · exact ⟨Nat.lt_of_lt_of_le ha0 hext1.store.valsLen, lvl, dv',
            (hext1.store.valsSame a.val ha0).trans ha_val, hdv'.mono hext1.store⟩
    have hinf := ih.infer en1 false env2 body hwf1 ⟨k₀ + 1, bd, by omega, hcc2, (by have hm : engineMetas en1 = engineMetas en := (by unfold engineMetas; rw [hext1.toLoose.metaEq, hext1.toLoose.tEq]); rw [hm]; exact hcb)⟩ hvar_pre res en' h
    obtain ⟨hext2, hwf2, hok2⟩ := hinf
    refine ⟨hext1.trans hext2, hwf2, fun val hval0 hp' => ?_⟩
    have hval_fin : (en'.s.vals.val[p.val]'hp').val = .LamType dv env body :=
      ((hext1.store.trans hext2.store).valsSame p.val hp).trans hval
    rw [hval_fin]
    obtain ⟨htyp, hsort, hpi_s, _, hbd0, _⟩ := hok2 val hval0
    refine ⟨?_, ?_, hsort, hpi_s⟩
    · intro k n Γ D b B σ hd_eq hΓD hcc hden h1 h2 h3 h4 htyB
      have henb := hwf.storeInv.valEnvsInBounds p.val hp; rw [hval] at henb
      have hcc_en := consChainEnv_restrict hwf.storeInv (hext1.store.trans hext2.store) henb hcc
      have hk_eq : k = k₀ := consChainEnv_len_eq hcc_en hcc₀
      subst hk_eq
      have hbr : EnvBoundRep W en1.s (Γ.snoc D) env2 (k + 1) body σ.lift := by
        intro i
        refine Fin.lastCases (fun hli => ?_) (fun j hli => ?_) i
        · have h0 : k + 1 - 1 - (Fin.last k).val = 0 := by simp
          rw [h0] at hli ⊢
          obtain ⟨ha_lt', lvl, ha_val', hlvl_eq, hrep_dv⟩ := h4 hli
          have hne_a : a ≠ Kernel.nbe.UNUSED := ne_unused_of_val_var hwf2.storeInv ha_lt' ha_val'
          refine ⟨⟨a, hget0, hne_a⟩, fun u hgu => ?_⟩
          rw [EnvChainGet.functional hgu hget0]
          simp only [Subst.lift_last]
          have ha_lt1 : a.val < en1.s.vals.val.length := Nat.lt_of_lt_of_le ha_lt_en hext1.store.valsLen
          have ha_val1 : (en1.s.vals.val[a.val]'ha_lt1).val = .Neutral (.Var lvl dv) 0#u32 := by
            have := hext2.store.valsSame a.val ha_lt1; rw [this] at ha_val'; exact ha_val'
          have hfn : Fin.last n = (⟨lvl.val, by omega⟩ : Var (n + 1)) := Fin.ext hlvl_eq.symm
          rw [hfn]
          refine .var ha_lt1 (by omega) ha_val1 ?_
          rw [← hfn, Ctx.get_last]
          exact RepR.wk D (RepR.restrict hwf1.storeInv hext2.store
            (Nat.lt_of_lt_of_le hdv.1 hext1.store.valsLen) hrep_dv)
        · have hidx : k + 1 - 1 - j.castSucc.val = (k - 1 - j.val) + 1 := by
            have := j.isLt; simp only [Fin.val_castSucc]; omega
          rw [hidx] at hli ⊢
          obtain ⟨w, hgw, hne_w⟩ := h1 j hli
          obtain ⟨hgw_en, _⟩ := envChainGet_restrict hwf.storeInv (hext1.store.trans hext2.store) henb hgw
          refine ⟨⟨w, hgetS _ w hgw_en, hne_w⟩, fun u hgu => ?_⟩
          rw [EnvChainGet.functional hgu (hgetS _ w hgw_en)]
          rw [Subst.lift_castSucc]
          exact RepR.wk D (RepR.restrict hwf1.storeInv hext2.store
            (Nat.lt_of_lt_of_le (envNodesInv_get hwf.storeInv hcc_en hgw_en hne_w) hext1.store.valsLen)
            (h2 j hli w hgw))
      have hbt : EnvBoundTyped W en1.s (Γ.snoc D) env2 (k + 1) body σ.lift := by
        intro i
        refine Fin.lastCases (fun hli u hgu => ?_) (fun j hli u hgu => ?_) i
        · have h0 : k + 1 - 1 - (Fin.last k).val = 0 := by simp
          rw [h0] at hli hgu
          rw [EnvChainGet.functional hgu hget0]
          obtain ⟨ha_lt', lvl, ha_val', hlvl_eq, hrep_dv⟩ := h4 hli
          have hne_a : a ≠ Kernel.nbe.UNUSED := ne_unused_of_val_var hwf2.storeInv ha_lt' ha_val'
          have ha_lt1 : a.val < en1.s.vals.val.length := Nat.lt_of_lt_of_le ha_lt_en hext1.store.valsLen
          have ha_val1 : (en1.s.vals.val[a.val]'ha_lt1).val = .Neutral (.Var lvl dv) 0#u32 := by
            have := hext2.store.valsSame a.val ha_lt1; rw [this] at ha_val'; exact ha_val'
          refine ⟨ha_lt1, lvl, dv, by omega, ha_val1, by rw [Subst.lift_last]; congr 1; exact Fin.ext hlvl_eq.symm, ?_⟩
          have hget_last : Ctx.get ⟨lvl.val, by omega⟩ (Γ.snoc D) = D.wk := by
            have : (⟨lvl.val, by omega⟩ : Var (n + 1)) = Fin.last n := by ext; exact hlvl_eq
            rw [this]; exact Ctx.get_last Γ D
          rw [hget_last]
          exact RepR.wk D (RepR.restrict hwf1.storeInv hext2.store
            (Nat.lt_of_lt_of_le hdv.1 hext1.store.valsLen) hrep_dv)
        · have hidx : k + 1 - 1 - j.castSucc.val = (k - 1 - j.val) + 1 := by
            have := j.isLt; simp only [Fin.val_castSucc]; omega
          rw [hidx] at hli hgu
          obtain ⟨w, hgw, hne_w⟩ := h1 j hli
          obtain ⟨hgw_en, _⟩ := envChainGet_restrict hwf.storeInv (hext1.store.trans hext2.store) henb hgw
          rw [EnvChainGet.functional hgu (hgetS _ w hgw_en)]
          obtain ⟨hw', lvl, ty, hlvl, hw_val', hσj, hrep_ty⟩ := h3 j hli w hgw
          have hw_lt1 : w.val < en1.s.vals.val.length :=
            Nat.lt_of_lt_of_le (envNodesInv_get hwf.storeInv hcc_en hgw_en hne_w) hext1.store.valsLen
          have hw_val1 : (en1.s.vals.val[w.val]'hw_lt1).val = .Neutral (.Var lvl ty) 0#u32 := by
            have := hext2.store.valsSame w.val hw_lt1; rw [this] at hw_val'; exact hw_val'
          have hty_lt1 : ty.val < en1.s.vals.val.length := by
            have ha := hwf1.storeInv.acyclic w.val hw_lt1; rw [hw_val1] at ha; dsimp only at ha; omega
          refine ⟨hw_lt1, lvl, ty, by omega, hw_val1, ?_, ?_⟩
          · rw [Subst.lift_castSucc, hσj]; simp [Expr.wk, hlvl]
          · have hget_cs : Ctx.get ⟨lvl.val, by omega⟩ (Γ.snoc D) = (Ctx.get ⟨lvl.val, hlvl⟩ Γ).wk := Ctx.get_castSucc Γ D ⟨lvl.val, hlvl⟩
            rw [hget_cs]
            exact RepR.wk D (RepR.restrict hwf1.storeInv hext2.store hty_lt1 hrep_ty)
      exact (htyp (by rw [hext1.dEq]; exact hd_eq) hΓD hcc2 hden hbr hbt).2 ⟨B, htyB⟩
    · intro hbd ⟨ha_lt', lvl, ha_val'⟩
      have hne_a : a ≠ Kernel.nbe.UNUSED := ne_unused_of_val_var hwf2.storeInv ha_lt' ha_val'
      have ha_lt1 : a.val < en1.s.vals.val.length := Nat.lt_of_lt_of_le ha_lt_en hext1.store.valsLen
      have ha_val1 : (en1.s.vals.val[a.val]'ha_lt1).val = .Neutral (.Var lvl dv) 0#u32 := by
        have := hext2.store.valsSame a.val ha_lt1; rw [this] at ha_val'; exact ha_val'
      exact hbd0 hbd a hget0 ha_lt1 lvl dv ha_val1
  | _ => rw [hval] at hpi; exact hpi.elim

end Probe
