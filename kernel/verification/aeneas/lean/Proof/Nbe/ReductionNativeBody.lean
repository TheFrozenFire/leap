import Proof.Nbe.ReductionNativeOps
import Proof.Nbe.ReductionClosedMemo
import Proof.Nbe.ReductionK

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option backward.split false
set_option maxHeartbeats 500000

/-- The name reader identifies the world's native operation. -/
theorem StructuralWorldMatches.nativeOpRead {W names en n s op} (hw : StructuralWorldMatches W names en)
    (hn : nbe.View.name ⟨en.t, en.s, en.nodes, en.meta, en.env, en.locals.deref, en.known⟩ n = ok s)
    (ho : nbe.nat_op s = ok (some op)) : W.natOp n = some op := by
  unfold nbe.View.name at hn
  simp only [lift, bind_ok] at hn
  obtain ⟨str, hs, hn⟩ := bind_eq_ok hn
  cases Result.ok_injective hn
  have hr := Terms.node_index hs hw.installer.choose_spec.lookup.displayStorage
  rw [U32.cast_Usize_val_eq] at hr
  exact Result.ok_injective ((hw.natOp n str hr).symm.trans ho)


/-- A successful known-constant reader checks existence in the declaration world. -/
theorem StructuralWorldMatches.knownRead {W names en k what n} (hw : StructuralWorldMatches W names en)
    (h : nbe.View.impl.known ⟨en.t, en.s, en.nodes, en.meta, en.env, en.locals.deref, en.known⟩ k what = ok (.Ok n)) :
    W.Known k n := by
  unfold nbe.View.impl.known at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  cases r with
  | Err err =>
    dsimp! at h
    obtain ⟨e, he, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
  | Ok val =>
    have hk : k = some val := by
      cases k with
      | none =>
        simp only [core.option.Option.ok_or_else] at hr
        obtain ⟨e, he, hr⟩ := bind_eq_ok hr
        cases Result.ok_injective hr
      | some v =>
        simp only [core.option.Option.ok_or_else] at hr
        cases Result.ok_injective hr
        rfl
    dsimp! at h
    obtain ⟨decl, hd, h⟩ := bind_eq_ok h
    cases decl with
    | Err err => dsimp! at h; cases Result.ok_injective h
    | Ok decl =>
      dsimp! at h
      cases Result.ok_injective h
      obtain ⟨di, hdi, hread⟩ := hw.declRead hd
      exact ⟨hk, by rw [hdi]; rfl⟩


/-- The native arithmetic body preserves its authorization memo and computes the represented operation. -/
theorem native_arithmetic_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hnat : NeedsBR.NatSpec W names) (hnamed : NeedsBR.NamedEmptySpec W names)
    (hshift : NeedsBR.ShiftRightSpec) :
    Contract.native_arithmetic W names (Proof.Core.body fs) := by
  intro self n levels sp out h G Δ v us cls es hinv hcls hv hr hb hu
  subst cls
  have empty : ∀ {G' Δ' en}, GhostExtends G G' (Rd.ofEngine names self) → FrameGrows Δ Δ' →
      Inv W G' Δ' names en → EngineExtends G G' (Rd.ofEngine names self) (Rd.ofEngine names en) →
      ∀ res, (∀ r, res = .Ok (some r) → False) → EnginePost W names G Δ self (res, en)
        (fun d g R opt => ∀ r, opt = some r → ValOut (CVal.neutral (.const n us .Definition) es).Below
          (G.handles.val v) (fun d' b => Derives W d' (.step (.neutral (.const n us .Definition) es) b)) d g R r) := by
    intro G' Δ' en hg hfg hi hx res hn
    exact ⟨G', Δ', hg, hfg, hi, hx, fun opt ho r hr => False.elim (hn r (by cases ho; cases hr; rfl))⟩
  obtain ⟨_, _, heq, hh, hsp⟩ := reads_neutral hv hr
  obtain ⟨rfl, rfl⟩ := CVal.neutral.inj heq
  dsimp only [Proof.Core.native_arithmetic, Proof.Core.body] at h
  obtain ⟨view, hview, h⟩ := bind_eq_ok h
  cases Result.ok_injective hview
  obtain ⟨len, hlen, h⟩ := bind_eq_ok h
  split at h
  · cases Result.ok_injective h
    exact empty (GhostExtends.refl G _) (FrameGrows.refl Δ) hinv (EngineExtends.refl _) _ (by simp)
  · rename_i htwo
    have htwo : len = 2#u32 := UScalar.eq_of_val_eq (by simpa using htwo)
    obtain ⟨bp, hp, h⟩ := bind_eq_ok h
    split at h
    · cases Result.ok_injective h
      exact empty (GhostExtends.refl G _) (FrameGrows.refl Δ) hinv (EngineExtends.refl _) _ (by simp)
    · obtain ⟨str, hname, h⟩ := bind_eq_ok h
      obtain ⟨op, hop, h⟩ := bind_eq_ok h
      cases op with
      | none =>
        dsimp! at h
        cases Result.ok_injective h
        exact empty (GhostExtends.refl G _) (FrameGrows.refl Δ) hinv (EngineExtends.refl _) _ (by simp)
      | some op =>
        dsimp! at h
        have hopW := hinv.world.nativeOpRead hname hop
        obtain ⟨cached, hcached, h⟩ := bind_eq_ok h
        rw [Terms.map_get_lookup Terms.u32_eq_spec] at hcached
        cases Result.ok_injective hcached
        obtain ⟨⟨memo, auth⟩, hmemo, h⟩ := bind_eq_ok h
        have hinv0 : Inv W G Δ names { self with s := { self.s with native := memo } } ∧
            (auth = true → W.authorized n) := by
          cases hc : self.s.native.contents.lookup n with
          | some yes =>
            simp only [hc] at hmemo
            cases Result.ok_injective hmemo
            exact ⟨hinv, fun ht => hinv.cache.native n (ht ▸ hc)⟩
          | none =>
            simp only [hc] at hmemo
            obtain ⟨yes, hyes, hmemo⟩ := bind_eq_ok hmemo
            obtain ⟨⟨old, memo'⟩, hi, hmemo⟩ := bind_eq_ok hmemo
            cases Result.ok_injective hmemo
            exact ⟨hinv.setNative hi (fun ht => hinv.world.authorized n (ht ▸ hyes)),
              fun ht => hinv.world.authorized n (ht ▸ hyes)⟩
        obtain ⟨hinv0, hauth⟩ := hinv0
        have hx0 := (StoreExtends.setNative (Rd.ofEngine names self) memo).issued (G := G) (G' := G)
        dsimp! at h
        split at h
        · rename_i hyes
          have hauth := hauth hyes
          obtain ⟨view0, hv0, h⟩ := bind_eq_ok h
          cases Result.ok_injective hv0
          obtain ⟨args, hargs, h⟩ := bind_eq_ok h
          have hso := (hinv0.handles.slotVal (hx0.vals v _ hv)).2.1
          obtain ⟨codes, hes, hai⟩ := args_in_spec (key := (CVal.neutral (.const n us .Definition) es).Below) hinv0.handles (hsp.mono hx0) hso
            (fun k hk => hk.2) hargs
          have hlength : codes.length = 2 := by
            have hl := spine_len_spec hinv.store.spines hsp hlen
            rw [htwo, hes] at hl
            simpa [appElims] using hl.symm
          obtain ⟨a, b, rfl⟩ : ∃ a b, codes = [a, b] := by
            cases codes with
            | nil => simp at hlength
            | cons a codes =>
              cases codes with
              | nil => simp at hlength
              | cons b codes =>
                have : codes = [] := List.eq_nil_of_length_eq_zero (by simpa using hlength)
                exact ⟨a, b, by rw [this]⟩
          obtain ⟨av, tail, ha, ht, hlist⟩ := List.forall₂_cons_right_iff.mp hai
          obtain ⟨bv, tail', hb', ht', htlist⟩ := List.forall₂_cons_right_iff.mp ht
          have hnil : tail' = [] := List.forall₂_nil_right_iff.mp ht'
          have hlist : args.data.val = [av, bv] := by rw [hlist, htlist, hnil]
          have ha : ReadsVal ⟨names, { self.s with native := memo }, self.env⟩ av a ∧ ScopedBy (CVal.neutral (.const n us .Definition) es).Below a ∧
              (G.handles.val av).Refines (G.handles.val v) := ha
          have hb' : ReadsVal ⟨names, { self.s with native := memo }, self.env⟩ bv b ∧ ScopedBy (CVal.neutral (.const n us .Definition) es).Below b ∧
              (G.handles.val bv).Refines (G.handles.val v) := hb'
          obtain ⟨choice, hchoice, h⟩ := bind_eq_ok h
          have hchoiceFrame : match choice with
              | .inl ready => ∃ closed, ready = {self with s := {self.s with native := memo, closed}}
              | .inr p => ∃ closed, p = (.Ok none, {self with s := {self.s with native := memo, closed}}) := by
            split at hchoice
            · cases Result.ok_injective hchoice
              exact ⟨_, rfl⟩
            · obtain ⟨arg, harg, hchoice⟩ := bind_eq_ok hchoice
              obtain ⟨⟨isclosed, enClosed⟩, hclosed, hchoice⟩ := bind_eq_ok hchoice
              obtain ⟨closed1, rfl⟩ := closed_frame hclosed
              dsimp! at hchoice
              split at hchoice
              · obtain ⟨arg, harg, hchoice⟩ := bind_eq_ok hchoice
                obtain ⟨⟨isclosed2, enClosed2⟩, hclosed2, hchoice⟩ := bind_eq_ok hchoice
                obtain ⟨closed2, rfl⟩ := closed_frame hclosed2
                dsimp! at hchoice
                split at hchoice
                all_goals cases Result.ok_injective hchoice; exact ⟨_, rfl⟩
              · cases Result.ok_injective hchoice
                exact ⟨_, rfl⟩
          cases choice with
          | inr p =>
            obtain ⟨closed, rfl⟩ := hchoiceFrame
            dsimp! at h
            cases Result.ok_injective h
            exact empty (.refl _ _) (.refl _) (hinv0.setClosed closed)
              (hx0.trans (StoreExtends.setClosed _ closed).issued) _ (by simp)
          | inl ready =>
            obtain ⟨closed, rfl⟩ := hchoiceFrame
            have hxClosed := StoreExtends.setClosed (Rd.ofEngine names {self with s := {self.s with native := memo}}) closed
            have hinv0 := hinv0.setClosed closed
            have hx0 := hx0.trans hxClosed.issued
            have ha := And.intro (ha.1.mono hxClosed) ha.2
            have hb' := And.intro (hb'.1.mono hxClosed) hb'.2
            dsimp! at h
            simp only [smallvec.SmallVec.Insts.CoreOpsIndexIndex.index,
              Slice.index_usize, Slice.getElem?_Usize_eq, show args.data.slice.val = [av, bv] from hlist,
              show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
              List.getElem?_cons_zero, List.getElem?_cons_succ, bind_ok] at h
            obtain ⟨⟨ra, en1⟩, hna, h⟩ := bind_eq_ok h
            obtain ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, hq1⟩ :=
              ih.as_nat _ av _ hna G Δ a hinv0 ha.1 (ha.2.1 _ hb) (ha.2.2 _ hu)
            have hg1orig := (GhostExtends.refl G (Rd.ofEngine names self)).trans hg1 hx0
            cases ra with
            | Err err =>
              dsimp! at h
              cases Result.ok_injective h
              exact empty hg1orig hfg1 hinv1 (hx0.trans hx1) _ (by simp)
            | Ok oa =>
              cases oa with
              | none =>
                dsimp! at h
                cases Result.ok_injective h
                exact empty hg1orig hfg1 hinv1 (hx0.trans hx1) _ (by simp)
              | some na =>
                obtain ⟨ka, hka, hatA⟩ := hq1 _ rfl na rfl
                have hka : ka = na.val := hka
                subst ka
                dsimp! at h
                obtain ⟨⟨rb, en2⟩, hnb, h⟩ := bind_eq_ok h
                obtain ⟨G2, Δ2, hg2, hfg2, hinv2, hx2, hq2⟩ :=
                  ih.as_nat en1 bv _ hnb G1 Δ1 b hinv1 (hb'.1.mono hx1)
                    (hfg1.depth ▸ hb'.2.1 _ hb)
                    (by unfold Ghost.UsableVal; rw [hg1.val_read hb'.1]; exact hfg1.usable (hb'.2.2 _ hu))
                have hg12 := hg1orig.trans hg2 (hx0.trans hx1)
                have hx12 := hx0.trans (hx1.trans hx2)
                have hfg12 := hfg1.trans hfg2
                cases rb with
                | Err err =>
                  dsimp! at h
                  cases Result.ok_injective h
                  exact empty hg12 hfg12 hinv2 hx12 _ (by simp)
                | Ok ob =>
                  cases ob with
                  | none =>
                    dsimp! at h
                    cases Result.ok_injective h
                    exact empty hg12 hfg12 hinv2 hx12 _ (by simp)
                  | some nb =>
                    obtain ⟨kb, hkb, hatB⟩ := hq2 _ rfl nb rfl
                    have hkb : kb = nb.val := hkb
                    subst kb
                    dsimp! at h
                    have hatA := ((hatA.restrict ha.2.2).grow hg2.locals).frameGrows hfg2
                    have hatB := hatB.restrict (by rw [hg1.val_read hb'.1]; exact hb'.2.2)
                    have finishNat : ∀ result val en3, nbe.Engine.nat en2 result = ok (val, en3) →
                        NativeResult W op na.val nb.val (.nat result.val) →
                        EnginePost W names G Δ self (.Ok (some val), en3)
                          (fun d g R opt => ∀ r, opt = some r → ValOut (CVal.neutral (.const n us .Definition) es).Below
                            (G.handles.val v) (fun d' b => Derives W d' (.step (.neutral (.const n us .Definition) es) b)) d g R r) := by
                      intro result val en3 he hn
                      obtain ⟨G3, Δ3, hg3, hfg3, hinv3, hx3, hq3⟩ := hnat en2 result _ he G2 Δ2 hinv2
                      obtain ⟨C, hC, hscC, huC, hatC⟩ := hq3 val rfl
                      have heq := hatC.here hinv3.current trivial
                      subst C
                      have hatA := (hatA.grow hg3.locals).frameGrows hfg3
                      have hatB := (hatB.grow hg3.locals).frameGrows hfg3
                      exact ⟨G3, Δ3, hg12.trans hg3 hx12, hfg12.trans hfg3, hinv3, hx12.trans hx3,
                        fun opt ho r hr => by cases ho; cases hr; exact
                          ⟨.nat result.val, hC, fun k _ => hscC k trivial,
                            huC.trans (LocalOrigin.Refines.independent _),
                            fun d hc ho hp hs => hes ▸ Derives.stepNative ⟨(hinv.store.classes v n levels .Definition sp hv |>.resolve_right (by intro h; cases h)).symm, by intro h; cases h⟩
                              hopW hauth (hatA d hc ho hp hs) (hatB d hc ho hp hs) hn⟩⟩
                    have finishNamed : ∀ k val en3, nbe.Engine.named en2 k (Slice.from [] (by simp)) = ok (val, en3) →
                        (∃ nm, Spec.CNameReads en2.env k nm) → (∀ C, W.Named k [] C → NativeResult W op na.val nb.val C) →
                        EnginePost W names G Δ self (.Ok (some val), en3)
                          (fun d g R opt => ∀ r, opt = some r → ValOut (CVal.neutral (.const n us .Definition) es).Below
                            (G.handles.val v) (fun d' b => Derives W d' (.step (.neutral (.const n us .Definition) es) b)) d g R r) := by
                      intro k val en3 he hnm hn
                      obtain ⟨G3, Δ3, hg3, hfg3, hinv3, hx3, hq3⟩ := hnamed en2 k _ he G2 Δ2 hinv2 hnm
                      obtain ⟨C, hC, hscC, huC, hatC⟩ := hq3 val rfl
                      have hname := hatC.here hinv3.current trivial
                      have hatA := (hatA.grow hg3.locals).frameGrows hfg3
                      have hatB := (hatB.grow hg3.locals).frameGrows hfg3
                      exact ⟨G3, Δ3, hg12.trans hg3 hx12, hfg12.trans hfg3, hinv3, hx12.trans hx3,
                        fun opt ho r hr => by cases ho; cases hr; exact
                          ⟨C, hC, fun k _ => hscC k trivial,
                            huC.trans (LocalOrigin.Refines.independent _),
                            fun d hc ho hp hs => hes ▸ Derives.stepNative ⟨(hinv.store.classes v n levels .Definition sp hv |>.resolve_right (by intro h; cases h)).symm, by intro h; cases h⟩
                              hopW hauth (hatA d hc ho hp hs) (hatB d hc ho hp hs) (hn C hname)⟩⟩
                    cases op <;> simp only [
                      num_bigint.biguint.BigUint.Insts.CoreOpsArithAddBigUintBigUint.add_spec,
                      num_bigint.biguint.BigUint.Insts.CoreOpsArithMulBigUintBigUint.mul_spec,
                      num_bigint.biguint.BigUint.Insts.Num_integerIntegerParseBigIntError.gcd_spec,
                      num_bigint.biguint.BigUint.Insts.CoreOpsBitBitAndBigUintBigUint.bitand_spec,
                      num_bigint.biguint.BigUint.Insts.CoreOpsBitBitOrBigUintBigUint.bitor_spec,
                      num_bigint.biguint.BigUint.Insts.CoreOpsBitBitXorBigUintBigUint.bitxor_spec,
                      bind_ok] at h
                    all_goals try
                      obtain ⟨⟨val, en3⟩, hn, h⟩ := bind_eq_ok h
                      cases Result.ok_injective h
                      exact finishNat _ val en3 hn rfl
                    case Sub =>
                      simp only [biguint_ge, bind_ok] at h
                      split at h
                      · rename_i hge
                        have hge : nb.val ≤ na.val := by simpa using hge
                        simp only [num_bigint.biguint.BigUint.Insts.CoreOpsArithSubBigUintBigUint.sub_spec,
                          ite_eq_left hge, bind_ok] at h
                        obtain ⟨⟨val, en3⟩, hn, h⟩ := bind_eq_ok h
                        cases Result.ok_injective h
                        exact finishNat _ val en3 hn rfl
                      · rename_i hge
                        have hge : ¬nb.val ≤ na.val := by simpa using hge
                        obtain ⟨⟨val, en3⟩, hn, h⟩ := bind_eq_ok h
                        cases Result.ok_injective h
                        have hs : na.val - nb.val = 0 := Nat.sub_eq_zero_of_le (by omega)
                        exact finishNat _ val en3 hn (by simp [NativeResult, hs])
                    case Div =>
                      split at h
                      · rename_i hz
                        have hz : nb.val = 0 := by simpa using hz
                        obtain ⟨⟨val, en3⟩, hn, h⟩ := bind_eq_ok h
                        cases Result.ok_injective h
                        exact finishNat _ val en3 hn (by simp [NativeResult, hz])
                      · rename_i hz
                        have hz : nb.val ≠ 0 := by simpa using hz
                        simp only [num_bigint.biguint.BigUint.Insts.CoreOpsArithDivBigUintBigUint.div_spec,
                          ite_eq_right hz, bind_ok] at h
                        obtain ⟨⟨val, en3⟩, hn, h⟩ := bind_eq_ok h
                        cases Result.ok_injective h
                        exact finishNat _ val en3 hn rfl
                    case Mod =>
                      split at h
                      · rename_i hz
                        have hz : nb.val = 0 := by simpa using hz
                        obtain ⟨⟨val, en3⟩, hn, h⟩ := bind_eq_ok h
                        cases Result.ok_injective h
                        exact finishNat _ val en3 hn (by simp [NativeResult, hz])
                      · rename_i hz
                        have hz : nb.val ≠ 0 := by simpa using hz
                        simp only [num_bigint.biguint.BigUint.Insts.CoreOpsArithRemBigUintBigUint.rem_spec,
                          ite_eq_right hz, bind_ok] at h
                        obtain ⟨⟨val, en3⟩, hn, h⟩ := bind_eq_ok h
                        cases Result.ok_injective h
                        exact finishNat _ val en3 hn rfl
                    case ShiftRight =>
                      obtain ⟨result, hresult, h⟩ := bind_eq_ok h
                      obtain ⟨⟨val, en3⟩, hn, h⟩ := bind_eq_ok h
                      cases Result.ok_injective h
                      exact finishNat _ val en3 hn (by dsimp [NativeResult]; rw [hshift _ _ _ hresult])
                    case Pow =>
                      cases hexp : UScalar.tryMkOpt .U32 nb.val with
                      | none =>
                        simp only [hexp, core.option.Option.filter, bind_ok] at h
                        cases Result.ok_injective h
                        exact empty hg12 hfg12 hinv2 hx12 _ (by simp)
                      | some exp =>
                        have he := UScalar.tryMkOpt_eq .U32 nb.val
                        rw [hexp] at he
                        have he : exp.val = nb.val := he.1
                        simp only [hexp, native_pow_filter, bind_ok] at h
                        by_cases hkeep : exp.val ≤ 2 ^ 24
                        · simp only [ite_eq_left hkeep] at h
                          have hkeep : nb.val ≤ 2 ^ 24 := by
                            simpa only [he] using hkeep
                          obtain ⟨⟨val, en3⟩, hn, h⟩ := bind_eq_ok h
                          cases Result.ok_injective h
                          exact finishNat _ val en3 hn (by exact ⟨hkeep, by simp [he]⟩)
                        · simp only [ite_eq_right hkeep] at h
                          cases Result.ok_injective h
                          exact empty hg12 hfg12 hinv2 hx12 _ (by simp)
                    case ShiftLeft =>
                      split at h
                      · rename_i hz
                        have hz : na.val = 0 := by simpa using hz
                        obtain ⟨⟨val, en3⟩, hn, h⟩ := bind_eq_ok h
                        cases Result.ok_injective h
                        exact finishNat _ val en3 hn (Or.inl ⟨hz, by simp [hz]⟩)
                      · rename_i hz
                        have hz : na.val ≠ 0 := by simpa using hz
                        cases hexp : UScalar.tryMkOpt .U32 nb.val with
                        | none =>
                          simp only [hexp, core.option.Option.filter, bind_ok] at h
                          cases Result.ok_injective h
                          exact empty hg12 hfg12 hinv2 hx12 _ (by simp)
                        | some exp =>
                          have he := UScalar.tryMkOpt_eq .U32 nb.val
                          rw [hexp] at he
                          have he : exp.val = nb.val := he.1
                          simp only [hexp, native_shift_left_filter, bind_ok] at h
                          by_cases hkeep : exp.val ≤ 2 ^ 26
                          · simp only [ite_eq_left hkeep] at h
                            have hkeep : nb.val ≤ 2 ^ 26 := by
                              simpa only [he] using hkeep
                            obtain ⟨⟨val, en3⟩, hn, h⟩ := bind_eq_ok h
                            cases Result.ok_injective h
                            exact finishNat _ val en3 hn (by exact Or.inr ⟨hz, hkeep, by simp [he, Nat.shiftLeft_eq]⟩)
                          · simp only [ite_eq_right hkeep] at h
                            cases Result.ok_injective h
                            exact empty hg12 hfg12 hinv2 hx12 _ (by simp)
                    case Beq =>
                      simp only [native_beq_test, Bool.true_eq, ite_true, bind_ok] at h
                      split at h
                      · rename_i hyes
                        have hyes : (na.val = nb.val) := by simpa using hyes
                        obtain ⟨view2, hv2, h⟩ := bind_eq_ok h
                        cases Result.ok_injective hv2
                        obtain ⟨known, hk, h⟩ := bind_eq_ok h
                        cases known with
                        | Err err =>
                          dsimp! at h
                          cases Result.ok_injective h
                          exact empty hg12 hfg12 hinv2 hx12 _ (by simp)
                        | Ok k =>
                          have hknown := hinv2.world.knownRead hk
                          dsimp! at h
                          simp only [lift, bind_ok] at h
                          obtain ⟨⟨val, en3⟩, hn, h⟩ := bind_eq_ok h
                          cases Result.ok_injective h
                          apply finishNamed k val en3 hn (hinv2.world.declaredName hknown.2)
                          intro C hC
                          refine ⟨k, ?_, hC⟩
                          simpa [hyes, hinv2.world.known] using hknown
                      · rename_i hyes
                        have hyes : ¬(na.val = nb.val) := by simpa using hyes
                        obtain ⟨view2, hv2, h⟩ := bind_eq_ok h
                        cases Result.ok_injective hv2
                        obtain ⟨known, hk, h⟩ := bind_eq_ok h
                        cases known with
                        | Err err =>
                          dsimp! at h
                          cases Result.ok_injective h
                          exact empty hg12 hfg12 hinv2 hx12 _ (by simp)
                        | Ok k =>
                          have hknown := hinv2.world.knownRead hk
                          dsimp! at h
                          simp only [lift, bind_ok] at h
                          obtain ⟨⟨val, en3⟩, hn, h⟩ := bind_eq_ok h
                          cases Result.ok_injective h
                          apply finishNamed k val en3 hn (hinv2.world.declaredName hknown.2)
                          intro C hC
                          refine ⟨k, ?_, hC⟩
                          simpa [hyes, hinv2.world.known] using hknown
                    case Ble =>
                      rw [native_ble_test] at h
                      simp only [Bool.false_eq_true, ite_false, bind_ok] at h
                      rw [biguint_le] at h
                      simp only [bind_ok] at h
                      split at h
                      · rename_i hyes
                        have hyes : (na.val ≤ nb.val) := by simpa using hyes
                        obtain ⟨view2, hv2, h⟩ := bind_eq_ok h
                        cases Result.ok_injective hv2
                        obtain ⟨known, hk, h⟩ := bind_eq_ok h
                        cases known with
                        | Err err =>
                          dsimp! at h
                          cases Result.ok_injective h
                          exact empty hg12 hfg12 hinv2 hx12 _ (by simp)
                        | Ok k =>
                          have hknown := hinv2.world.knownRead hk
                          dsimp! at h
                          simp only [lift, bind_ok] at h
                          obtain ⟨⟨val, en3⟩, hn, h⟩ := bind_eq_ok h
                          cases Result.ok_injective h
                          apply finishNamed k val en3 hn (hinv2.world.declaredName hknown.2)
                          intro C hC
                          refine ⟨k, ?_, hC⟩
                          simpa [hyes, hinv2.world.known] using hknown
                      · rename_i hyes
                        have hyes : ¬(na.val ≤ nb.val) := by simpa using hyes
                        obtain ⟨view2, hv2, h⟩ := bind_eq_ok h
                        cases Result.ok_injective hv2
                        obtain ⟨known, hk, h⟩ := bind_eq_ok h
                        cases known with
                        | Err err =>
                          dsimp! at h
                          cases Result.ok_injective h
                          exact empty hg12 hfg12 hinv2 hx12 _ (by simp)
                        | Ok k =>
                          have hknown := hinv2.world.knownRead hk
                          dsimp! at h
                          simp only [lift, bind_ok] at h
                          obtain ⟨⟨val, en3⟩, hn, h⟩ := bind_eq_ok h
                          cases Result.ok_injective h
                          apply finishNamed k val en3 hn (hinv2.world.declaredName hknown.2)
                          intro C hC
                          refine ⟨k, ?_, hC⟩
                          simpa [hyes, hinv2.world.known] using hknown
        · cases Result.ok_injective h
          exact empty (GhostExtends.refl G _) (FrameGrows.refl Δ) hinv0 hx0 _ (by simp)

end Kernel.Proof.Nbe
