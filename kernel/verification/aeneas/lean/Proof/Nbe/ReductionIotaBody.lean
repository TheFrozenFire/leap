import Proof.Nbe.ReductionIotaApply

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option backward.split false
set_option maxHeartbeats 2000000
set_option pp.maxSteps 1500

/-- Iota reduction checks its major premise and replays only its owner's rule cache. -/
theorem iota_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hlead : NeedsBR.LeadingArgsSpec W names)
    (hnat : NeedsBR.NatConstructorSpec W names)
    (hroot : NeedsBR.SubstRootSpec W names) (hsyntax : NeedsBR.RuleSyntaxSpec W names)
    (hmany : NeedsBR.ApplyManySpec W names fs) (helims : NeedsBR.ApplyElimsSpec W names fs) :
    Contract.iota W names (Proof.Core.body fs) := by
  intro self n levels sp out h G Δ v us cls es hi hcls hv hr hb hu
  subst cls
  let key := (CVal.neutral (.const n us .Recursor) es).Below
  let orig := G.handles.val v
  let VQ := fun d g R r => ValOut key orig
    (fun d' b => Derives W d' (.step (.neutral (.const n us .Recursor) es) b)) d g R r
  let Q := fun d g R opt => ∀ r, opt = some r → VQ d g R r
  change EnginePost W names G Δ self out Q
  have empty : ∀ {G' Δ' en}, GhostExtends G G' (Rd.ofEngine names self) → FrameGrows Δ Δ' →
      Inv W G' Δ' names en → EngineExtends G G' (Rd.ofEngine names self) (Rd.ofEngine names en) →
      ∀ res, (∀ r, res = .Ok (some r) → False) → EnginePost W names G Δ self (res, en) Q := by
    intro G' Δ' en hg hf hi hx res hn
    exact ⟨G', Δ', hg, hf, hi, hx, fun opt ho r hr => (hn r (by cases ho; cases hr; rfl)).elim⟩
  obtain ⟨_, _, heq, hh, hsp⟩ := reads_neutral hv hr
  obtain ⟨rfl, rfl⟩ := CVal.neutral.inj heq
  cases hh with
  | const hnm hus =>
    dsimp only [Proof.Core.iota, Proof.Core.body] at h
    obtain ⟨view, hview, h⟩ := bind_eq_ok h
    cases Result.ok_injective hview
    obtain ⟨decl, hdecl, h⟩ := bind_eq_ok h
    cases decl with
    | Err err =>
      dsimp! at h
      cases Result.ok_injective h
      exact empty (.refl _ _) (.refl _) hi (.refl _) _ (by simp)
    | Ok decl =>
      obtain ⟨di, hdi, hread⟩ := hi.world.declRead hdecl
      cases hk : decl.kind <;> simp only [hk] at h
      all_goals try
        cases Result.ok_injective h
        exact empty (.refl _ _) (.refl _) hi (.refl _) _ (by simp)
      rename_i params indices motives minors rules k induct
      have hkind : di.kind = .Recursor params indices motives minors rules k induct := hread.kind.trans hk
      obtain ⟨ls, hls, h⟩ := bind_eq_ok h
      have hlevels := view_levels_spec hus hls
      split at h
      · cases Result.ok_injective h
        exact empty (.refl _ _) (.refl _) hi (.refl _) _ (by simp)
      · rename_i hlen
        have harity : di.params.length = us.length := by
          have he : decl.params.val.length = ls.val.length := by simpa using hlen
          exact hread.params.length_eq.symm.trans (he.trans hlevels.length_eq)
        obtain ⟨⟨args, rest⟩, hargs, h⟩ := bind_eq_ok h
        obtain ⟨hai, hei, hoe, hbe⟩ := hlead _ G sp es key orig args rest hi.handles hsp
          (hi.handles.slotVal hv).2.1 (fun j hj => hj.2) hargs
        obtain ⟨pm, hpm, h⟩ := bind_eq_ok h
        have hpmv := usize_add_value hpm
        obtain ⟨pmm, hpmm, h⟩ := bind_eq_ok h
        have hpmmv := usize_add_value hpmm
        obtain ⟨major_index, hindex, h⟩ := bind_eq_ok h
        have hindexv := usize_add_value hindex
        have hmajorindex : major_index.val = params.val + motives.val + minors.val + indices.val := by omega
        obtain ⟨len, hlenargs, h⟩ := bind_eq_ok h
        split at h
        · cases Result.ok_injective h
          exact empty (.refl _ _) (.refl _) hi (.refl _) _ (by simp)
        · obtain ⟨major, hmajor, h⟩ := bind_eq_ok h
          obtain ⟨M0, hM0idx, hM0, hbM0, huM0⟩ := hai.index (smallvec_index hmajor)
          obtain ⟨choice1, hchoice1, h⟩ := bind_eq_ok h
          change iotaKChoice fs self induct params k major = ok choice1 at hchoice1
          have hpost1 := iotaKChoice_spec ih hchoice1 hi hM0 (hbM0 _ hb) (huM0 _ hu)
          cases choice1 with
          | inr p =>
            dsimp! at h
            cases Result.ok_injective h
            exact hpost1.toPost VQ
          | inl p =>
            rcases p with ⟨en1, major1⟩
            obtain ⟨G1, Δ1, hg1, hf1, hi1, hx1, hq1⟩ := hpost1
            obtain ⟨M1, hM1, hbM1, huM1, hatK⟩ := hq1 major1 rfl
            have hbM1 : ScopedBy key M1 := fun j hj => hbM1 j (hbM0 j hj)
            have huM1 := huM1.trans huM0
            have hatK := hatK.restrict huM0
            dsimp! at h
            obtain ⟨view1, hv1, h⟩ := bind_eq_ok h
            cases Result.ok_injective hv1
            obtain ⟨isctor, hisctor, h⟩ := bind_eq_ok h
            obtain ⟨choice2, hchoice2, h⟩ := bind_eq_ok h
            change iotaEtaChoice fs en1 induct major1 isctor = ok choice2 at hchoice2
            have hpost2 := iotaEtaChoice_spec ih hchoice2 hi1 hM1 (hbM1 _ (hf1.depth ▸ hb))
              (huM1 _ (hf1.usable hu)) (is_constructor_spec hM1 hisctor)
            cases choice2 with
            | inr p =>
              dsimp! at h
              cases Result.ok_injective h
              exact (hpost2.toPost VQ).prependBR hg1 hf1 hx1
            | inl p =>
              rcases p with ⟨en2, major2⟩
              obtain ⟨G2, Δ2, hg2, hf2, hi2, hx2, hq2⟩ := hpost2
              obtain ⟨M2, hM2, hbM2, huM2, hatEta⟩ := hq2 major2 rfl
              have hbM2 : ScopedBy key M2 := fun j hj => hbM2 j (hbM1 j hj)
              have huM2 := huM2.trans huM1
              have hatEta := hatEta.restrict huM1
              have hg12 := hg1.trans hg2 hx1
              have hx12 := hx1.trans hx2
              have hf12 := hf1.trans hf2
              dsimp! at h
              obtain ⟨⟨r3, en3⟩, hwhnf, h⟩ := bind_eq_ok h
              obtain ⟨G3, Δ3, hg3, hf3, hi3, hx3, hq3⟩ :=
                ih.whnf en2 major2 _ hwhnf G2 Δ2 M2 hi2 hM2
                  (hbM2 _ (hf12.depth ▸ hb)) (huM2 _ (hf12.usable hu))
              have hg123 := hg12.trans hg3 hx12
              have hx123 := hx12.trans hx3
              have hf123 := hf12.trans hf3
              cases r3 with
              | Err err =>
                dsimp! at h
                cases Result.ok_injective h
                exact empty hg123 hf123 hi3 hx123 _ (by simp)
              | Ok major3 =>
                obtain ⟨M3, hM3, hbM3, huM3, hatWhnf⟩ := hq3 major3 rfl
                have hbM3 : ScopedBy key M3 := fun j hj => hbM3 j (hbM2 j hj)
                have huM3 := huM3.trans huM2
                have hatWhnf := hatWhnf.restrict huM2
                dsimp! at h
                obtain ⟨view3, hv3, h⟩ := bind_eq_ok h
                cases Result.ok_injective hv3
                obtain ⟨val3, hval3, h⟩ := bind_eq_ok h
                obtain ⟨slot3, hslot3⟩ := Option.isSome_iff_exists.mp hM3.isSome
                obtain ⟨view', hv', hval3'⟩ := engine_view_val hslot3
                cases Result.ok_injective hv'
                rw [hval3'] at hval3
                have heval3 := Result.ok_injective hval3
                subst val3
                obtain ⟨choice4, hchoice4, h⟩ := bind_eq_ok h
                change iotaLitChoice fs en3 major3 slot3 = ok choice4 at hchoice4
                have hpost4 := iotaLitChoice_spec ih hnat hchoice4 hi3 hM3 hslot3
                  (hbM3 _ (hf123.depth ▸ hb)) (huM3 _ (hf123.usable hu))
                cases choice4 with
                | inr p =>
                  dsimp! at h
                  cases Result.ok_injective h
                  exact (hpost4.toPost VQ).prependBR hg123 hf123 hx123
                | inl p =>
                  rcases p with ⟨en4, major4⟩
                  obtain ⟨G4, Δ4, hg4, hf4, hi4, hx4, hq4⟩ := hpost4
                  obtain ⟨M4, hM4, hbM4, huM4, hatLit⟩ := hq4 major4 rfl
                  have hbM4 : ScopedBy key M4 := fun j hj => hbM4 j (hbM3 j hj)
                  have huM4 := huM4.trans huM3
                  have hatLit := hatLit.restrict huM3
                  have hg1234 := hg123.trans hg4 hx123
                  have hx1234 := hx123.trans hx4
                  have hf1234 := hf123.trans hf4
                  dsimp! at h
                  obtain ⟨view4, hv4, h⟩ := bind_eq_ok h
                  cases Result.ok_injective hv4
                  obtain ⟨slot4, hslot4⟩ := Option.isSome_iff_exists.mp hM4.isSome
                  obtain ⟨view', hv', hval4⟩ := engine_view_val hslot4
                  cases Result.ok_injective hv'
                  simp only [hval4, bind_ok] at h
                  cases hslot : slot4 <;> try simp only [hslot] at h
                  all_goals try
                    cases Result.ok_injective h
                    exact empty hg1234 hf1234 hi4 hx1234 _ (by simp)
                  rename_i head csp
                  cases hhead : head <;> try simp only [hhead] at h
                  all_goals try
                    cases Result.ok_injective h
                    exact empty hg1234 hf1234 hi4 hx1234 _ (by simp)
                  rename_i c clslevels cclass
                  cases hcclass : cclass <;> try simp only [hcclass] at h
                  all_goals try
                    cases Result.ok_injective h
                    exact empty hg1234 hf1234 hi4 hx1234 _ (by simp)
                  have hneutral : (Rd.ofEngine names en4).slotVal major4 = some (.Neutral (.Const c clslevels .Constructor) csp) := by
                    rw [hslot4, hslot, hhead, hcclass]
                  obtain ⟨_, ces, rfl, hch, hcsp⟩ := reads_neutral hneutral hM4
                  cases hch with
                  | @const _ _ _ cus hcus =>
                    obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
                    cases Result.ok_injective hiter
                    obtain ⟨⟨ruleopt, iter'⟩, hfind, h⟩ := bind_eq_ok h
                    have hfound := Proof.Inductive.slice_find_spec
                      nbe.Engine.iota.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared1RuleBool c
                      (fun r => decide (r.ctor = c)) (fun _ => rfl) _ _ _ hfind
                    simp only [List.drop_zero] at hfound
                    cases ruleopt with
                    | none =>
                      dsimp! at h
                      cases Result.ok_injective h
                      exact empty hg1234 hf1234 hi4 hx1234 _ (by simp)
                    | some rule =>
                      have hfindrule : rules.val.find? (fun r => r.ctor = c) = some rule := by simpa [alloc.vec.Vec.deref] using hfound.symm
                      have hrule : rule ∈ rules.val := List.mem_of_find?_eq_some hfindrule
                      dsimp! at h
                      obtain ⟨cdecl, hcdecl, h⟩ := bind_eq_ok h
                      cases cdecl with
                      | Err err =>
                        dsimp! at h
                        cases Result.ok_injective h
                        exact empty hg1234 hf1234 hi4 hx1234 _ (by simp)
                      | Ok cdecl =>
                        obtain ⟨cdi, hcdi, hcread⟩ := hi4.world.declRead hcdecl
                        cases hck : cdecl.kind <;> simp only [hck] at h
                        all_goals try
                          cases Result.ok_injective h
                          exact empty hg1234 hf1234 hi4 hx1234 _ (by simp)
                        rename_i cparent cparams fields
                        have hckind := hcread.kind.trans hck
                        obtain ⟨projections, hproj, h⟩ := bind_eq_ok h
                        split at h
                        · cases Result.ok_injective h
                          exact empty hg1234 hf1234 hi4 hx1234 _ (by simp)
                        · rename_i hnoproj
                          have hnoproj : NoProj ces := (has_projections_spec hi4.store.spines hcsp hproj).mp
                            (Bool.eq_false_iff.mpr hnoproj)
                          obtain ⟨cargs, hces⟩ := noProj_appElims hnoproj
                          split at h
                          · cases Result.ok_injective h
                            exact empty hg1234 hf1234 hi4 hx1234 _ (by simp)
                          · rename_i hfields
                            have hfields : fields = rule.nfields := UScalar.eq_of_val_eq (by simpa using hfields)
                            obtain ⟨cspLen, hcsplen, h⟩ := bind_eq_ok h
                            simp only [lift, bind_ok] at h
                            obtain ⟨sum, hsum, h⟩ := bind_eq_ok h
                            have hsumv := usize_add_value hsum
                            split at h
                            · cases Result.ok_injective h
                              exact empty hg1234 hf1234 hi4 hx1234 _ (by simp)
                            · rename_i hcarglen
                              have hcargslen : cargs.length = cparams.val + fields.val := by
                                have hl := spine_len_spec hi4.store.spines hcsp hcsplen
                                rw [hces] at hl
                                have hcarglen : cspLen.val = sum.val := by simpa [U32.cast_Usize_val_eq] using hcarglen
                                simp only [appElims, List.length_map] at hl
                                omega
                              obtain ⟨choice5, hchoice5, h⟩ := bind_eq_ok h
                              change iotaCheckChoice fs en4 k n levels args major_index major4 = ok choice5 at hchoice5
                              have hpost5 := iotaCheckChoice_spec ih hchoice5 hi4 (hx1234.lvls hus)
                                (hai.grow hx1234 hg1234) hM4 hbM4 huM4 (hf1234.depth ▸ hb) (hf1234.usable hu)
                              cases choice5 with
                              | inr p =>
                                dsimp! at h
                                cases Result.ok_injective h
                                exact (hpost5.toPost VQ).prependBR hg1234 hf1234 hx1234
                              | inl en5 =>
                                obtain ⟨G5, Δ5, hg5, hf5, hi5, hx5, hq5⟩ := hpost5
                                have hatCheck := hq5 () rfl
                                have hg12345 := hg1234.trans hg5 hx1234
                                have hx12345 := hx1234.trans hx5
                                have hf12345 := hf1234.trans hf5
                                dsimp! at h
                                obtain ⟨cached6, hcached6, h⟩ := bind_eq_ok h
                                obtain ⟨choice6, hbranch6, h⟩ := bind_eq_ok h
                                have hchoice6 : iotaRuleChoice fs en5 n levels rule = ok choice6 := by
                                  unfold iotaRuleChoice
                                  rw [hcached6, bind_ok]
                                  exact hbranch6
                                have hpost6 := iotaRuleChoice_spec ih hroot hsyntax hchoice6 hi5
                                  (hx12345.lvls hus) hdi hkind hrule harity
                                cases choice6 with
                                | inr p =>
                                  dsimp! at h
                                  cases Result.ok_injective h
                                  exact (hpost6.toPost VQ).prependBR hg12345 hf12345 hx12345
                                | inl p =>
                                  rcases p with ⟨en6, rhs⟩
                                  obtain ⟨G6, Δ6, hg6, hf6, hi6, hx6, hq6⟩ := hpost6
                                  obtain ⟨RHS, hRHS, hbRHS, huRHS, hatRHS⟩ := hq6 rhs rfl
                                  have hg123456 := hg12345.trans hg6 hx12345
                                  have hx123456 := hx12345.trans hx6
                                  have hf123456 := hf12345.trans hf6
                                  have hx56 := hx5.trans hx6
                                  have hg56 := hg5.trans hg6 hx5
                                  have hf56 := hf5.trans hf6
                                  dsimp! at h
                                  change iotaApplyStage fs en6 rhs csp args rest pm minors major_index rule.nfields = ok out at h
                                  have hsporig : (G6.handles.spine csp).Refines orig := by
                                    exact (hi6.handles.slotVal ((hx5.trans hx6).vals major4 _ hneutral)).2.1.trans
                                      (by rw [hg56.val_read hM4]; exact huM4)
                                  obtain ⟨G7, Δ7, hg7, hf7, hi7, hx7, hq7⟩ :=
                                    iotaApplyStage_spec hmany helims h hi6 hRHS
                                      (fun j _ => hbRHS j trivial) (huRHS.trans (LocalOrigin.Refines.independent _))
                                      (hai.grow hx123456 hg123456) (hcsp.mono hx56) hces hsporig
                                      (fun j hj => (hbM4 j hj).2)
                                      (hei.imp fun _ _ he => he.mono hx123456) (hoe.grow hei hx123456.toStoreExtends hg123456)
                                      hbe (hf123456.depth ▸ hb) (hf123456.usable hu)
                                  have hx67 := hx6.trans hx7
                                  have hg67 := hg6.trans hg7 hx6
                                  have hf67 := hf6.trans hf7
                                  have hg567 := hg5.trans hg67 hx5
                                  have hf567 := hf5.trans hf67
                                  have hg4567 := hg4.trans hg567 hx4
                                  have hf4567 := hf4.trans hf567
                                  have hg34567 := hg3.trans hg4567 hx3
                                  have hf34567 := hf3.trans hf4567
                                  have hg234567 := hg2.trans hg34567 hx2
                                  have hf234567 := hf2.trans hf34567
                                  have hatK := hatK.afterBR hg234567.locals hf234567
                                  have hatEta := hatEta.afterBR hg34567.locals hf34567
                                  have hatWhnf := hatWhnf.afterBR hg4567.locals hf4567
                                  have hatLit := hatLit.afterBR hg567.locals hf567
                                  have hatCheck := hatCheck.afterBR hg67.locals hf67
                                  have hatRHS := (hatRHS.restrict (LocalOrigin.Refines.independent orig)).afterBR hg7.locals hf7
                                  refine ⟨G7, Δ7, hg123456.trans hg7 hx123456, hf123456.trans hf7,
                                    hi7, hx123456.trans hx7, ?_⟩
                                  intro opt hop result hresult
                                  obtain ⟨C, hC, hbC, huC, hatC⟩ := hq7 opt hop result hresult
                                  refine ⟨C, hC, hbC, huC, fun d hc ho hp hs => ?_⟩
                                  obtain ⟨B, happ, hrest⟩ := hatC d hc ho hp hs
                                  rw [hpmv] at happ
                                  rw [hmajorindex] at happ
                                  have hcheck := hatCheck d hc ho hp hs
                                  rw [hmajorindex] at hcheck
                                  have hmidx := hM0idx
                                  rw [hmajorindex] at hmidx
                                  exact .stepIota hdi hkind harity hmidx (hatK d hc ho hp hs)
                                    (hatEta d hc ho hp hs) (hatWhnf d hc ho hp hs) (hatLit d hc ho hp hs)
                                    (by rw [hces]; exact appArgs_appElims cargs) hfindrule hcdi hckind hfields
                                    hcargslen hcheck (hatRHS d hc ho hp hs) happ hrest

end Kernel.Proof.Nbe
