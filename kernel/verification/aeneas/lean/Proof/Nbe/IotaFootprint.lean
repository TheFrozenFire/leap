import Proof.Nbe.IotaCheckFootprint
import Proof.Nbe.IotaRuleFootprint
import Proof.Nbe.IotaApplyFootprint
import Proof.Nbe.ReductionIotaBody

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option backward.split false
set_option maxHeartbeats 3000000
set_option pp.maxSteps 1500

/-- Iota reduction checks its major premise and replays only its owner's rule cache. -/
theorem iota_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hlead : NeedsBR.LeadingArgsSpec W names)
    (hnat : NeedsBR.NatConstructorSpec W names)
    (hroot : NeedsBR.SubstRootSpec W names) (hsyntax : NeedsBR.RuleSyntaxSpec W names)
    (hmany : NeedsBR.ApplyManySpec W names fs) (helims : NeedsBR.ApplyElimsSpec W names fs)
    (kSafe : KFootprintContract W names fs)
    (etaSafe : EtaFootprintContract W names (Proof.Core.structure_eta fs))
    (whnf : ValFootprintContract W names (Proof.Core.whnf fs))
    (majorSafe : MajorFootprintContract W names fs)
    (valueType : ValFootprintContract W names (Proof.Core.value_type fs))
    (sort : ScalarFootprintContract W names (Proof.Core.sort_level fs))
    (checked : ValFootprintContract W names (Proof.Core.checked_type fs))
    (family : Scalar2FootprintContract W names (Proof.Core.same_family_instance fs)) :
    ConstStepFootprintContract W names (fun cls => cls = .Recursor) (Proof.Core.iota (Proof.Core.body fs)) := by
  intro self n levels sp out h G Δ v us cls es hi hcls hv hr hb hu bound prefixes bounded
  subst cls
  let key := (CVal.neutral (.const n us .Recursor) es).Below
  let orig := G.handles.val v
  have empty : ∀ {G' Δ' en}, GhostExtends G G' (Rd.ofEngine names self) → FrameGrows Δ Δ' →
      Inv W G' Δ' names en → EngineExtends G G' (Rd.ofEngine names self) (Rd.ofEngine names en) →
      ∀ res, (∀ r, res = .Ok (some r) → False) → LocalFootprint bound self en →
        StepFootprintPost W names bound self (res, en) := by
    intro G' Δ' en _ _ inv _ res fail foot
    exact ⟨foot, inv.prefixes, fun v hv => (fail v hv).elim⟩
  obtain ⟨argsBounded, restBounded⟩ := CElim.localPrefix_leadingArgs bounded.2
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
      exact empty (.refl _ _) (.refl _) hi (.refl _) _ (by simp) (.refl _ _)
    | Ok decl =>
      obtain ⟨di, hdi, hread⟩ := hi.world.declRead hdecl
      cases hk : decl.kind <;> simp only [hk] at h
      all_goals try
        cases Result.ok_injective h
        exact empty (.refl _ _) (.refl _) hi (.refl _) _ (by simp) (.refl _ _)
      rename_i params indices motives minors rules k induct
      have hkind : di.kind = .Recursor params indices motives minors rules k induct := hread.kind.trans hk
      obtain ⟨ls, hls, h⟩ := bind_eq_ok h
      have hlevels := view_levels_spec hus hls
      split at h
      · cases Result.ok_injective h
        exact empty (.refl _ _) (.refl _) hi (.refl _) _ (by simp) (.refl _ _)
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
          exact empty (.refl _ _) (.refl _) hi (.refl _) _ (by simp) (.refl _ _)
        · obtain ⟨major, hmajor, h⟩ := bind_eq_ok h
          obtain ⟨M0, hM0idx, hM0, hbM0, huM0⟩ := hai.index (smallvec_index hmajor)
          obtain ⟨choice1, hchoice1, h⟩ := bind_eq_ok h
          change iotaKChoice fs self induct params k major = ok choice1 at hchoice1
          have hpost1 := iotaKChoice_spec ih hchoice1 hi hM0 (hbM0 _ hb) (huM0 _ hu)
          have safe1 := iotaKChoice_footprint kSafe hchoice1 hi hM0 (hbM0 _ hb) (huM0 _ hu)
            prefixes (argsBounded M0 (List.mem_of_getElem? hM0idx))
          cases choice1 with
          | inr p =>
            dsimp! at h
            cases Result.ok_injective h
            exact safe1
          | inl p =>
            rcases p with ⟨en1, major1⟩
            obtain ⟨G1, Δ1, hg1, hf1, hi1, hx1, hq1⟩ := hpost1
            obtain ⟨M1, hM1, hbM1, huM1, hatK⟩ := hq1 major1 rfl
            obtain ⟨foot1, prefixes1, bounded1⟩ := safe1
            obtain ⟨M1', hM1', withinM1⟩ := bounded1 major1 rfl
            cases Reads.functional hM1' hM1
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
            have safe2 := iotaEtaChoice_footprint etaSafe hchoice2 hi1 hM1 (hbM1 _ (hf1.depth ▸ hb))
              (huM1 _ (hf1.usable hu)) (is_constructor_spec hM1 hisctor) prefixes1 withinM1
            cases choice2 with
            | inr p =>
              dsimp! at h
              cases Result.ok_injective h
              exact ⟨foot1.trans safe2.1, safe2.2⟩
            | inl p =>
              rcases p with ⟨en2, major2⟩
              obtain ⟨G2, Δ2, hg2, hf2, hi2, hx2, hq2⟩ := hpost2
              obtain ⟨M2, hM2, hbM2, huM2, hatEta⟩ := hq2 major2 rfl
              obtain ⟨foot2, prefixes2, bounded2⟩ := safe2
              obtain ⟨M2', hM2', withinM2⟩ := bounded2 major2 rfl
              cases Reads.functional hM2' hM2
              have foot12 := foot1.trans foot2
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
              obtain ⟨foot3, prefixes3, bounded3⟩ := whnf en2 major2 _ hwhnf G2 Δ2 M2 hi2 hM2
                (hbM2 _ (hf12.depth ▸ hb)) (huM2 _ (hf12.usable hu)) bound prefixes2 withinM2
              have foot123 := foot12.trans foot3
              have hg123 := hg12.trans hg3 hx12
              have hx123 := hx12.trans hx3
              have hf123 := hf12.trans hf3
              cases r3 with
              | Err err =>
                dsimp! at h
                cases Result.ok_injective h
                exact empty hg123 hf123 hi3 hx123 _ (by simp) foot123
              | Ok major3 =>
                obtain ⟨M3, hM3, hbM3, huM3, hatWhnf⟩ := hq3 major3 rfl
                obtain ⟨M3', hM3', withinM3⟩ := bounded3 major3 rfl
                cases Reads.functional hM3' hM3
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
                have safe4 := iotaLitChoice_footprint ih hnat whnf hchoice4 hi3 hM3 hslot3
                  (hbM3 _ (hf123.depth ▸ hb)) (huM3 _ (hf123.usable hu)) prefixes3 withinM3
                cases choice4 with
                | inr p =>
                  dsimp! at h
                  cases Result.ok_injective h
                  exact ⟨foot123.trans safe4.1, safe4.2⟩
                | inl p =>
                  rcases p with ⟨en4, major4⟩
                  obtain ⟨G4, Δ4, hg4, hf4, hi4, hx4, hq4⟩ := hpost4
                  obtain ⟨M4, hM4, hbM4, huM4, hatLit⟩ := hq4 major4 rfl
                  obtain ⟨foot4, prefixes4, bounded4⟩ := safe4
                  obtain ⟨M4', hM4', withinM4⟩ := bounded4 major4 rfl
                  cases Reads.functional hM4' hM4
                  have foot1234 := foot123.trans foot4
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
                    exact empty hg1234 hf1234 hi4 hx1234 _ (by simp) foot1234
                  rename_i head csp
                  cases hhead : head <;> try simp only [hhead] at h
                  all_goals try
                    cases Result.ok_injective h
                    exact empty hg1234 hf1234 hi4 hx1234 _ (by simp) foot1234
                  rename_i c clslevels cclass
                  cases hcclass : cclass <;> try simp only [hcclass] at h
                  all_goals try
                    cases Result.ok_injective h
                    exact empty hg1234 hf1234 hi4 hx1234 _ (by simp) foot1234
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
                      exact empty hg1234 hf1234 hi4 hx1234 _ (by simp) foot1234
                    | some rule =>
                      have hfindrule : rules.val.find? (fun r => r.ctor = c) = some rule := by simpa [alloc.vec.Vec.deref] using hfound.symm
                      have hrule : rule ∈ rules.val := List.mem_of_find?_eq_some hfindrule
                      dsimp! at h
                      obtain ⟨cdecl, hcdecl, h⟩ := bind_eq_ok h
                      cases cdecl with
                      | Err err =>
                        dsimp! at h
                        cases Result.ok_injective h
                        exact empty hg1234 hf1234 hi4 hx1234 _ (by simp) foot1234
                      | Ok cdecl =>
                        obtain ⟨cdi, hcdi, hcread⟩ := hi4.world.declRead hcdecl
                        cases hck : cdecl.kind <;> simp only [hck] at h
                        all_goals try
                          cases Result.ok_injective h
                          exact empty hg1234 hf1234 hi4 hx1234 _ (by simp) foot1234
                        rename_i cparent cparams fields
                        have hckind := hcread.kind.trans hck
                        obtain ⟨projections, hproj, h⟩ := bind_eq_ok h
                        split at h
                        · cases Result.ok_injective h
                          exact empty hg1234 hf1234 hi4 hx1234 _ (by simp) foot1234
                        · rename_i hnoproj
                          have hnoproj : NoProj ces := (has_projections_spec hi4.store.spines hcsp hproj).mp
                            (Bool.eq_false_iff.mpr hnoproj)
                          obtain ⟨cargs, hces⟩ := noProj_appElims hnoproj
                          split at h
                          · cases Result.ok_injective h
                            exact empty hg1234 hf1234 hi4 hx1234 _ (by simp) foot1234
                          · rename_i hfields
                            have hfields : fields = rule.nfields := UScalar.eq_of_val_eq (by simpa using hfields)
                            obtain ⟨cspLen, hcsplen, h⟩ := bind_eq_ok h
                            simp only [lift, bind_ok] at h
                            obtain ⟨sum, hsum, h⟩ := bind_eq_ok h
                            have hsumv := usize_add_value hsum
                            split at h
                            · cases Result.ok_injective h
                              exact empty hg1234 hf1234 hi4 hx1234 _ (by simp) foot1234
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
                              have safe5 := iotaCheckChoice_footprint ih majorSafe valueType sort checked family hchoice5 hi4
                                (hx1234.lvls hus) (hai.grow hx1234 hg1234) hM4 hbM4 huM4
                                (hf1234.depth ▸ hb) (hf1234.usable hu) prefixes4 withinM4 argsBounded
                              cases choice5 with
                              | inr p =>
                                dsimp! at h
                                cases Result.ok_injective h
                                obtain ⟨_, _, _, _, _, _, noReduct⟩ := hpost5
                                exact ⟨foot1234.trans safe5.1, safe5.2, fun v hv => (noReduct _ hv v rfl).elim⟩
                              | inl en5 =>
                                obtain ⟨G5, Δ5, hg5, hf5, hi5, hx5, hq5⟩ := hpost5
                                obtain ⟨foot5, prefixes5⟩ := safe5
                                have foot12345 := foot1234.trans foot5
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
                                have safe6 := iotaRuleChoice_footprint ih hroot hsyntax hchoice6 hi5 (hx12345.lvls hus)
                                  hdi hkind hrule harity bound prefixes5
                                cases choice6 with
                                | inr p =>
                                  dsimp! at h
                                  cases Result.ok_injective h
                                  exact ⟨foot12345.trans safe6.1, safe6.2⟩
                                | inl p =>
                                  rcases p with ⟨en6, rhs⟩
                                  obtain ⟨G6, Δ6, hg6, hf6, hi6, hx6, hq6⟩ := hpost6
                                  obtain ⟨RHS, hRHS, hbRHS, huRHS, hatRHS⟩ := hq6 rhs rfl
                                  obtain ⟨foot6, prefixes6, bounded6⟩ := safe6
                                  obtain ⟨RHS', hRHS', withinRHS⟩ := bounded6 rhs rfl
                                  cases Reads.functional hRHS' hRHS
                                  have foot123456 := foot12345.trans foot6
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
                                  obtain ⟨foot7, prefixes7, bounded7⟩ :=
                                    iotaApplyStage_footprint ih hmany helims h hi6 hRHS
                                      (fun j _ => hbRHS j trivial) (huRHS.trans (LocalOrigin.Refines.independent _))
                                      (hai.grow hx123456 hg123456) (hcsp.mono hx56) hces hsporig
                                      (fun j hj => (hbM4 j hj).2)
                                      (hei.imp fun _ _ he => he.mono hx123456) (hoe.grow hei hx123456.toStoreExtends hg123456)
                                      hbe (hf123456.depth ▸ hb) (hf123456.usable hu)
                                      prefixes6 withinRHS argsBounded (CElim.localPrefix_appElims.mp (hces ▸ withinM4.2)) restBounded
                                  exact ⟨foot123456.trans foot7, prefixes7, bounded7⟩

end Kernel.Proof.Nbe
