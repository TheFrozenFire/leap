import Proof.Nbe.ReductionQuotBody
import Proof.Nbe.MajorFootprint
import Proof.Nbe.FamilyFootprint
import Proof.Nbe.NativeFootprint

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option backward.split false
set_option maxHeartbeats 1000000
set_option pp.maxSteps 1000

private theorem argsIn_mem_right {R G key o vs codes a}
    (reads : ArgsIn R G key o vs codes) (member : a ∈ codes) :
    ∃ v, v ∈ vs ∧ ReadsVal R v a ∧ ScopedBy key a ∧ (G.handles.val v).Refines o := by
  induction reads with
  | nil => simp at member
  | @cons v b vs codes head tail ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨v, by simp, head⟩
    · obtain ⟨w, hw, rest⟩ := ih member
      exact ⟨w, List.mem_cons_of_mem _ hw, rest⟩

private theorem argsIn_mem_left {R G key o vs codes v}
    (reads : ArgsIn R G key o vs codes) (member : v ∈ vs) :
    ∃ a, a ∈ codes ∧ ReadsVal R v a ∧ ScopedBy key a ∧ (G.handles.val v).Refines o := by
  induction reads with
  | nil => simp at member
  | @cons w a vs codes head tail ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨a, by simp, head⟩
    · obtain ⟨b, hb, rest⟩ := ih member
      exact ⟨b, List.mem_cons_of_mem _ hb, rest⟩

/-- Splitting a spine at its first projection preserves its common local prefix. -/
theorem CElim.localPrefix_leadingArgs {W n es} (bounded : CElim.LocalPrefixAll W n es) :
    (∀ a ∈ (leadingArgs es).1, a.LocalPrefix W n) ∧
      CElim.LocalPrefixAll W n (leadingArgs es).2 := by
  induction es with
  | nil => exact ⟨by simp [leadingArgs], trivial⟩
  | cons e es ih =>
    cases e with
    | app a =>
      obtain ⟨args, rest⟩ := ih bounded.2
      exact ⟨by simpa [leadingArgs] using And.intro bounded.1 args, rest⟩
    | proj c i => exact ⟨by simp [leadingArgs], bounded⟩

/-- Quotient reduction checks the major's family before applying the representative function. -/
theorem quot_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hlead : NeedsBR.LeadingArgsSpec W names)
    (hmany : NeedsBR.ApplyManySpec W names fs) (helims : NeedsBR.ApplyElimsSpec W names fs)
    (whnf : ValFootprintContract W names (Proof.Core.whnf fs))
    (checked : ValFootprintContract W names (Proof.Core.checked_type fs))
    (majorSafe : MajorFootprintContract W names fs)
    (family : Scalar2FootprintContract W names (Proof.Core.same_family_instance fs)) :
    ConstStepFootprintContract W names (fun cls => cls = .QuotLift ∨ cls = .QuotInd)
      (Proof.Core.quot (Proof.Core.body fs)) := by
  intro self n levels sp out h G Δ v us cls es hinv hcls hv hr hb hu bound prefixes bounded
  let key := (CVal.neutral (.const n us cls) es).Below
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
    have hne : cls ≠ .Opaque := by rcases hcls with rfl | rfl <;> intro h <;> cases h
    have hclass : W.ClassIs n cls := ⟨(hinv.store.classes v n levels cls sp hv |>.resolve_right hne).symm, hne⟩
    dsimp only [Proof.Core.quot, Proof.Core.body] at h
    obtain ⟨view, hview, h⟩ := bind_eq_ok h
    cases Result.ok_injective hview
    obtain ⟨runtimeClass, hc, h⟩ := bind_eq_ok h
    have hrc : runtimeClass = cls := (hinv.world.classRead hc).trans hclass.1
    subst runtimeClass
    obtain ⟨major_index, hindex, h⟩ := bind_eq_ok h
    have hi : major_index.val = quotMajor cls := by
      rcases hcls with rfl | rfl <;> cases Result.ok_injective hindex <;> rfl
    have hi3 : 3 < major_index.val := by
      rw [hi]; rcases hcls with rfl | rfl <;> decide
    obtain ⟨⟨args, rest⟩, hargs, h⟩ := bind_eq_ok h
    obtain ⟨hai, hei, hoe, hbe⟩ := hlead _ G sp es key orig args rest hinv.handles hsp
      (hinv.handles.slotVal hv).2.1 (fun k hk => hk.2) hargs
    dsimp! at h
    obtain ⟨len, hlen, h⟩ := bind_eq_ok h
    split at h
    · cases Result.ok_injective h
      exact empty (GhostExtends.refl G _) (FrameGrows.refl Δ) hinv (EngineExtends.refl _) _ (by simp) (.refl _ _)
    · obtain ⟨major, hmajor, h⟩ := bind_eq_ok h
      obtain ⟨M0, hM0idx, hM0, hbM0, huM0⟩ := hai.index (smallvec_index hmajor)
      obtain ⟨⟨rw, en1⟩, hw, h⟩ := bind_eq_ok h
      obtain ⟨foot1, prefixes1, bounded1⟩ := whnf self major _ hw G Δ M0 hinv hM0
        (hbM0 _ hb) (huM0 _ hu) bound prefixes (argsBounded M0 (List.mem_of_getElem? hM0idx))
      obtain ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, hq1⟩ :=
        ih.whnf self major _ hw G Δ M0 hinv hM0 (hbM0 _ hb) (huM0 _ hu)
      cases rw with
      | Err err =>
        dsimp! at h
        cases Result.ok_injective h
        exact empty hg1 hfg1 hinv1 hx1 _ (by simp) foot1
      | Ok reduced =>
        obtain ⟨M, hM, hbM, huM, hatM⟩ := hq1 reduced rfl
        obtain ⟨M', hM', majorBounded⟩ := bounded1 reduced rfl
        cases Reads.functional hM' hM
        have hbM : ScopedBy key M := fun k hk => hbM k (hbM0 k hk)
        have huM : (G1.handles.val reduced).Refines orig := huM.trans huM0
        have hatM := hatM.restrict huM0
        dsimp! at h
        obtain ⟨view1, hv1, h⟩ := bind_eq_ok h
        cases Result.ok_injective hv1
        obtain ⟨slot, hs⟩ := Option.isSome_iff_exists.mp hM.isSome
        obtain ⟨view', hv', hval⟩ := engine_view_val hs
        cases Result.ok_injective hv'
        simp only [hval, bind_ok] at h
        cases hslot : slot <;> try simp only [hslot] at h
        all_goals try
          cases Result.ok_injective h
          exact empty hg1 hfg1 hinv1 hx1 _ (by simp) foot1
        rename_i head msp
        cases hhead : head <;> try simp only [hhead] at h
        all_goals try
          cases Result.ok_injective h
          exact empty hg1 hfg1 hinv1 hx1 _ (by simp) foot1
        rename_i mc mls mclass
        cases hmclass : mclass <;> try simp only [hmclass] at h
        all_goals try
          cases Result.ok_injective h
          exact empty hg1 hfg1 hinv1 hx1 _ (by simp) foot1
        have hneutral : (Rd.ofEngine names en1).slotVal reduced = some (.Neutral (.Const mc mls .QuotMk) msp) := by
          rw [hs, hslot, hhead, hmclass]
        obtain ⟨_, mes, rfl, hmh, hmsp⟩ := reads_neutral hneutral hM
        cases hmh with
        | @const _ _ _ mus hmus =>
          obtain ⟨mlen, hmlen, h⟩ := bind_eq_ok h
          split at h
          · cases Result.ok_injective h
            exact empty hg1 hfg1 hinv1 hx1 _ (by simp) foot1
          · rename_i hthree
            have hthree : mlen = 3#u32 := UScalar.eq_of_val_eq (by simpa using hthree)
            obtain ⟨bp, hp, h⟩ := bind_eq_ok h
            split at h
            · cases Result.ok_injective h
              exact empty hg1 hfg1 hinv1 hx1 _ (by simp) foot1
            · rename_i hnoproj
              have hnoproj : NoProj mes := (has_projections_spec hinv1.store.spines hmsp hp).mp
                (Bool.eq_false_iff.mpr hnoproj)
              obtain ⟨margs, hmes⟩ := noProj_appElims hnoproj
              have hml : margs.length = 3 := by
                have hl := spine_len_spec hinv1.store.spines hmsp hmlen
                rw [hthree, hmes] at hl
                simpa [appElims] using hl.symm
              obtain ⟨X0, X1, REP, rfl⟩ := args_length_three hml
              subst mes
              obtain ⟨ls, hls, h⟩ := bind_eq_ok h
              have hlevelReads := view_levels_spec (hx1.lvls hus) hls
              obtain ⟨level, hlevel, h⟩ := bind_eq_ok h
              simp only [core.option.OptionShared0T.copied, bind_ok] at h
              obtain ⟨choice, hchoice, h⟩ := bind_eq_ok h
              have hgate : match choice with
                  | .inl en => EnginePost W names G1 Δ1 en1 (.Ok (), en)
                      (fun d g _ _ => AtOrigin g orig d fun d' =>
                        Derives W d' (.quotCheck n us ((leadingArgs es).1.take (quotMajor cls))
                          (.neutral (.const mc mus .QuotMk) (appElims [X0, X1, REP]))))
                      ∧ LocalFootprint bound en1 en
                  | .inr p => StepFootprintPost W names bound self p := by
                cases level with
                | none =>
                  have husnil := levels_first_spec hlevelReads hlevel
                  subst us
                  dsimp! at hchoice
                  cases Result.ok_injective hchoice
                  exact ⟨⟨G1, Δ1, GhostExtends.refl G1 _, FrameGrows.refl Δ1, hinv1, EngineExtends.refl _,
                    fun _ hv _ _ _ _ _ => .quotNoLevel⟩, .refl _ _⟩
                | some lev =>
                  obtain ⟨u, us', heq, hlev⟩ := levels_first_spec hlevelReads hlevel
                  subst us
                  dsimp! at hchoice
                  obtain ⟨positive, hpositive, hchoice⟩ := bind_eq_ok hchoice
                  split at hchoice
                  · rename_i hpos
                    cases Result.ok_injective hchoice
                    have hp := hlev.positive hinv1.store.universes.storage (hpos ▸ hpositive)
                    exact ⟨⟨G1, Δ1, GhostExtends.refl G1 _, FrameGrows.refl Δ1, hinv1, EngineExtends.refl _,
                      fun _ hv _ _ _ _ _ => .quotPositive hp⟩, .refl _ _⟩
                  · obtain ⟨pre, hpre, hchoice⟩ := bind_eq_ok hchoice
                    obtain ⟨hprebound, hpreeq⟩ := smallvec_prefix hpre
                    obtain ⟨⟨re, en2⟩, he, hchoice⟩ := bind_eq_ok hchoice
                    obtain ⟨G2, Δ2, hg2, hfg2, hinv2, hx2, hq2⟩ :=
                      ih.major_premise en1 n levels pre _ he G1 Δ1 (u :: us')
                        ((leadingArgs es).1.take (quotMajor cls)) key orig hinv1 (hx1.lvls hus)
                        (hfg1.depth ▸ hb) (hfg1.usable hu)
                        (by rw [hpreeq, ← hi]; exact ArgsIn.grow (List.forall₂_take _ hai) hx1 hg1)
                    obtain ⟨foot2, prefixes2, bounded2⟩ := majorSafe en1 n levels pre _ he G1 Δ1 (u :: us')
                      ((leadingArgs es).1.take (quotMajor cls)) key orig hinv1 (hx1.lvls hus)
                      (hfg1.depth ▸ hb) (hfg1.usable hu)
                      (by rw [hpreeq, ← hi]; exact ArgsIn.grow (List.forall₂_take _ hai) hx1 hg1)
                      bound prefixes1 (fun a ha => argsBounded a (List.mem_of_mem_take ha))
                    have hg12 := hg1.trans hg2 hx1
                    have hx12 := hx1.trans hx2
                    have hfg12 := hfg1.trans hfg2
                    cases re with
                    | Err err =>
                      dsimp! at hchoice
                      cases Result.ok_injective hchoice
                      exact empty hg12 hfg12 hinv2 hx12 _ (by simp) (foot1.trans foot2)
                    | Ok expected =>
                      obtain ⟨E, hE, hbE, huE, hatE⟩ := hq2 expected rfl
                      obtain ⟨E', hE', expectedBounded⟩ := bounded2 expected rfl
                      cases Reads.functional hE' hE
                      dsimp! at hchoice
                      obtain ⟨⟨ra, en3⟩, ha, hchoice⟩ := bind_eq_ok hchoice
                      obtain ⟨G3, Δ3, hg3, hfg3, hinv3, hx3, hq3⟩ :=
                        (ih.checked_type.exact) en2 reduced _ ha G2 Δ2 _ hinv2 (hM.mono hx2)
                          (hbM _ (hfg12.depth ▸ hb))
                          (by unfold Ghost.UsableVal; rw [hg2.val_read hM]; exact huM _ (hfg12.usable hu))
                      obtain ⟨foot3, prefixes3, bounded3⟩ := checked en2 reduced _ ha G2 Δ2 _ hinv2 (hM.mono hx2)
                        (hbM _ (hfg12.depth ▸ hb))
                        (by unfold Ghost.UsableVal; rw [hg2.val_read hM]; exact huM _ (hfg12.usable hu))
                        bound prefixes2 majorBounded
                      have hg123 := hg12.trans hg3 hx12
                      have hx123 := hx12.trans hx3
                      have hfg123 := hfg12.trans hfg3
                      cases ra with
                      | Err err =>
                        dsimp! at hchoice
                        cases Result.ok_injective hchoice
                        exact empty hg123 hfg123 hinv3 hx123 _ (by simp) ((foot1.trans foot2).trans foot3)
                      | Ok actual =>
                        obtain ⟨A, hA, hbA, huA, hatA⟩ := hq3 actual rfl
                        obtain ⟨A', hA', actualBounded⟩ := bounded3 actual rfl
                        cases Reads.functional hA' hA
                        dsimp! at hchoice
                        obtain ⟨⟨rf, en4⟩, hf, hchoice⟩ := bind_eq_ok hchoice
                        have huReduced : (G2.handles.val reduced).Refines orig := by rw [hg2.val_read hM]; exact huM
                        have huActual := huA.trans huReduced
                        have huExpected : (G3.handles.val expected).Refines orig := by rw [hg3.val_read hE]; exact huE
                        obtain ⟨G4, Δ4, hg4, hfg4, hinv4, hx4, hq4⟩ :=
                          ih.same_family_instance en3 actual expected _ hf G3 Δ3 A E hinv3 hA (hE.mono hx3)
                            (hbA _ (hbM _ (hfg123.depth ▸ hb))) (hbE _ (hfg123.depth ▸ hb))
                            (huActual _ (hfg123.usable hu)) (huExpected _ (hfg123.usable hu))
                        obtain ⟨foot4, prefixes4⟩ := family en3 actual expected _ hf G3 Δ3 A E hinv3 hA (hE.mono hx3)
                          (hbA _ (hbM _ (hfg123.depth ▸ hb))) (hbE _ (hfg123.depth ▸ hb))
                          (huActual _ (hfg123.usable hu)) (huExpected _ (hfg123.usable hu))
                          bound prefixes3 actualBounded expectedBounded
                        have hg1234 := hg123.trans hg4 hx123
                        have hx1234 := hx123.trans hx4
                        have hfg1234 := hfg123.trans hfg4
                        cases rf with
                        | Err err =>
                          dsimp! at hchoice
                          cases Result.ok_injective hchoice
                          exact empty hg1234 hfg1234 hinv4 hx1234 _ (by simp) (((foot1.trans foot2).trans foot3).trans foot4)
                        | Ok verdict =>
                          dsimp! at hchoice
                          split at hchoice
                          · rename_i htrue
                            cases Result.ok_injective hchoice
                            have hatE := ((hatE.grow hg3.locals).grow hg4.locals).frameGrows (hfg3.trans hfg4)
                            have hatA := ((hatA.restrict huReduced).grow hg4.locals).frameGrows hfg4
                            have hatF := (hq4 verdict rfl htrue).restrict (LocalOrigin.Refines.join huActual huExpected)
                            exact ⟨⟨G4, Δ4, (hg2.trans hg3 hx2).trans hg4 (hx2.trans hx3),
                              (hfg2.trans hfg3).trans hfg4, hinv4, (hx2.trans hx3).trans hx4,
                              fun _ hv d hc ho hp hs => .quotFamily (hatE d hc ho hp hs)
                                (hatA d hc ho hp hs) (hatF d hc ho hp hs)⟩,
                              (foot2.trans foot3).trans foot4⟩
                          · obtain ⟨err, herr, hchoice⟩ := bind_eq_ok hchoice
                            cases Result.ok_injective hchoice
                            exact empty hg1234 hfg1234 hinv4 hx1234 _ (by simp) (((foot1.trans foot2).trans foot3).trans foot4)
              cases choice with
              | inr p =>
                dsimp! at h
                cases Result.ok_injective h
                exact hgate
              | inl en2 =>
                obtain ⟨gatePost, gateFoot⟩ := hgate
                obtain ⟨G2, Δ2, hg2, hfg2, hinv2, hx2, hq2⟩ := gatePost
                have foot12 := foot1.trans gateFoot
                have hg12 := hg1.trans hg2 hx1
                have hx12 := hx1.trans hx2
                have hfg12 := hfg1.trans hfg2
                dsimp! at h
                obtain ⟨view2, hv2, h⟩ := bind_eq_ok h
                cases Result.ok_injective hv2
                obtain ⟨mvals, hmvals, h⟩ := bind_eq_ok h
                have hso : (G2.handles.spine msp).Refines orig := by
                  apply (hinv2.handles.slotVal (hx2.vals reduced _ hneutral)).2.1.trans
                  rw [hg2.val_read hM]
                  exact huM
                obtain ⟨mcodes, hmcode, hmai⟩ := args_in_spec hinv2.handles (hmsp.mono hx2) hso
                  (fun k hk => (hbM k hk).2) hmvals
                have hmcode : mcodes = [X0, X1, REP] := by
                  have hh := congrArg appArgs hmcode
                  exact Option.some.inj (by simpa only [appArgs_appElims] using hh.symm)
                subst mcodes
                obtain ⟨rep, hrep, h⟩ := bind_eq_ok h
                obtain ⟨R, hRidx, hR, hbR, huR⟩ := hmai.index (smallvec_index hrep)
                have hRidx : REP = R := by simpa using hRidx
                subst R
                have repBounded : REP.LocalPrefix W bound := by
                  simpa [appElims, CElim.LocalPrefixAll] using majorBounded.2.2.2.1
                obtain ⟨func, hfunc, h⟩ := bind_eq_ok h
                obtain ⟨F, hFidx, hF, hbF, huF⟩ := hai.index (smallvec_index hfunc)
                obtain ⟨⟨ra, en3⟩, happ, h⟩ := bind_eq_ok h
                have huF2 : (G2.handles.val func).Refines orig := by rw [hg12.val_read hF]; exact huF
                have hpair : (G2.pairOrigin func rep).Refines orig := LocalOrigin.Refines.join huF2 huR
                obtain ⟨G3, Δ3, hg3, hfg3, hinv3, hx3, hq3⟩ :=
                  ih.apply en2 func rep _ happ G2 Δ2 F REP hinv2 (hF.mono hx12) hR
                    (hbF _ (hfg12.depth ▸ hb)) (hbR _ (hfg12.depth ▸ hb))
                    (huF2 _ (hfg12.usable hu)) (huR _ (hfg12.usable hu))
                obtain ⟨foot3, prefixes3, bounded3⟩ := ih.apply_footprint en2 func rep _ happ G2 Δ2 F REP
                  hinv2 (hF.mono hx12) hR (hbF _ (hfg12.depth ▸ hb)) (hbR _ (hfg12.depth ▸ hb))
                  (huF2 _ (hfg12.usable hu)) (huR _ (hfg12.usable hu)) bound hinv2.prefixes
                  (argsBounded F (List.mem_of_getElem? hFidx)) repBounded
                have hg123 := hg12.trans hg3 hx12
                have hx123 := hx12.trans hx3
                have hfg123 := hfg12.trans hfg3
                cases ra with
                | Err err =>
                  dsimp! at h
                  cases Result.ok_injective h
                  exact empty hg123 hfg123 hinv3 hx123 _ (by simp) (foot12.trans foot3)
                | Ok applied =>
                  obtain ⟨A, hA, hbA, huA, hatA⟩ := hq3 applied rfl
                  obtain ⟨A', hA', appliedBounded⟩ := bounded3 applied rfl
                  cases Reads.functional hA' hA
                  have hbA : ScopedBy key A := fun k hk => hbA k ⟨hbF k hk, hbR k hk⟩
                  have huA := huA.trans hpair
                  have hatA := hatA.restrict hpair
                  dsimp! at h
                  obtain ⟨start, hstart, h⟩ := bind_eq_ok h
                  have hstart : start.val = quotMajor cls + 1 := by
                    have hh := UScalar.add_equiv major_index (1#usize)
                    rw [hstart] at hh
                    have hh : start.val = major_index.val + 1 := hh.2.1
                    simpa only [hi] using hh
                  obtain ⟨tail, htail, h⟩ := bind_eq_ok h
                  obtain ⟨htailbound, htaileq⟩ := smallvec_suffix htail
                  obtain ⟨⟨rb, en4⟩, hmanycall, h⟩ := bind_eq_ok h
                  obtain ⟨G4, Δ4, hg4, hfg4, hinv4, hx4, hq4⟩ :=
                    hmany en3 applied tail _ hmanycall G3 Δ3 A
                      ((leadingArgs es).1.drop (quotMajor cls + 1)) key orig hinv3 hA hbA huA
                      (by rw [htaileq, ← hstart]; exact ArgsIn.grow (List.forall₂_drop _ hai) hx123.toStoreExtends hg123)
                      (hfg123.depth ▸ hb) (hfg123.usable hu)
                  have tailReads := ArgsIn.grow (List.forall₂_drop (quotMajor cls + 1) hai) hx123.toStoreExtends hg123
                  obtain ⟨foot4, prefixes4, bounded4⟩ := ih.apply_many_footprint en3 applied tail _ hmanycall
                    G3 Δ3 A ((leadingArgs es).1.drop (quotMajor cls + 1)) orig hinv3 hA
                    (by rw [htaileq, hstart]; exact List.Forall₂.imp (fun _ _ h => h.1) tailReads)
                    (hbA _ (hfg123.depth ▸ hb))
                    (fun a ha => by
                      obtain ⟨w, hw, hrd, hscope, horig⟩ := argsIn_mem_right tailReads ha
                      exact hscope _ (hfg123.depth ▸ hb))
                    (hfg123.usable hu) huA
                    (by
                      intro w hw
                      rw [htaileq, hstart] at hw
                      obtain ⟨a, ha, hw'⟩ := argsIn_mem_left tailReads hw
                      exact hw'.2.2)
                    bound prefixes3 appliedBounded
                    (fun a ha => argsBounded a (List.mem_of_mem_drop ha))
                  have hg1234 := hg123.trans hg4 hx123
                  have hx1234 := hx123.trans hx4
                  have hfg1234 := hfg123.trans hfg4
                  cases rb with
                  | Err err =>
                    dsimp! at h
                    cases Result.ok_injective h
                    exact empty hg1234 hfg1234 hinv4 hx1234 _ (by simp) ((foot12.trans foot3).trans foot4)
                  | Ok appliedMany =>
                    obtain ⟨B, hB, hbB, huB, hatB⟩ := hq4 appliedMany rfl
                    obtain ⟨B', hB', manyBounded⟩ := bounded4 appliedMany rfl
                    cases Reads.functional hB' hB
                    dsimp! at h
                    obtain ⟨restSlice, hrest, h⟩ := bind_eq_ok h
                    cases Result.ok_injective hrest
                    obtain ⟨⟨rc, en5⟩, helimcall, h⟩ := bind_eq_ok h
                    obtain ⟨G5, Δ5, hg5, hfg5, hinv5, hx5, hq5⟩ :=
                      helims en4 appliedMany rest.data.slice _ helimcall G4 Δ4 B (leadingArgs es).2 key orig
                        hinv4 hB (List.Forall₂.imp (fun _ _ he => he.mono hx1234) hei) hbB hbe huB
                        (hoe.grow hei hx1234.toStoreExtends hg1234) (hfg1234.depth ▸ hb) (hfg1234.usable hu)
                    obtain ⟨foot5, prefixes5, bounded5⟩ := ih.apply_elims_footprint en4 appliedMany rest.data.slice
                      _ helimcall G4 Δ4 B (leadingArgs es).2 orig hinv4 hB
                      (List.Forall₂.imp (fun _ _ he => he.mono hx1234) hei)
                      (hbB _ (hfg1234.depth ▸ hb)) (hbe _ (hfg1234.depth ▸ hb))
                      (hfg1234.usable hu) huB
                      (fun w hw => (hoe.grow hei hx1234.toStoreExtends hg1234) w (by simpa only [alloc.vec.Vec.val] using hw))
                      bound prefixes4 manyBounded restBounded
                    have hg12345 := hg1234.trans hg5 hx1234
                    have hx12345 := hx1234.trans hx5
                    have hfg12345 := hfg1234.trans hfg5
                    cases rc with
                    | Err err =>
                      dsimp! at h
                      simp only [bind_ok] at h
                      cases Result.ok_injective h
                      exact empty hg12345 hfg12345 hinv5 hx12345 _ (by simp) (((foot12.trans foot3).trans foot4).trans foot5)
                    | Ok result =>
                      obtain ⟨C, hC, hbC, huC, hatC⟩ := hq5 result rfl
                      dsimp! at h
                      simp only [core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once, bind_ok] at h
                      cases Result.ok_injective h
                      exact ⟨(((foot12.trans foot3).trans foot4).trans foot5), prefixes5,
                        fun r hr => by cases hr; exact bounded5 result rfl⟩

end Kernel.Proof.Nbe
