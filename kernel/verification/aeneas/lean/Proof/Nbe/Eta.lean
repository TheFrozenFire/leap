import Proof.Nbe.LambdaClosure
import Proof.Nbe.TelescopeSignature
import Proof.Nbe.UnderEta

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A neutral code exposes its head and eliminations. -/
theorem isNeutral_iff (a : CVal) : a.IsNeutral ↔ ∃ h es, a = .neutral h es := by
  cases a <;> simp [CVal.IsNeutral]

/-- Eta conversion checks the neutral's function type, compares both domains,
 and compares fully checked applications under a common fresh variable. -/
theorem conv_eta_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.conv_eta W names (Proof.Core.body fs) := by
  intro self lam other out h G Δ a b hi ha hb hba hbb hux huy hla hnb
  obtain ⟨d, σ, body, rfl⟩ := (isLam_iff a).mp hla
  obtain ⟨head, es, rfl⟩ := (isNeutral_iff b).mp hnb
  dsimp only [Proof.Core.conv_eta, Proof.Core.body] at h
  obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := (ih.value_type.exact) self other _ hc1 G Δ _ hi hb hbb huy
  cases r1 with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr⟩
  | Ok t =>
    obtain ⟨T, ht, hscT, huT, hatT⟩ := hq1 t rfl
    obtain ⟨⟨r2, en2⟩, hc2, h⟩ := bind_eq_ok h
    obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := ih.whnf en1 t _ hc2 G1 Δ1 T hi1 ht
      (by rw [hf1.depth]; exact hscT Δ.depth hbb) (huT Δ1 (hf1.allows huy))
    have hg02 := hg1.trans hg2 hs1
    have hf02 := hf1.trans hf2
    have hs02 := hs1.trans hs2
    cases r2 with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ hr => by cases hr⟩
    | Ok p =>
      obtain ⟨P, hp, hscP, huP, hatP⟩ := hq2 p rfl
      have huP2 := huP.trans huT
      obtain ⟨view, hv, h⟩ := bind_eq_ok h
      cases Result.ok_injective hv
      obtain ⟨isPi, hpi, h⟩ := bind_eq_ok h
      cases isPi with
      | false =>
        cases Result.ok_injective h
        exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ hr ht => by cases hr; cases ht⟩
      | true =>
        have hpi := isPi_of_test hp hpi
        obtain ⟨⟨r3, en3⟩, hc3, h⟩ := bind_eq_ok h
        obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ := ih.lam_domain en2 lam _ hc3 G2 Δ2 _ hi2
          (ha.mono hs02) (by rw [hf02.depth]; exact hba) (hg02.usableVal hf02 ha hux)
        have hg03 := hg02.trans hg3 hs02
        have hf03 := hf02.trans hf3
        have hs03 := hs02.trans hs3
        cases r3 with
        | Err err =>
          cases Result.ok_injective h
          exact ⟨G3, Δ3, hg03, hf03, hi3, hs03, fun _ hr => by cases hr⟩
        | Ok dl =>
          obtain ⟨D, hd, hscD, huD, hatD⟩ := hq3 dl rfl
          obtain ⟨av, hav⟩ := Option.isSome_iff_exists.mp (Reads.isSome ha)
          rw [hg02.vals lam av hav] at huD hatD
          obtain ⟨⟨r4, en4⟩, hc4, h⟩ := bind_eq_ok h
          obtain ⟨G4, Δ4, hg4, hf4, hi4, hs4, hq4⟩ := ih.lam_domain en3 p _ hc4 G3 Δ3 P hi3
            (hp.mono hs3) (by rw [hf03.depth]; exact hscP Δ.depth (hscT Δ.depth hbb))
            (hg3.usableVal hf3 hp (huP2 Δ2 (hf02.allows huy)))
          have hg04 := hg03.trans hg4 hs03
          have hf04 := hf03.trans hf4
          have hs04 := hs03.trans hs4
          cases r4 with
          | Err err =>
            cases Result.ok_injective h
            exact ⟨G4, Δ4, hg04, hf04, hi4, hs04, fun _ hr => by cases hr⟩
          | Ok dt =>
            obtain ⟨E, he, hscE, huE, hatE⟩ := hq4 dt rfl
            obtain ⟨pv, hpv⟩ := Option.isSome_iff_exists.mp (Reads.isSome hp)
            have huP3 : UsableBy (G.handles.val other) (G3.handles.val p) := by
              rw [hg3.vals p pv hpv]; exact huP2
            have huE4 := huE.trans huP3
            obtain ⟨dv, hdv⟩ := Option.isSome_iff_exists.mp (Reads.isSome hd)
            have huD4 : UsableBy (G.handles.val lam) (G4.handles.val dl) := by
              rw [hg4.vals dl dv hdv]; exact huD
            obtain ⟨⟨r5, en5⟩, hc5, h⟩ := bind_eq_ok h
            obtain ⟨G5, Δ5, hg5, hf5, hi5, hs5, hq5⟩ := ih.conv en4 dl dt _ hc5 G4 Δ4 D E hi4
              (hd.mono hs4) he (by rw [hf04.depth]; exact hscD Δ.depth hba)
              (by rw [hf04.depth]; exact hscE Δ.depth (hscP Δ.depth (hscT Δ.depth hbb)))
              (huD4 Δ4 (hf04.allows hux)) (huE4 Δ4 (hf04.allows huy))
            have hg05 := hg04.trans hg5 hs04
            have hf05 := hf04.trans hf5
            have hs05 := hs04.trans hs5
            cases r5 with
            | Err err =>
              cases Result.ok_injective h
              exact ⟨G5, Δ5, hg05, hf05, hi5, hs05, fun _ hr => by cases hr⟩
            | Ok equal =>
              cases equal with
              | false =>
                cases Result.ok_injective h
                exact ⟨G5, Δ5, hg05, hf05, hi5, hs05, fun _ hr ht => by cases hr; cases ht⟩
              | true =>
                obtain ⟨G6, Δ6, hg6, hf6, hi6, hs6, hq6⟩ :=
                  under_eta_spec W names fs ih.conv_eta_closure_call_once en5 dl lam other out h G5 Δ5 d σ body head es P D E hi5
                    (ha.mono hs05) (hb.mono hs05) (hd.mono (hs4.trans hs5))
                    (by rw [hf05.depth]; exact hba) (by rw [hf05.depth]; exact hbb)
                    (by rw [hf05.depth]; exact hscP Δ.depth (hscT Δ.depth hbb))
                    (by rw [hf05.depth]; exact hscD Δ.depth hba)
                    (by rw [hf05.depth]; exact hscE Δ.depth (hscP Δ.depth (hscT Δ.depth hbb)))
                    (hg05.usableVal hf05 ha hux) (hg05.usableVal hf05 hb huy)
                    (hg5.usableVal hf5 (hd.mono hs4) (huD4 Δ4 (hf04.allows hux)))
                have hol := LocalOrigin.Refines.join_left (G.handles.val lam) (G.handles.val other)
                have hor := LocalOrigin.Refines.join_right hux huy
                have hdoms : (G4.pairOrigin dl dt).Refines (G.pairOrigin lam other) :=
                  LocalOrigin.Refines.join (huD4.trans hol) (huE4.trans hor)
                obtain ⟨bv, hbv⟩ := Option.isSome_iff_exists.mp (Reads.isSome hb)
                have hdom5 : (G5.handles.val dl).Refines (G.pairOrigin lam other) := by
                  rw [hg5.vals dl dv (hs4.vals dl dv hdv)]; exact huD4.trans hol
                have hcaptures : ((G5.pairOrigin lam other).join (G5.handles.val dl)).Refines
                    (G.pairOrigin lam other) := by
                  have hpairs : G5.pairOrigin lam other = G.pairOrigin lam other := by
                    simp only [Ghost.pairOrigin, hg05.vals lam av hav, hg05.vals other bv hbv]
                  rw [hpairs]
                  exact LocalOrigin.Refines.join (LocalOrigin.Refines.refl _) hdom5
                refine ⟨G6, Δ6, hg05.trans hg6 hs05, hf05.trans hf6, hi6, hs05.trans hs6, ?_⟩
                intro verdict hr hv
                have hbodies := (hq6 verdict hr hv).restrict hcaptures
                have hg15 := hg2.trans (hg3.trans (hg4.trans hg5 hs4) hs3) hs2
                have hg25 := hg3.trans (hg4.trans hg5 hs4) hs3
                have hT := (((hatT.evidence rfl).grow hg15.locals).grow hg6.locals).restrict hor
                have hP := ((((hatP.evidence trivial).grow hg25.locals).grow hg6.locals).restrict huT).restrict hor
                have hD := ((((hatD.evidence trivial).grow hg4.locals).grow hg5.locals).grow hg6.locals).restrict hol
                have hE := (((hatE.evidence trivial).grow hg5.locals).grow hg6.locals).restrict (huP3.trans hor)
                have hDE := (((hq5 true rfl rfl).conversionEvidence).grow hg6.locals).restrict hdoms
                intro Δ'' hcur ho hps hscope
                obtain ⟨k, B, C, TL, TC, ps, sc, hfσ, hfN, hfP, hfD, hfE, hAppL, hAppN, hInf, hCheck, hTypes, hVals⟩ :=
                  hbodies Δ'' hcur ho hps hscope
                obtain ⟨dirD, hdForward, hdReverse⟩ := ConvD.oriented (hDE Δ'' hcur ho)
                obtain ⟨dirT, htForward, htReverse⟩ := ConvD.oriented hTypes
                obtain ⟨dirB, hbForward, hbReverse⟩ := ConvD.oriented hVals
                exact ⟨.convEta (dirD := dirD) (dirT := dirT) (dirB := dirB) (hT Δ'' hcur ho) (hP Δ'' hcur ho) hpi (hD Δ'' hcur ho)
                    (hE Δ'' hcur ho) hdForward hdReverse hfσ hfN hfP hfD hfE hAppL hAppN hInf hCheck htForward htReverse hbForward hbReverse,
                  .convEtaR (dirD := dirD) (dirT := dirT) (dirB := dirB) (hT Δ'' hcur ho) (hP Δ'' hcur ho) hpi (hD Δ'' hcur ho)
                    (hE Δ'' hcur ho) hdForward hdReverse hfσ hfN hfP hfD hfE hAppL hAppN hInf hCheck htForward htReverse hbForward hbReverse⟩

end Kernel.Proof.Nbe
