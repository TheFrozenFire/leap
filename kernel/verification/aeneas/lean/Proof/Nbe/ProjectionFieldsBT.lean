import Proof.Nbe.ProjectionSelectBT
import Proof.Nbe.BinderMaskBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1000000000000000
set_option maxSynthPendingDepth 128

/-- Field traversal preserves suspended instantiation, conditionally checks dependent
Prop fields, and checks the selected field's final domain. -/
theorem projection_type_loop0_loop0_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hunused : UnusedValueBT W names) :
    Contract.projection_type_loop0_loop0 W names (Proof.Core.body fs) := by
  intro iter self s st n i check st1 sn ls sp params indices ctors i1 v i2 params1 indices1 b reflexive nested v1 b1 b2 identity prop ty type_args s1 s2 e s3 s4 e1 s5 s6 e2 s7 s8 e3 s9 s10 e4 out h G Δ S key o tc hi hS hscS hos hk hu ht hend hle hnm
  dsimp only [Proof.Core.projection_type_loop0_loop0, Proof.Core.body] at h
  obtain ⟨⟨next, iter1⟩, hn, h⟩ := bind_eq_ok h
  have hnext := core.iter.range.IteratorRange.next_UScalar_spec
    (ty := .U32) (cloneInst := core.clone.CloneU32) (partialOrdInst := core.cmp.PartialOrdU32) (fun _ => rfl) (fun _ _ => rfl) iter
  rw [hn, WP.spec_ok] at hnext
  obtain ⟨hstart, hend1⟩ := hnext
  cases next with
  | none =>
    have heq : iter.start.val = i.val := by
      split at hstart
      · cases hstart.1
      · rename_i hge
        have he : iter.end.val = i.val := congrArg UScalar.val hend
        omega
    change projectionFinishBT fs self prop ty = ok out at h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := projectionFinish_specBT ih h hi ht hk hu
    refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun d hd => ?_⟩
    obtain ⟨D, hD, hscD, hod, hatD⟩ := hq1 d hd
    refine ⟨D, hD, hscD, hod, hatD.mono ?_⟩
    intro Δ'' hD
    obtain ⟨T, P, hm, hw, hp, hd, hg⟩ := hD
    exact ⟨T, T, P, hm, heq ▸ Derives.projFieldsDone, hw, hp, hd, hg⟩
  | some f =>
    have hlt : iter.start.val < i.val := by
      split at hstart
      · have he := congrArg UScalar.val hend; omega
      · cases hstart.1
    have hstart' : f = iter.start ∧ iter1.start.val = iter.start.val + 1 := by
      simpa [show iter.start.val < iter.end.val by simpa [hend] using hlt] using hstart
    obtain ⟨rfl, hstep⟩ := hstart'
    obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ty_pi_stateBT ih hc1 hi ht hk hu
    obtain ⟨r2, herr, h⟩ := bind_eq_ok h
    cases r1 with
    | Err err =>
      simp only [core.result.Result.map_err] at herr
      obtain ⟨err', _, herr⟩ := bind_eq_ok herr
      cases Result.ok_injective herr
      obtain ⟨res, hr, h⟩ := bind_eq_ok h
      dsimp only at hr
      obtain ⟨_, -, hr⟩ := bind_eq_ok hr
      cases Result.ok_injective hr
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
    | Ok p =>
      simp only [core.result.Result.map_err] at herr
      cases Result.ok_injective herr
      obtain ⟨P, hP, hscP, hop, hatP, hcap, hscTerms⟩ := hq1 p rfl
      obtain ⟨res, hr, h⟩ := bind_eq_ok h
      obtain ⟨⟨uses, en2⟩, hc2, hr⟩ := bind_eq_ok hr
      obtain ⟨hen2, hyes, hno⟩ := piUsesBinder_of_invBT W names en1 p uses en2 G1 Δ1 P hc2 hi1 hP
      subst en2
      obtain ⟨select, hselect, hr⟩ := bind_eq_ok hr
      change projectionSelectBT fs en1 p s n iter.start prop uses iter1 = ok select at hselect
      have hos1 : (G1.handles.val s).Refines o := by rw [hg1.valBT hS]; exact hos
      have hpick := projectionSelect_specBT ih hunused hselect hi1 hP hscP hop hcap hscTerms
        (hS.mono hs1) hscS hos1 (hf1.depth ▸ hk) (LocalOrigin.allows_frameBT hu hf1) (hnm.imp fun _ h => hs1.cname h)
      cases select with
      | inr errOut =>
        obtain ⟨res', hr', hr⟩ := bind_eq_ok hr
        cases Result.ok_injective hr'
        cases Result.ok_injective hr
        cases Result.ok_injective h
        obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := hpick
        exact ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, fun d hd => False.elim (hq2 d hd)⟩
      | inl selected =>
        rcases selected with ⟨en2, it, a⟩
        obtain ⟨hit, G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := hpick
        subst it
        obtain ⟨A, hA, hscA, hoa, hatA⟩ := hq2 a rfl
        obtain ⟨res', hr', hr⟩ := bind_eq_ok hr
        obtain ⟨⟨r3, en3⟩, hc3, hr'⟩ := bind_eq_ok hr'
        have hg02 := hg1.trans hg2 hs1
        have hf02 := hf1.trans hf2
        have hs02 := hs1.trans hs2
        have hop2 : (piOriginBT G2 p).Refines o := by rw [hP.originBT hg2]; exact hop
        obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ := pi_apply_stateBT ih hc3 hi2 (hP.monoBT hs2)
          hscP hop2 hcap (hscTerms.frameBT hf2) hA hscA hoa (hf02.depth ▸ hk) (LocalOrigin.allows_frameBT hu hf02)
        have hg03 := hg02.trans hg3 hs02
        have hf03 := hf02.trans hf3
        have hs03 := hs02.trans hs3
        cases r3 with
        | Err err =>
          cases Result.ok_injective hr'
          cases Result.ok_injective hr
          cases Result.ok_injective h
          exact ⟨G3, Δ3, hg03, hf03, hi3, hs03, fun _ h => by cases h⟩
        | Ok ty' =>
          cases Result.ok_injective hr'
          cases Result.ok_injective hr
          obtain ⟨tc', ht', hatInst⟩ := hq3 ty' rfl
          obtain ⟨G4, Δ4, hg4, hf4, hi4, hs4, hq4⟩ := ih.projection_type_loop0_loop0 iter1 en3 s st n i check st1 sn ls sp params indices ctors i1 v i2 params1 indices1 b reflexive nested v1 b1 b2 identity prop ty' type_args s1 s2 e s3 s4 e1 s5 s6 e2 s7 s8 e3 s9 s10 e4 out h G3 Δ3 S key o tc'
            hi3 (hS.mono hs03) hscS (by rw [hg03.valBT hS]; exact hos)
            (hf03.depth ▸ hk) (LocalOrigin.allows_frameBT hu hf03) ht'
            (hend1.trans hend) (by omega) (hnm.imp fun _ h => hs03.cname h)
          have hg04 := hg03.trans hg4 hs03
          have hf04 := hf03.trans hf4
          have hs04 := hs03.trans hs4
          have hpi := (hatP.growPredBT (hg2.trans (hg3.trans hg4 hs3) hs2).locals
            (fun _ _ hf h => by
              obtain ⟨T, hm, hw⟩ := h
              exact ⟨T, hm.locals_mono hf, hw.locals_mono hf⟩)).frameBT ((hf2.trans hf3).trans hf4)
          have hchoice := (hatA.growPredBT (hg3.trans hg4 hs3).locals (fun _ _ hf h => by
            cases uses with
            | false => exact h
            | true => exact ⟨fun hp => by
                obtain ⟨D, hd, hg⟩ := h.1 hp
                exact ⟨D, hd.locals_mono hf, hg.locals_mono hf⟩, h.2.locals_mono hf⟩)).frameBT (hf3.trans hf4)
          have hinst := (hatInst.growPredBT hg4.locals (fun _ _ hf h => h.locals_mono hf)).frameBT hf4
          refine ⟨G4, Δ4, hg04, hf04, hi4, hs04, fun d hd => ?_⟩
          obtain ⟨D, hD, hscD, hod, hatD⟩ := hq4 d hd
          refine ⟨D, hD, hscD, hod, fun Δ'' hc ho hp hs => ?_⟩
          obtain ⟨T, hm, hw⟩ := hpi Δ'' hc ho hp hs
          obtain ⟨U, V, Q, hm', hfields, hw', hQ, hdom, hguard⟩ := hatD Δ'' hc ho hp hs
          have hi := (hinst Δ'' hc ho hp hs).materializes hm'
          have hchoice := hchoice Δ'' hc ho hp hs
          refine ⟨T, V, Q, hm, ?_, hw', hQ, hdom, hguard⟩
          rw [hstep] at hfields
          cases uses with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hchoice
            subst A
            exact .projFieldsAvoids hlt hw hP.isPiBT (hno rfl) hi hfields
          | true =>
            simp only [↓reduceIte] at hchoice
            by_cases hprop : prop = true
            · obtain ⟨E, hd, hg⟩ := hchoice.1 hprop
              exact .projFieldsUses hlt hw hP.isPiBT (hyes rfl) (fun _ => hd) (fun _ => hg) hchoice.2 hi hfields
            · exact @Derives.projFieldsUses W Δ'' S n prop iter.start.val i.val T P .unused A U V
                hlt hw hP.isPiBT (hyes rfl) (fun h => False.elim (hprop h))
                (fun h => False.elim (hprop h)) hchoice.2 hi hfields

end Kernel.Proof.Nbe
