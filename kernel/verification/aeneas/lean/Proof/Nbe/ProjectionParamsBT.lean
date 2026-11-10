import Proof.Nbe.ProjectionFieldsBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1000000000000000
set_option maxSynthPendingDepth 128

/-- Constructor parameter traversal retains the exact pending instantiation and
then starts field traversal at zero. -/
theorem projection_type_loop0_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.projection_type_loop0 W names (Proof.Core.body fs) := by
  intro iter self s st n i check st1 sn ls sp params indices ctors i1 v i2 params1 indices1 b reflexive nested v1 b1 b2 identity prop ty type_args s1 s2 s3 e s4 s5 e1 s6 s7 e2 s8 s9 e3 out h G Δ S key o tc As hi hS hscS hos hk hu ht hargs hnm
  dsimp only [Proof.Core.projection_type_loop0, Proof.Core.body] at h
  obtain ⟨⟨next, iter1⟩, hn, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hn
  split at hn
  · rename_i hlt
    cases Result.ok_injective hn
    rw [List.drop_eq_getElem_cons (by simpa [Slice.len] using hlt)] at hargs
    cases hargs with
    | @cons a A rest As hA hAs =>
      obtain ⟨ha, hscA, hoa⟩ := hA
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
        obtain ⟨⟨r3, en2⟩, hc2, hr⟩ := bind_eq_ok hr
        have hoa1 := hoa
        rw [← hg1.valBT ha] at hoa1
        obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := pi_apply_stateBT ih hc2 hi1 hP hscP hop hcap hscTerms
          (ha.mono hs1) hscA hoa1 (hf1.depth ▸ hk) (LocalOrigin.allows_frameBT hu hf1)
        have hg02 := hg1.trans hg2 hs1
        have hf02 := hf1.trans hf2
        have hs02 := hs1.trans hs2
        cases r3 with
        | Err err =>
          cases Result.ok_injective hr
          cases Result.ok_injective h
          exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ h => by cases h⟩
        | Ok ty' =>
          cases Result.ok_injective hr
          obtain ⟨tc', ht', hatInst⟩ := hq2 ty' rfl
          obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ := ih.projection_type_loop0 _ en2 s st n i check st1 sn ls sp params indices ctors i1 v i2 params1 indices1 b reflexive nested v1 b1 b2 identity prop ty' type_args s1 s2 s3 e s4 s5 e1 s6 s7 e2 s8 s9 e3 out h
            G2 Δ2 S key o tc' As hi2 (hS.mono hs02) hscS
            (by rw [hg02.valBT hS]; exact hos) (hf02.depth ▸ hk)
            (LocalOrigin.allows_frameBT hu hf02) ht' (hAs.imp (fun a A ⟨ha, hsc, ho⟩ =>
              ⟨ha.mono hs02, hsc, by rw [hg02.valBT ha]; exact ho⟩)) (hnm.imp fun _ h => hs02.cname h)
          have hpi := (hatP.growPredBT (hg2.trans hg3 hs2).locals (fun _ _ hf h => by
            obtain ⟨T, hm, hw⟩ := h
            exact ⟨T, hm.locals_mono hf, hw.locals_mono hf⟩)).frameBT (hf2.trans hf3)
          have hinst := (hatInst.growPredBT hg3.locals (fun _ _ hf h => h.locals_mono hf)).frameBT hf3
          refine ⟨G3, Δ3, hg02.trans hg3 hs02, hf02.trans hf3, hi3, hs02.trans hs3, fun d hd => ?_⟩
          obtain ⟨D, hD, hscD, hod, hatD⟩ := hq3 d hd
          refine ⟨D, hD, hscD, hod, fun Δ'' hc ho hp hs => ?_⟩
          obtain ⟨T, hm, hw⟩ := hpi Δ'' hc ho hp hs
          obtain ⟨U, V, hm', hargs', hfields⟩ := hatD Δ'' hc ho hp hs
          exact ⟨T, V, hm, .instCons hw hP.isPiBT ((hinst Δ'' hc ho hp hs).materializes hm') hargs', hfields⟩
  · rename_i hge
    cases Result.ok_injective hn
    have hempty : iter.slice.val.drop iter.i = [] := List.drop_eq_nil_iff.mpr (by simpa [Slice.len] using Nat.le_of_not_gt hge)
    rw [hempty] at hargs
    cases hargs
    obtain ⟨res, hc, h⟩ := bind_eq_ok h
    have hpost := ih.projection_type_loop0_loop0 ⟨0#u32, i⟩ self s st n i check st1 sn ls sp params indices ctors i1 v i2 params1 indices1 b reflexive nested v1 b1 b2 identity prop ty type_args s2 s3 e s4 s5 e1 s6 s7 e2 s8 s9 e3 self.nodes self.meta self.env res hc
      G Δ S key o tc hi hS hscS hos hk hu ht rfl (by simp) hnm
    have heq : res = out := by cases res <;> exact Result.ok_injective h
    subst res
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hpost
    refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun d hd => ?_⟩
    obtain ⟨D, hD, hscD, hod, hatD⟩ := hq1 d hd
    refine ⟨D, hD, hscD, hod, hatD.mono ?_⟩
    intro Δ'' hfields
    obtain ⟨T, U, P, hm, hf, hw, hp, hd, hg⟩ := hfields
    exact ⟨T, T, hm, .instNil, T, U, P, rfl, hf, hw, hp, hd, hg⟩

end Kernel.Proof.Nbe
