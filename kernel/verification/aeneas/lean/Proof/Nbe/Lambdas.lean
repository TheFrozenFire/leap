import Proof.Nbe.LambdaClosure
import Proof.Nbe.NeedsBC
import Proof.Nbe.UnderLambda

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Lambda conversion compares domains and applied bodies, retaining full
 body-type evidence; errors and negative verdicts preserve the invariant. -/
theorem conv_lambdas_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.conv_lambdas W names (Proof.Core.body fs) := by
  intro self x y out h G Δ a b hi hx hy hba hbb hux huy hpa hpb
  obtain ⟨dA, σA, bA, rfl⟩ := (isLam_iff a).mp hpa
  obtain ⟨dB, σB, bB, rfl⟩ := (isLam_iff b).mp hpb
  dsimp only [Proof.Core.conv_lambdas, Proof.Core.body] at h
  obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.lam_domain self x _ hc1 G Δ _ hi hx hba hux
  cases r1 with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr⟩
  | Ok dx =>
    obtain ⟨D, hd, hscD, huD, hatD⟩ := hq1 dx rfl
    obtain ⟨⟨r2, en2⟩, hc2, h⟩ := bind_eq_ok h
    obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := ih.lam_domain en1 y _ hc2 G1 Δ1 _ hi1
      (hy.mono hs1) (by rw [hf1.depth]; exact hbb) (hg1.usableVal hf1 hy huy)
    have hg02 := hg1.trans hg2 hs1
    have hf02 := hf1.trans hf2
    have hs02 := hs1.trans hs2
    cases r2 with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ hr => by cases hr⟩
    | Ok dy =>
      obtain ⟨E, he, hscE, huE, hatE⟩ := hq2 dy rfl
      obtain ⟨yv, hyv⟩ := Option.isSome_iff_exists.mp (Reads.isSome hy)
      rw [hg1.vals y yv hyv] at huE hatE
      obtain ⟨dv, hdv⟩ := Option.isSome_iff_exists.mp (Reads.isSome hd)
      have huD2 : UsableBy (G.handles.val x) (G2.handles.val dx) := by
        rw [hg2.vals dx dv hdv]; exact huD
      obtain ⟨⟨r3, en3⟩, hc3, h⟩ := bind_eq_ok h
      obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ := ih.conv en2 dx dy _ hc3 G2 Δ2 D E hi2
        (hd.mono hs2) he (by rw [hf02.depth]; exact hscD Δ.depth hba)
        (by rw [hf02.depth]; exact hscE Δ.depth hbb)
        (huD2 Δ2 (hf02.allows hux)) (huE Δ2 (hf02.allows huy))
      have hg03 := hg02.trans hg3 hs02
      have hf03 := hf02.trans hf3
      have hs03 := hs02.trans hs3
      cases r3 with
      | Err err =>
        cases Result.ok_injective h
        exact ⟨G3, Δ3, hg03, hf03, hi3, hs03, fun _ hr => by cases hr⟩
      | Ok equal =>
        cases equal with
        | false =>
          cases Result.ok_injective h
          exact ⟨G3, Δ3, hg03, hf03, hi3, hs03, fun _ hr ht => by cases hr; cases ht⟩
        | true =>
          obtain ⟨G4, Δ4, hg4, hf4, hi4, hs4, hq4⟩ :=
            under_lambda_spec W names fs ih.conv_lambdas_closure_call_once en3 dx x y out h G3 Δ3 _ _ D E hi3
              (hx.mono hs03) (hy.mono hs03) (hd.mono (hs2.trans hs3))
              (by rw [hf03.depth]; exact hba) (by rw [hf03.depth]; exact hbb)
              (by rw [hf03.depth]; exact hscD Δ.depth hba)
              (by rw [hf03.depth]; exact hscE Δ.depth hbb)
              (hg03.usableVal hf03 hx hux) (hg03.usableVal hf03 hy huy)
              (hg3.usableVal hf3 (hd.mono hs2) (huD2 Δ2 (hf02.allows hux))) hpa hpb
          have hol := LocalOrigin.Refines.join_left (G.handles.val x) (G.handles.val y)
          have hor := LocalOrigin.Refines.join_right hux huy
          have hdoms : (G2.pairOrigin dx dy).Refines (G.pairOrigin x y) :=
            LocalOrigin.Refines.join (huD2.trans hol) (huE.trans hor)
          obtain ⟨xv, hxv⟩ := Option.isSome_iff_exists.mp (Reads.isSome hx)
          have hdom3 : (G3.handles.val dx).Refines (G.pairOrigin x y) := by
            rw [hg3.vals dx dv (hs2.vals dx dv hdv)]
            exact huD2.trans hol
          have hcaptures : ((G3.pairOrigin x y).join (G3.handles.val dx)).Refines (G.pairOrigin x y) := by
            have hpairs : G3.pairOrigin x y = G.pairOrigin x y := by
              simp only [Ghost.pairOrigin, hg03.vals x xv hxv, hg03.vals y yv hyv]
            rw [hpairs]
            exact LocalOrigin.Refines.join (LocalOrigin.Refines.refl _) hdom3
          refine ⟨G4, Δ4, hg03.trans hg4 hs03, hf03.trans hf4, hi4, hs03.trans hs4, ?_⟩
          intro verdict hr hv
          have hbodies := (hq4 verdict hr hv).restrict hcaptures
          have hd0 := ((((hatD.evidence trivial).grow hg2.locals).grow hg3.locals).grow hg4.locals).restrict hol
          have he0 := (((hatE.evidence trivial).grow hg3.locals).grow hg4.locals).restrict hor
          have hdc := (((hq3 true rfl rfl).conversionEvidence).grow hg4.locals).restrict hdoms
          intro Δ'' hcur ho hps hscope
          obtain ⟨k, B, C, hfa, hfb, hfD, hfE, hiB, hiC, hBodies, hcBC⟩ := hbodies Δ'' hcur ho hps hscope
          obtain ⟨dirD, hdForward, hdReverse⟩ := ConvD.oriented (hdc Δ'' hcur ho)
          obtain ⟨dirB, hbForward, hbReverse⟩ := ConvD.oriented hcBC
          exact .inl (.convLam (dirD := dirD) (dirB := dirB) (hd0 Δ'' hcur ho) (he0 Δ'' hcur ho) hdForward hdReverse
            hfa hfb hfD hfE hiB hiC hBodies hbForward hbReverse)

end Kernel.Proof.Nbe
