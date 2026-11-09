import Proof.Nbe.PiFootprint
import Proof.Nbe.FootprintRun

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Lambda comparison bounds application, full body inference and both subsequent conversions. -/
theorem conv_lambdas_closure_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (bodyType : Val2FootprintContract W names (Proof.Core.body_type fs))
    (conv : Scalar2FootprintContract W names (Proof.Core.conv fs))
    (convTypes : Scalar2FootprintContract W names (Proof.Core.conv_types fs)) :
    Scalar3FootprintContract W names (fun self p q x =>
      Proof.Core.conv_lambdas.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFailure.call_once
        (Proof.Core.body fs) (p, q) (self, x)) := by
  intro self p q x out call G Δ P Q A inv hp hq hx bp bq bx up uq ux n prefixes withinP withinQ withinX
  dsimp only [Proof.Core.conv_lambdas.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFailure.call_once,
    Proof.Core.body] at call
  obtain ⟨⟨r1, en1⟩, first, call⟩ := bind_eq_ok call
  obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, foot1, prefixes1, result1⟩ :=
    Val2Contract.prefixRun ih.apply ih.apply_footprint first inv hp hx bp bx up ux withinP withinX
  cases r1 with
  | Err err => cases Result.ok_injective call; exact ⟨foot1, prefixes1⟩
  | Ok b =>
    obtain ⟨B, hb, bb, ub, withinB⟩ := result1 b rfl
    obtain ⟨⟨r2, en2⟩, second, call⟩ := bind_eq_ok call
    obtain ⟨G2, Δ2, ghost2, frame2, inv2, growth2, foot2, prefixes2, result2⟩ :=
      Val2Contract.prefixRun ih.apply ih.apply_footprint second inv1 (hq.mono growth1) (hx.mono growth1)
        (frame1.depth ▸ bq) (frame1.depth ▸ bx) (ghost1.usableVal frame1 hq uq) (ghost1.usableVal frame1 hx ux)
        withinQ withinX
    have ghost02 := ghost1.trans ghost2 growth1
    have frame02 := frame1.trans frame2
    have growth02 := growth1.trans growth2
    have foot02 := foot1.trans foot2
    cases r2 with
    | Err err => cases Result.ok_injective call; exact ⟨foot02, prefixes2⟩
    | Ok c =>
      obtain ⟨C, hc, bc, uc, withinC⟩ := result2 c rfl
      have hb2 := hb.mono growth2.toStoreExtends
      have bb2 : B.Below Δ2.depth := frame2.depth ▸ bb
      have ub2 := ghost2.usableVal frame2 hb ub
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨bothLam, _, call⟩ := bind_eq_ok call
      cases bothLam with
      | true =>
        obtain ⟨foot3, prefixes3⟩ := conv en2 b c out call G2 Δ2 B C inv2 hb2 hc bb2 bc ub2 uc n prefixes2 withinB withinC
        exact ⟨foot02.trans foot3, prefixes3⟩
      | false =>
        obtain ⟨⟨r3, en3⟩, typedB, call⟩ := bind_eq_ok call
        obtain ⟨G3, Δ3, ghost3, frame3, inv3, growth3, foot3, prefixes3, result3⟩ :=
          Val2Contract.prefixRun ih.body_type bodyType typedB inv2 (hp.mono growth02) (hx.mono growth02)
            (frame02.depth ▸ bp) (frame02.depth ▸ bx) (ghost02.usableVal frame02 hp up) (ghost02.usableVal frame02 hx ux)
            withinP withinX
        have ghost03 := ghost02.trans ghost3 growth02
        have frame03 := frame02.trans frame3
        have growth03 := growth02.trans growth3
        have foot03 := foot02.trans foot3
        cases r3 with
        | Err err => cases Result.ok_injective call; exact ⟨foot03, prefixes3⟩
        | Ok tb =>
          obtain ⟨TB, htb, btb, utb, withinTB⟩ := result3 tb rfl
          obtain ⟨⟨r4, en4⟩, typedC, call⟩ := bind_eq_ok call
          obtain ⟨G4, Δ4, ghost4, frame4, inv4, growth4, foot4, prefixes4, result4⟩ :=
            Val2Contract.prefixRun ih.body_type bodyType typedC inv3 (hq.mono growth03) (hx.mono growth03)
              (frame03.depth ▸ bq) (frame03.depth ▸ bx) (ghost03.usableVal frame03 hq uq) (ghost03.usableVal frame03 hx ux)
              withinQ withinX
          have foot04 := foot03.trans foot4
          cases r4 with
          | Err err => cases Result.ok_injective call; exact ⟨foot04, prefixes4⟩
          | Ok tc =>
            obtain ⟨TC, htc, btc, utc, withinTC⟩ := result4 tc rfl
            obtain ⟨⟨r5, en5⟩, comparedTypes, call⟩ := bind_eq_ok call
            obtain ⟨foot5, prefixes5⟩ := convTypes en4 tb tc _ comparedTypes G4 Δ4 TB TC inv4 (htb.mono growth4) htc
              (frame4.depth ▸ btb) btc (ghost4.usableVal frame4 htb utb) utc n prefixes4 withinTB withinTC
            obtain ⟨G5, Δ5, ghost5, frame5, inv5, growth5, _⟩ := ih.conv_types en4 tb tc _ comparedTypes G4 Δ4 TB TC inv4
              (htb.mono growth4) htc (frame4.depth ▸ btb) btc (ghost4.usableVal frame4 htb utb) utc
            have foot05 := foot04.trans foot5
            cases r5 with
            | Err err => cases Result.ok_injective call; exact ⟨foot05, prefixes5⟩
            | Ok equal =>
              cases equal with
              | false => cases Result.ok_injective call; exact ⟨foot05, prefixes5⟩
              | true =>
                have ghost25 := ghost3.trans (ghost4.trans ghost5 growth4) growth3
                have frame25 := frame3.trans (frame4.trans frame5)
                have growth25 := growth3.trans (growth4.trans growth5)
                obtain ⟨foot6, prefixes6⟩ := conv en5 b c out call G5 Δ5 B C inv5 (hb2.mono growth25.toStoreExtends) (hc.mono growth25.toStoreExtends)
                  (frame25.depth ▸ bb2) (frame25.depth ▸ bc)
                  (ghost25.usableVal frame25 hb2 ub2) (ghost25.usableVal frame25 hc uc) n prefixes5 withinB withinC
                exact ⟨foot05.trans foot6, prefixes6⟩

end Kernel.Proof.Nbe
