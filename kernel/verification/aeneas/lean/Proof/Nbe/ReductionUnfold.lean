import Proof.Nbe.ReductionStepBody

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Unfolding dispatches native arithmetic or evaluates and applies the definition body. -/
theorem unfold_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (helims : NeedsBR.ApplyElimsSpec W names fs) :
    Contract.unfold W names (Proof.Core.body fs) := by
  intro self v n levels sp out h G Δ us es hinv hv ha hb hu
  obtain ⟨_, _, heq, hh, hsp⟩ := reads_neutral hv ha
  obtain ⟨rfl, rfl⟩ := CVal.neutral.inj heq
  cases hh with
  | const hnm hus =>
    dsimp only [Proof.Core.unfold, Proof.Core.body] at h
    obtain ⟨⟨r, en1⟩, hnat, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, hq1⟩ :=
      ih.native_arithmetic self n levels sp _ hnat G Δ v us .Definition es hinv rfl hv ha hb hu
    cases r with
    | Err err =>
      dsimp! at h
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, fun _ hv => by cases hv⟩
    | Ok opt =>
      cases opt with
      | some result =>
        dsimp! at h
        cases Result.ok_injective h
        exact ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, hq1⟩
      | none =>
        dsimp! at h
        obtain ⟨⟨r2, en2⟩, hdef, h⟩ := bind_eq_ok h
        obtain ⟨G2, Δ2, hg2, hfg2, hinv2, hx2, hq2⟩ :=
          ih.definition en1 n levels _ hdef G1 Δ1 us hinv1 (hx1.lvls hus)
        have hg12 := hg1.trans hg2 hx1
        have hfg12 := hfg1.trans hfg2
        have hx12 := hx1.trans hx2
        cases r2 with
        | Err err =>
          dsimp! at h
          cases Result.ok_injective h
          exact ⟨G2, Δ2, hg12, hfg12, hinv2, hx12, fun _ hv => by cases hv⟩
        | Ok opt2 =>
          cases opt2 with
          | none =>
            dsimp! at h
            cases Result.ok_injective h
            exact ⟨G2, Δ2, hg12, hfg12, hinv2, hx12, fun opt hop _ hr => by cases hop; cases hr⟩
          | some head =>
            dsimp! at h
            obtain ⟨view, hview, h⟩ := bind_eq_ok h
            cases Result.ok_injective hview
            obtain ⟨els, hels, h⟩ := bind_eq_ok h
            simp only [smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref, bind_ok] at h
            obtain ⟨⟨r3, en3⟩, happ, h⟩ := bind_eq_ok h
            obtain ⟨B, hB, hscB, huB, hatB⟩ := hq2 (some head) rfl head rfl
            have hsorig := hinv.handles.slotVal hv
            obtain ⟨node, hn⟩ := Option.isSome_iff_exists.mp hsorig.1
            have hsporig : (G2.handles.spine sp).Refines (G.handles.val v) := by
              rw [hg12.spines sp node hn]
              exact hsorig.2.1
            have hrels := elims_spec (hsp.mono hx12.toStoreExtends) hels
            have horigs := elims_origins hinv2.handles (hsp.mono hx12.toStoreExtends) hsporig hels
            obtain ⟨G3, Δ3, hg3, hfg3, hinv3, hx3, hq3⟩ :=
              helims en2 head _ _ happ G2 Δ2 B es (CVal.neutral (.const n us .Definition) es).Below
                (G.handles.val v) hinv2 hB hrels (fun k _ => hscB k trivial)
                (fun _ hk => hk.2) (huB.trans (LocalOrigin.Refines.independent _)) horigs
                (by rw [hfg12.depth]; exact hb) (hfg12.usable hu)
            cases r3 with
            | Err err =>
              repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc,
                core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once] at h)
              cases Result.ok_injective h
              exact ⟨G3, Δ3, hg12.trans hg3 hx12, hfg12.trans hfg3, hinv3, hx12.trans hx3,
                fun _ hv => by cases hv⟩
            | Ok result =>
              repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc,
                core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once] at h)
              cases Result.ok_injective h
              obtain ⟨C, hC, hscC, huC, hatC⟩ := hq3 result rfl
              have hatB' : AtOrigin G3 (G.handles.val v) Δ3 (fun d => DefinitionD W d n us B) := by
                intro d hc ho hp hs
                obtain ⟨di, value, hints, hd, hk, hsafe, hlen, hev⟩ :=
                  hatB (d.restrictTo G2.locals) rfl trivial
                    (hp.trans hfg3.extends_.params) (hs.trans hfg3.scope)
                refine ⟨di, value, hints, hd, hk, hsafe, hlen, hev.locals_mono ⟨rfl, ?_⟩⟩
                intro i l hl
                rw [hc]
                exact hg3.locals _ _ _ hl
              refine ⟨G3, Δ3, hg12.trans hg3 hx12, hfg12.trans hfg3, hinv3, hx12.trans hx3,
                fun opt hop r hr => ?_⟩
              cases hop
              cases hr
              refine ⟨C, hC, hscC, huC, fun d hc ho hp hs => ?_⟩
              obtain ⟨di, value, hints, hd, hk, hsafe, hlen, hev⟩ := hatB' d hc ho hp hs
              exact .stepDelta hd hk hsafe hlen hev (hatC d hc ho hp hs)

end Kernel.Proof.Nbe
