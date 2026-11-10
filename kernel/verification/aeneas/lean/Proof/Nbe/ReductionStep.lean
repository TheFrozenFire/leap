import Proof.Nbe.ReductionFields
import Proof.Nbe.ReductionSpines

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A neutral slot's code has the readings of its actual head and spine. -/
theorem reads_neutral {R : Rd} {v head sp a}
    (hs : R.slotVal v = some (.Neutral head sp)) (ha : ReadsVal R v a) :
    ∃ ch es, a = .neutral ch es ∧ Reads R .head head ch ∧ Reads R .spine sp es := by
  cases ha with
  | neutral hv hh he => rw [hs] at hv; cases hv; exact ⟨_, _, rfl, hh, he⟩
  | _ => simp_all

/-- Slot origins can be read without exposing the slot's memo fields. -/
theorem HandlesOK.slotVal {W H R v x} (h : HandlesOK W H R) (hs : R.slotVal v = some x) :
    SlotOrigins W H R v x := by
  obtain ⟨slot, hs, he⟩ := Option.map_eq_some_iff.mp hs
  exact he ▸ h.slots v slot hs

/-- The step callback derives local unfolding and dispatches constant reductions. -/
theorem step_closure_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (helims : NeedsBR.ApplyElimsSpec W names fs) :
    Contract.step_closure_call_once W names (Proof.Core.body fs) := by
  intro head sp v self out h G Δ a hinv hv ha hb hu
  obtain ⟨ch, es, rfl, hh, hsp⟩ := reads_neutral hv ha
  dsimp only [Proof.Core.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultOptionVFailure.call_once,
    Proof.Core.body] at h
  cases head with
  | Var k ty =>
    dsimp! at h
    cases Result.ok_injective h
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hinv, EngineExtends.refl _,
      fun _ he _ he' => by cases he; cases he'⟩
  | Local lid =>
    cases hh with
    | @loc _ info T hi hT =>
      dsimp! at h
      simp only [lift, bind_ok] at h
      obtain ⟨li, hli, h⟩ := bind_eq_ok h
      have hli' := vec_index hli
      rw [U32.cast_Usize_val_eq, hi] at hli'
      cases hli'
      cases he : info.value with
      | none =>
        simp only [he] at h
        try dsimp! at h
        cases Result.ok_injective h
        exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hinv, EngineExtends.refl _,
          fun _ he _ he' => by cases he; cases he'⟩
      | some value =>
        simp only [he] at h
        try dsimp! at h
        obtain ⟨⟨r, en1⟩, hev, h⟩ := bind_eq_ok h
        have href : (G.termOrigin W Δ nbe.ROOT value).Refines (G.handles.val v) := by
          unfold Ghost.termOrigin
          rw [hinv.handles.root]
          exact termOrigin_refines hu (fun _ => hinv.handles.localHeads v lid sp hv)
        obtain ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, hq1⟩ :=
          ih.eval self nbe.ROOT value _ hev G Δ (.mk id []) hinv hinv.store.root
            trivial (hinv.handles.root_usable G rfl Δ) (by
              obtain ⟨info', hi', hb'⟩ := hinv.termScopes.localHeads v lid sp hv hu
              rw [hi] at hi'; cases hi'
              exact (hinv.prefixes.locals lid.val info hi).choose_spec.2.2.2 value he |>.mono (by omega))
        cases r with
        | Err err =>
          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc, core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once] at h)
          cases Result.ok_injective h
          exact ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, fun _ he => by cases he⟩
        | Ok hval =>
          obtain ⟨B, hB, hscB, huB, hatB⟩ := hq1 hval rfl
          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc, core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once] at h)
          obtain ⟨view, hview, h⟩ := bind_eq_ok h
          cases Result.ok_injective hview
          obtain ⟨els, hels, h⟩ := bind_eq_ok h
          simp only [smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref, bind_ok] at h
          obtain ⟨⟨r2, en2⟩, happ, h⟩ := bind_eq_ok h
          have hsorig := hinv.handles.slotVal hv
          obtain ⟨node, hn⟩ := Option.isSome_iff_exists.mp hsorig.1
          have hsporig : (G1.handles.spine sp).Refines (G.handles.val v) := by
            rw [hg1.spines sp node hn]
            exact hsorig.2.1
          have hrels := elims_spec (hsp.mono hx1.toStoreExtends) hels
          have horigs := elims_origins hinv1.handles (hsp.mono hx1.toStoreExtends) hsporig hels
          have hkey : (CVal.neutral (.loc lid.val info.index.val T info.value) es).Below Δ1.depth := by
            rw [hfg1.depth]; exact hb
          obtain ⟨G2, Δ2, hg2, hfg2, hinv2, hx2, hq2⟩ :=
            helims en1 hval _ _ happ G1 Δ1 B es
              (CVal.neutral (.loc lid.val info.index.val T info.value) es).Below
              (G.handles.val v) hinv1 hB hrels (fun k _ => hscB k trivial)
              (fun _ hk => hk.2) (huB.trans href) horigs hkey (hfg1.usable hu)
          cases r2 with
          | Err err =>
            repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc, core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once] at h)
            cases Result.ok_injective h
            exact ⟨G2, Δ2, hg1.trans hg2 hx1, hfg1.trans hfg2, hinv2, hx1.trans hx2,
              fun _ he => by cases he⟩
          | Ok result =>
            repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc, core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once] at h)
            cases Result.ok_injective h
            obtain ⟨C, hC, hscC, huC, hatC⟩ := hq2 result rfl
            have hatB' := ((hatB.restrict href).grow hg2.locals).frameGrows hfg2
            refine ⟨G2, Δ2, hg1.trans hg2 hx1, hfg1.trans hfg2, hinv2, hx1.trans hx2,
              fun opt hop r hr => ?_⟩
            cases hop
            cases hr
            refine ⟨C, hC, hscC, huC, fun d hc ho hps hss => ?_⟩
            exact .stepLocal (hatB' d hc ho hps hss) (hatC d hc ho hps hss)
  | Const n levels cls =>
    cases hh with
    | const hnm hus =>
      cases cls <;> dsimp! at h
      all_goals first
        | exact ih.unfold self v n levels sp out h G Δ _ es hinv hv ha hb hu
        | exact ih.iota self n levels sp out h G Δ v _ _ es hinv rfl hv ha hb hu
        | exact ih.quot self n levels sp out h G Δ v _ _ es hinv (Or.inl rfl) hv ha hb hu
        | exact ih.quot self n levels sp out h G Δ v _ _ es hinv (Or.inr rfl) hv ha hb hu
        | (cases Result.ok_injective h
           exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hinv, EngineExtends.refl _,
             fun _ he _ he' => by cases he; cases he'⟩)

end Kernel.Proof.Nbe
