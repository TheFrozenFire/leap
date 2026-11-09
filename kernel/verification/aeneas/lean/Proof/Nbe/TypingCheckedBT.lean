import Proof.Nbe.TypingBodies
import Proof.Nbe.UnderCheckedLam
import Proof.Nbe.UnderCheckedPi
import Proof.Nbe.UnderCheckedLamType

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Full value typing checks the universes and binder bodies required by each
value constructor before returning its type. -/
theorem checked_type_closure_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.checked_type_closure_call_once W names (Proof.Core.body fs) := by
  apply ValContract.variant
  intro self v out h G Δ a hinv ha hb hu
  dsimp only [Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFailure.call_once,
    Proof.Core.body] at h
  obtain ⟨view0, hview0, h⟩ := bind_eq_ok h
  obtain ⟨slot, hslot, h⟩ := bind_eq_ok h
  have ha0 := ha
  cases ha with
  | @neutral _ hd sp ch es hv hh hsp =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have he := Result.ok_injective (hview0.symm.trans hv1)
    subst view0
    have he := Result.ok_injective (hslot.symm.trans hv2)
    subst slot
    exact (ih.spine_type true).exact self hd sp out h G Δ v ch es hinv hv hh hsp hb hu
  | sort hv hl =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have he := Result.ok_injective (hview0.symm.trans hv1)
    subst view0
    have he := Result.ok_injective (hslot.symm.trans hv2)
    subst slot
    obtain ⟨allowed, hallow, h⟩ := bind_eq_ok h
    cases allowed with
    | false =>
      obtain ⟨err, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨G, Δ, GhostExtends.refl _ _, FrameGrows.refl _, hinv, EngineExtends.refl _, fun _ h => by cases h⟩
    | true =>
      have hal := levelAllowed_of_invBT W names self _ G Δ _ hinv hl hallow
      obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := (ih.value_type.exact) self v out h G Δ _ hinv ha0 hb hu
      refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun t ht => ?_⟩
      obtain ⟨T, hT, hsc, hut, hat⟩ := hq1 t ht
      refine ⟨T, hT, hsc, hut, ?_⟩
      intro Δ'' hc ho hp hs
      have hd := hat Δ'' hc ho hp hs
      obtain ⟨rfl, -⟩ := VTypeD.sort_inv hd
      apply Derives.vSortFull
      simpa only [Ctx.Allows, hp, hf1.extends_.params] using hal
  | nat hv hn =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have he := Result.ok_injective (hview0.symm.trans hv1)
    subst view0
    have he := Result.ok_injective (hslot.symm.trans hv2)
    subst slot
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := (ih.value_type.exact) self v out h G Δ _ hinv ha0 hb hu
    refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun t ht => ?_⟩
    obtain ⟨T, hT, hsc, hut, hat⟩ := hq1 t ht
    refine ⟨T, hT, hsc, hut, ?_⟩
    intro Δ'' hc ho hp hs
    have hd := hat Δ'' hc ho hp hs
    obtain ⟨_, hk, hn⟩ := VTypeD.nat_inv hd
    exact .vNat hk hn
  | str hv =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have he := Result.ok_injective (hview0.symm.trans hv1)
    subst view0
    have he := Result.ok_injective (hslot.symm.trans hv2)
    subst slot
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.string_type self v true out h G Δ _ hinv ha0 hb hu
    refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun t ht => ?_⟩
    obtain ⟨T, hT, hsc, hut, hat⟩ := hq1 t ht
    exact ⟨T, hT, hsc, hut, hat.mono fun _ ht => .vStr ht⟩
  | unused hv =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have he := Result.ok_injective (hview0.symm.trans hv1)
    subst view0
    have he := Result.ok_injective (hslot.symm.trans hv2)
    subst slot
    obtain ⟨err, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨G, Δ, GhostExtends.refl _ _, FrameGrows.refl _, hinv, EngineExtends.refl _, fun _ h => by cases h⟩
  | @lam _ dom env body σ hv henv =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have he := Result.ok_injective (hview0.symm.trans hv1)
    subst view0
    have he := Result.ok_injective (hslot.symm.trans hv2)
    subst slot
    obtain ⟨_, hrefenv, hfree⟩ := hinv.slotOriginsBT hv
    have ho : (G.termOrigin W Δ env dom).Refines (G.handles.val v) :=
      LocalOrigin.Refines.join hrefenv (termOrigin_refines hu (fun hf => hfree (Or.inl hf)))
    obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.infer self true env dom _ hc1 G Δ σ
      hinv henv hb (hrefenv _ hu) (hinv.termScopes.closures v _ hv hu).1
    cases r1 with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
    | Ok dt =>
      obtain ⟨DT, hDT, hscDT, huDT, hatDT⟩ := hq1 dt rfl
      have hatDT := hatDT.restrict ho
      obtain ⟨⟨r2, en2⟩, hc2, h⟩ := bind_eq_ok h
      obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := ih.sort_level en1 dt _ hc2 G1 Δ1 DT hi1 hDT
        (hscDT _ (hf1.depth ▸ hb)) (huDT _ (ho _ (LocalOrigin.allows_frameBT hu hf1)))
      have hg02 := hg1.trans hg2 hs1
      have hf02 := hf1.trans hf2
      have hs02 := hs1.trans hs2
      cases r2 with
      | Err err =>
        cases Result.ok_injective h
        exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ h => by cases h⟩
      | Ok l1 =>
        obtain ⟨u1, hlu1, hatu1⟩ := hq2 l1 rfl
        have hatu1 := hatu1.restrict (huDT.trans ho)
        obtain ⟨⟨r3, en3⟩, hc3, h⟩ := bind_eq_ok h
        obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ := ih.lam_domain en2 v _ hc3 G2 Δ2 _ hi2
          (ha0.mono hs02) (hf02.depth ▸ hb) (by
            change (G2.handles.val v).Allows Δ2
            rw [show G2.handles.val v = G.handles.val v from hg02.valBT ha0]
            exact LocalOrigin.allows_frameBT hu hf02)
        have hg03 := hg02.trans hg3 hs02
        have hf03 := hf02.trans hf3
        have hs03 := hs02.trans hs3
        cases r3 with
        | Err err =>
          cases Result.ok_injective h
          exact ⟨G3, Δ3, hg03, hf03, hi3, hs03, fun _ h => by cases h⟩
        | Ok d =>
          obtain ⟨D, hD, hscD, huD, hatD⟩ := hq3 d rfl
          have hov : G2.handles.val v = G.handles.val v := hg02.valBT ha0
          change (G3.handles.val d).Refines (G2.handles.val v) at huD
          rw [hov] at huD hatD
          have huD' := huD
          have hue : (G3.handles.env env).Refines (G.handles.val v) := by
            rw [hg03.envBT henv]
            exact hrefenv
          have houb : (((G3.handles.val d).join (G3.handles.env env)).join (termOrigin W Δ3 body)).Refines
              (G.handles.val v) := LocalOrigin.Refines.join (LocalOrigin.Refines.join huD' hue)
                (termOrigin_refines (LocalOrigin.allows_frameBT hu hf03) (fun hf => hfree (Or.inr hf)))
          obtain ⟨⟨r4, en4⟩, hc4, h⟩ := bind_eq_ok h
          obtain ⟨G4, Δ4, hg4, hf4, hi4, hs4, hq4⟩ := under_checked_lam_spec W names fs ih.checked_type_closure_closure_call_once
            en3 d env body _ hc4 G3 Δ3 D σ hi3 hD (henv.mono hs03)
            (hscD _ (hf03.depth ▸ hb)) (hf03.depth ▸ hb)
            (huD' _ (LocalOrigin.allows_frameBT hu hf03)) (hue _ (LocalOrigin.allows_frameBT hu hf03))
            (by rw [hf03.termLocals]; exact (hinv.termScopes.closures v _ hv hu).2)
          have hg04 := hg03.trans hg4 hs03
          have hf04 := hf03.trans hf4
          have hs04 := hs03.trans hs4
          cases r4 with
          | Err err =>
            cases Result.ok_injective h
            exact ⟨G4, Δ4, hg04, hf04, hi4, hs04, fun _ h => by cases h⟩
          | Ok l2 =>
            have hatbody := (hq4 l2 rfl).restrict houb
            have hatfull : AtOrigin G4 (G.handles.val v) Δ4 fun Δ'' =>
                VTypeD W Δ'' .full (.lam dom σ body) (.lamType D σ body) := by
              intro Δ'' hc ho hp hscope
              obtain ⟨k, BT, hfD, hfσ, hbody⟩ := hatbody Δ'' hc ho hp hscope
              have hdt := (((hatDT.grow hg2.locals).grow hg3.locals).grow hg4.locals).frameBT (hf2.trans (hf3.trans hf4))
              have hsort := ((hatu1.grow hg3.locals).grow hg4.locals).frameBT (hf3.trans hf4)
              have hdom := (hatD.grow hg4.locals).frameBT hf4
              exact .vLamFull (hdt Δ'' hc ho hp hscope) (hsort Δ'' hc ho hp hscope)
                (hdom Δ'' hc ho hp hscope) hfσ hfD hbody
            obtain ⟨⟨t, en5⟩, hc5, h⟩ := bind_eq_ok h
            cases Result.ok_injective h
            have huD4 : (G4.handles.val d).Refines (G.handles.val v) := by
              rw [hg4.valBT hD]; exact huD'
            have hue4 : (G4.handles.env env).Refines (G.handles.val v) := by
              rw [hg04.envBT henv]; exact hrefenv
            obtain ⟨G5, Δ5, hg5, hf5, hi5, hs5, hq5⟩ := pushLamType_of_invBT W names en4 d env body t en5 G4 Δ4 D σ hc5 hi4
              (hD.mono hs4) (henv.mono hs04) (hscD _ (hf04.depth ▸ hb)) (hf04.depth ▸ hb)
              (huD4 _ (LocalOrigin.allows_frameBT hu hf04)) (hue4 _ (LocalOrigin.allows_frameBT hu hf04)) (by rw [hf04.termLocals]; exact (hinv.termScopes.closures v _ hv hu).2) (hinv.termRoots.slots v _ hv).2
            obtain ⟨T, hT, hscT, hut, hat⟩ := hq5 t rfl
            have he := hat.here hi5.current
              (LocalOrigin.Refines.join (LocalOrigin.Refines.join huD4 hue4)
                (termOrigin_refines (LocalOrigin.allows_frameBT hu hf04) (fun hf => hfree (Or.inr hf))) _
                  (LocalOrigin.allows_frameBT hu (hf04.trans hf5)))
            subst T
            exact ⟨G5, Δ5, hg04.trans hg5 hs04, hf04.trans hf5, hi5, hs04.trans hs5,
              fun _ he => by
                cases he
                exact ⟨_, hT, fun k hk => hscT k ⟨hscD k hk, hk⟩,
                  hut.trans (LocalOrigin.Refines.join (LocalOrigin.Refines.join huD4 hue4)
                    (termOrigin_refines (LocalOrigin.allows_frameBT hu hf04) (fun hf => hfree (Or.inr hf)))),
                  (hatfull.grow hg5.locals).frameBT hf5⟩⟩
  | @pi _ dom env body σ hv henv =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have he := Result.ok_injective (hview0.symm.trans hv1)
    subst view0
    have he := Result.ok_injective (hslot.symm.trans hv2)
    subst slot
    obtain ⟨_, hrefenv, hfree⟩ := hinv.slotOriginsBT hv
    have ho : (G.termOrigin W Δ env dom).Refines (G.handles.val v) :=
      LocalOrigin.Refines.join hrefenv (termOrigin_refines hu (fun hf => hfree (Or.inl hf)))
    obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.infer self true env dom _ hc1 G Δ σ
      hinv henv hb (hrefenv _ hu) (hinv.termScopes.closures v _ hv hu).1
    cases r1 with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
    | Ok dt =>
      obtain ⟨DT, hDT, hscDT, huDT, hatDT⟩ := hq1 dt rfl
      have hatDT := hatDT.restrict ho
      obtain ⟨⟨r2, en2⟩, hc2, h⟩ := bind_eq_ok h
      obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := ih.sort_level en1 dt _ hc2 G1 Δ1 DT hi1 hDT
        (hscDT _ (hf1.depth ▸ hb)) (huDT _ (ho _ (LocalOrigin.allows_frameBT hu hf1)))
      have hg02 := hg1.trans hg2 hs1
      have hf02 := hf1.trans hf2
      have hs02 := hs1.trans hs2
      cases r2 with
      | Err err =>
        cases Result.ok_injective h
        exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ h => by cases h⟩
      | Ok l1 =>
        obtain ⟨u1, hlu1, hatu1⟩ := hq2 l1 rfl
        have hatu1 := hatu1.restrict (huDT.trans ho)
        obtain ⟨⟨r3, en3⟩, hc3, h⟩ := bind_eq_ok h
        obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ := ih.lam_domain en2 v _ hc3 G2 Δ2 _ hi2
          (ha0.mono hs02) (hf02.depth ▸ hb) (by
            change (G2.handles.val v).Allows Δ2
            rw [show G2.handles.val v = G.handles.val v from hg02.valBT ha0]
            exact LocalOrigin.allows_frameBT hu hf02)
        have hg03 := hg02.trans hg3 hs02
        have hf03 := hf02.trans hf3
        have hs03 := hs02.trans hs3
        cases r3 with
        | Err err =>
          cases Result.ok_injective h
          exact ⟨G3, Δ3, hg03, hf03, hi3, hs03, fun _ h => by cases h⟩
        | Ok d =>
          obtain ⟨D, hD, hscD, huD, hatD⟩ := hq3 d rfl
          have hov : G2.handles.val v = G.handles.val v := hg02.valBT ha0
          change (G3.handles.val d).Refines (G2.handles.val v) at huD
          rw [hov] at huD hatD
          have huD' := huD
          have hue : (G3.handles.env env).Refines (G.handles.val v) := by
            rw [hg03.envBT henv]
            exact hrefenv
          have houb : (((G3.handles.val d).join (G3.handles.env env)).join (termOrigin W Δ3 body)).Refines
              (G.handles.val v) := LocalOrigin.Refines.join (LocalOrigin.Refines.join huD' hue)
                (termOrigin_refines (LocalOrigin.allows_frameBT hu hf03) (fun hf => hfree (Or.inr hf)))
          obtain ⟨⟨r4, en4⟩, hc4, h⟩ := bind_eq_ok h
          obtain ⟨G4, Δ4, hg4, hf4, hi4, hs4, hq4⟩ := under_checked_pi_spec W names fs ih.checked_type_closure_closure_1_call_once
            en3 d env body _ hc4 G3 Δ3 D σ hi3 hD (henv.mono hs03)
            (hscD _ (hf03.depth ▸ hb)) (hf03.depth ▸ hb)
            (huD' _ (LocalOrigin.allows_frameBT hu hf03)) (hue _ (LocalOrigin.allows_frameBT hu hf03))
            (by rw [hf03.termLocals]; exact (hinv.termScopes.closures v _ hv hu).2)
          have hg04 := hg03.trans hg4 hs03
          have hf04 := hf03.trans hf4
          have hs04 := hs03.trans hs4
          cases r4 with
          | Err err =>
            cases Result.ok_injective h
            exact ⟨G4, Δ4, hg04, hf04, hi4, hs04, fun _ h => by cases h⟩
          | Ok l2 =>
            obtain ⟨u2, hlu2, hatbody⟩ := hq4 l2 rfl
            have hatbody := hatbody.restrict houb
            have hatfull : AtOrigin G4 (G.handles.val v) Δ4 fun Δ'' =>
                VTypeD W Δ'' .full (.pi dom σ body) (.sort (u1.imax u2)) := by
              intro Δ'' hc ho hp hscope
              obtain ⟨k, BT, hfD, hfσ, hbody, hbs⟩ := hatbody Δ'' hc ho hp hscope
              have hdt := (((hatDT.grow hg2.locals).grow hg3.locals).grow hg4.locals).frameBT (hf2.trans (hf3.trans hf4))
              have hsort := ((hatu1.grow hg3.locals).grow hg4.locals).frameBT (hf3.trans hf4)
              have hdom := (hatD.grow hg4.locals).frameBT hf4
              exact .vPiFull (hdt Δ'' hc ho hp hscope) (hsort Δ'' hc ho hp hscope)
                (hdom Δ'' hc ho hp hscope) hfσ hfD hbody hbs
            obtain ⟨⟨l, u'⟩, hc5, h⟩ := bind_eq_ok h
            obtain ⟨hi5, hs5, hlu⟩ := (universeConstructors_of_invBT W names).2 en4 l1 l2 l u' G4 Δ4 u1 u2 hc5 hi4
              (hs4.lvl (hs3.lvl hlu1)) hlu2
            obtain ⟨⟨t, en6⟩, hc6, h⟩ := bind_eq_ok h
            cases Result.ok_injective h
            obtain ⟨G6, Δ6, hg6, hf6, hi6, hs6, hq6⟩ := sortValue_of_invBT W names _ l t en6 G4 Δ4 _ hc6 hi5 hlu
            obtain ⟨T, hT, hscT, hut, hat⟩ := hq6 t rfl
            have he := hat.here hi6.current trivial
            subst T
            exact ⟨G6, Δ6, hg04.trans hg6 (hs04.trans hs5), hf04.trans hf6, hi6, hs04.trans (hs5.trans hs6),
              fun _ he => by
                cases he
                exact ⟨_, hT, fun k _ => hscT k trivial, hut.trans (LocalOrigin.Refines.independent _),
                  (hatfull.grow hg6.locals).frameBT hf6⟩⟩
  | @lamType _ d env body D σ hv hd henv =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have he := Result.ok_injective (hview0.symm.trans hv1)
    subst view0
    have he := Result.ok_injective (hslot.symm.trans hv2)
    subst slot
    obtain ⟨_, hod, _, _⟩ := hinv.slotOriginsBT hv
    obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := (ih.checked_type.exact) self d _ hc1 G Δ D hinv hd hb.1 (hod _ hu)
    cases r1 with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
    | Ok dt =>
      obtain ⟨DT, hDT, hscDT, huDT, hatDT⟩ := hq1 dt rfl
      have hatDT := hatDT.restrict hod
      obtain ⟨⟨r2, en2⟩, hc2, h⟩ := bind_eq_ok h
      obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := ih.sort_level en1 dt _ hc2 G1 Δ1 DT hi1 hDT
        (hscDT _ (hf1.depth ▸ hb.1)) (huDT _ (hod _ (LocalOrigin.allows_frameBT hu hf1)))
      have hg02 := hg1.trans hg2 hs1
      have hf02 := hf1.trans hf2
      have hs02 := hs1.trans hs2
      cases r2 with
      | Err err =>
        cases Result.ok_injective h
        exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ h => by cases h⟩
      | Ok l1 =>
        obtain ⟨u1, hlu1, hatu1⟩ := hq2 l1 rfl
        have hatu1 := hatu1.restrict (huDT.trans hod)
        have hod2 : (G2.handles.val d).Refines (G.handles.val v) := by rw [hg02.valBT hd]; exact hod
        obtain ⟨⟨r3, en3⟩, hc3, h⟩ := bind_eq_ok h
        obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ := under_checked_lam_type_spec W names fs ih.checked_type_closure_closure_2_call_once
          en2 d v _ hc3 G2 Δ2 D σ body hi2 (hd.mono hs02) (ha0.mono hs02)
          (hf02.depth ▸ hb.1) (hf02.depth ▸ hb.2)
          (hod2 _ (LocalOrigin.allows_frameBT hu hf02)) (by
            change (G2.handles.val v).Allows Δ2
            rw [show G2.handles.val v = G.handles.val v from hg02.valBT ha0]
            exact LocalOrigin.allows_frameBT hu hf02)
        have hg03 := hg02.trans hg3 hs02
        have hf03 := hf02.trans hf3
        have hs03 := hs02.trans hs3
        cases r3 with
        | Err err =>
          cases Result.ok_injective h
          exact ⟨G3, Δ3, hg03, hf03, hi3, hs03, fun _ h => by cases h⟩
        | Ok l2 =>
          obtain ⟨u2, hlu2, hatbody⟩ := hq3 l2 rfl
          have hopair : (G2.pairOrigin v d).Refines (G.handles.val v) := by
            apply LocalOrigin.Refines.join
            · rw [hg02.valBT ha0]; exact LocalOrigin.Refines.refl _
            · exact hod2
          have hatbody := hatbody.restrict hopair
          have hatfull : AtOrigin G3 (G.handles.val v) Δ3 fun Δ'' =>
              VTypeD W Δ'' .full (.lamType D σ body) (.sort (u1.imax u2)) := by
            intro Δ'' hc ho hp hscope
            obtain ⟨k, B, BT, hfD, hfσ, hinst, hbt, hbs⟩ := hatbody Δ'' hc ho hp hscope
            have hdt := ((hatDT.grow hg2.locals).grow hg3.locals).frameBT (hf2.trans hf3)
            have hsort := (hatu1.grow hg3.locals).frameBT hf3
            exact .vLamTypeFull (hdt Δ'' hc ho hp hscope) (hsort Δ'' hc ho hp hscope) hfD hfσ hinst hbt hbs
          obtain ⟨⟨l, u'⟩, hc4, h⟩ := bind_eq_ok h
          obtain ⟨hi4, hs4, hlu⟩ := (universeConstructors_of_invBT W names).2 en3 l1 l2 l u' G3 Δ3 u1 u2 hc4 hi3 (hs3.lvl hlu1) hlu2
          obtain ⟨⟨t, en5⟩, hc5, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          obtain ⟨G5, Δ5, hg5, hf5, hi5, hs5, hq5⟩ := sortValue_of_invBT W names _ l t en5 G3 Δ3 _ hc5 hi4 hlu
          obtain ⟨T, hT, hscT, hut, hat⟩ := hq5 t rfl
          have he := hat.here hi5.current trivial
          subst T
          exact ⟨G5, Δ5, hg03.trans hg5 (hs03.trans hs4), hf03.trans hf5, hi5, hs03.trans (hs4.trans hs5),
            fun _ he => by
              cases he
              exact ⟨_, hT, fun k _ => hscT k trivial, hut.trans (LocalOrigin.Refines.independent _),
                (hatfull.grow hg5.locals).frameBT hf5⟩⟩

end Kernel.Proof.Nbe
