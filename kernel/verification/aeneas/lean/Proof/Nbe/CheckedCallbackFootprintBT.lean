import Proof.Nbe.BinderFootprintBT
import Proof.Nbe.StringTypeFootprintBT
import Proof.Nbe.TypingCheckedBT
import Proof.Nbe.SpineFootprintBT
import Proof.Nbe.SortPrimitiveBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Full value checking retains the input's local prefix through spine and binder checking. -/
theorem checked_type_closure_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (infer : InferFootprintContract W names (Proof.Core.infer fs))
    (value : ValFootprintContract W names (Proof.Core.value_type fs))
    (checked : ValFootprintContract W names (Proof.Core.checked_type fs))
    (string : StringTypeFootprintContractBT W names (Proof.Core.string_type fs))
    (spine : SpineTypeFootprintContractBT W names true (fun self h sp => Proof.Core.spine_type fs self h sp true))
    (lamBinder : InferBinderFootprintContract W names (fun en env body x =>
      Proof.Core.checked_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once fs (env, body) (en, x)))
    (piBinder : InferLevelBinderFootprintContract W names (fun en env body x =>
      Proof.Core.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Failure.call_once fs (env, body) (en, x)))
    (typeBinder : ValueBinderLevelFootprintContract W names (fun en p x =>
      Proof.Core.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once fs p (en, x))) :
    ValFootprintContract W names (fun self v =>
      Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFailure.call_once
        (Proof.Core.body fs) v self) := by
  intro self v out call G Δ a inv read below usable n prefixes within
  obtain ⟨Gout, Δout, _, _, invout, _, _⟩ := checked_type_closure_body W names fs ih self v out call G Δ a inv read below usable
  have finish : LocalFootprint n self out.2 →
      (∀ t, out.1 = .Ok t → PrefixValReads W n (Rd.ofEngine names out.2) t) → PrefixPost W names n self out :=
    fun foot bounded => ⟨foot, invout.prefixes, bounded⟩
  dsimp only [Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFailure.call_once,
    Proof.Core.body] at call
  obtain ⟨view0, viewed, call⟩ := bind_eq_ok call
  obtain ⟨slot, slotted, call⟩ := bind_eq_ok call
  have read0 := read
  cases read with
  | @neutral _ head sp ch es hv hh hsp =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have eq := Result.ok_injective (viewed.symm.trans hv1)
    subst view0
    have eq := Result.ok_injective (slotted.symm.trans hv2)
    subst slot
    exact spine self head sp out call G Δ v ch es inv hv hh hsp below usable n prefixes within
  | sort hv hl =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have eq := Result.ok_injective (viewed.symm.trans hv1)
    subst view0
    have eq := Result.ok_injective (slotted.symm.trans hv2)
    subst slot
    obtain ⟨allowed, _, call⟩ := bind_eq_ok call
    cases allowed with
    | false =>
      obtain ⟨err, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact ⟨.refl _ _, prefixes, fun _ h => by cases h⟩
    | true => exact value self v out call G Δ _ inv read0 below usable n prefixes within
  | nat hv hn =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have eq := Result.ok_injective (viewed.symm.trans hv1)
    subst view0
    have eq := Result.ok_injective (slotted.symm.trans hv2)
    subst slot
    exact value self v out call G Δ _ inv read0 below usable n prefixes within
  | str hv =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have eq := Result.ok_injective (viewed.symm.trans hv1)
    subst view0
    have eq := Result.ok_injective (slotted.symm.trans hv2)
    subst slot
    exact string true self v out call G Δ _ inv read0 usable n prefixes
  | unused hv =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have eq := Result.ok_injective (viewed.symm.trans hv1)
    subst view0
    have eq := Result.ok_injective (slotted.symm.trans hv2)
    subst slot
    obtain ⟨err, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨.refl _ _, prefixes, fun _ h => by cases h⟩
  | @lam _ dom env body σ hv henv =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have eq := Result.ok_injective (viewed.symm.trans hv1)
    subst view0
    have eq := Result.ok_injective (slotted.symm.trans hv2)
    subst slot
    obtain ⟨_, originEnv, free⟩ := inv.slotOriginsBT hv
    have originTerm : (G.termOrigin W Δ env dom).Refines (G.handles.val v) :=
      LocalOrigin.Refines.join originEnv (termOrigin_refines usable (fun h => free (Or.inl h)))
    obtain ⟨⟨r1, en1⟩, inferred, call⟩ := bind_eq_ok call
    obtain ⟨foot1, prefixes1, bound1⟩ := infer true self env dom _ inferred G Δ σ inv henv below
      (originEnv _ usable) (inv.termScopes.closures v _ hv usable).1 n prefixes within.1 within.2.1
    obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, result1⟩ := ih.infer self true env dom _ inferred G Δ σ inv henv below
      (originEnv _ usable) (inv.termScopes.closures v _ hv usable).1
    cases r1 with
    | Err err =>
      cases Result.ok_injective call
      exact ⟨foot1, prefixes1, fun _ h => by cases h⟩
    | Ok dt =>
      obtain ⟨DT, hDT, scopeDT, originDT, _⟩ := result1 dt rfl
      obtain ⟨DT', hDT', withinDT⟩ := bound1 dt rfl
      cases Reads.functional hDT' hDT
      obtain ⟨⟨r2, en2⟩, sorted, call⟩ := bind_eq_ok call
      obtain ⟨foot2, prefixes2⟩ := ih.sort_level_footprint en1 dt _ sorted G1 Δ1 DT inv1 hDT
        (scopeDT _ (frame1.depth ▸ below)) (originDT _ (originTerm _ (frame1.usable usable))) n prefixes1 withinDT
      obtain ⟨G2, Δ2, ghost2, frame2, inv2, growth2, result2⟩ := ih.sort_level en1 dt _ sorted G1 Δ1 DT inv1 hDT
        (scopeDT _ (frame1.depth ▸ below)) (originDT _ (originTerm _ (frame1.usable usable)))
      have ghost02 := ghost1.trans ghost2 growth1
      have frame02 := frame1.trans frame2
      have growth02 := growth1.trans growth2
      cases r2 with
      | Err err =>
        cases Result.ok_injective call
        exact ⟨foot1.trans foot2, prefixes2, fun _ h => by cases h⟩
      | Ok l1 =>
        obtain ⟨u1, hl1, _⟩ := result2 l1 rfl
        obtain ⟨⟨r3, en3⟩, domain, call⟩ := bind_eq_ok call
        have useV2 : G2.UsableVal Δ2 v := by
          change (G2.handles.val v).Allows Δ2
          rw [ghost02.valBT read0]
          exact frame02.usable usable
        obtain ⟨foot3, prefixes3, bound3⟩ := ih.lam_domain_footprint en2 v _ domain G2 Δ2 _ inv2
          (read0.mono growth02) (frame02.depth ▸ below) useV2 n prefixes2 within
        obtain ⟨G3, Δ3, ghost3, frame3, inv3, growth3, result3⟩ := ih.lam_domain en2 v _ domain G2 Δ2 _ inv2
          (read0.mono growth02) (frame02.depth ▸ below) useV2
        have ghost03 := ghost02.trans ghost3 growth02
        have frame03 := frame02.trans frame3
        have growth03 := growth02.trans growth3
        cases r3 with
        | Err err =>
          cases Result.ok_injective call
          exact ⟨(foot1.trans foot2).trans foot3, prefixes3, fun _ h => by cases h⟩
        | Ok d =>
          obtain ⟨D, hD, scopeD, originD, _⟩ := result3 d rfl
          obtain ⟨D', hD', withinD⟩ := bound3 d rfl
          cases Reads.functional hD' hD
          have useV3 : G3.UsableVal Δ3 v := by
            change (G3.handles.val v).Allows Δ3
            rw [ghost03.valBT read0]
            exact frame03.usable usable
          have useD := originD _ (frame3.usable useV2)
          have useEnv3 : G3.UsableEnv Δ3 env := by
            change (G3.handles.env env).Allows Δ3
            rw [ghost03.envBT henv]
            exact originEnv _ (frame03.usable usable)
          obtain ⟨⟨r4, en4⟩, underCall, call⟩ := bind_eq_ok call
          have safe4 := under_infer_footprint
            { call_once := Proof.Core.checked_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once fs }
            lamBinder underCall inv3 hD (henv.mono growth03) (scopeD _ (frame03.depth ▸ below))
            (frame03.depth ▸ below) useD useEnv3
            (by rw [frame03.termLocals]; exact (inv.termScopes.closures v _ hv usable).2)
            withinD within.2.1 within.2.2
          obtain ⟨G4, Δ4, ghost4, frame4, inv4, growth4, result4⟩ := under_checked_lam_spec W names fs ih.checked_type_closure_closure_call_once
            en3 d env body _ underCall G3 Δ3 D σ inv3 hD (henv.mono growth03)
            (scopeD _ (frame03.depth ▸ below)) (frame03.depth ▸ below) useD useEnv3
            (by rw [frame03.termLocals]; exact (inv.termScopes.closures v _ hv usable).2)
          have foot04 := ((foot1.trans foot2).trans foot3).trans safe4.1
          cases r4 with
          | Err err =>
            cases Result.ok_injective call
            exact ⟨foot04, safe4.2.1, fun _ h => by cases h⟩
          | Ok l2 =>
            obtain ⟨⟨t, en5⟩, pushed, call⟩ := bind_eq_ok call
            cases Result.ok_injective call
            obtain ⟨_, _, _, same⟩ := push_structure pushed
            have foot45 : LocalFootprint n en4 en5 := .of_eq (congrArg (fun en => en.s.local_ids.contents) same)
            apply finish (foot04.trans foot45)
            intro r hr
            cases hr
            obtain ⟨G5, Δ5, _, frame5, inv5, _, result5⟩ := pushLamType_of_invBT W names en4 d env body t en5 G4 Δ4 D σ pushed inv4
              (hD.mono growth4) (henv.mono (growth03.trans growth4))
              (scopeD _ ((frame03.trans frame4).depth ▸ below)) ((frame03.trans frame4).depth ▸ below)
              (by change (G4.handles.val d).Allows Δ4; rw [ghost4.valBT hD]; exact frame4.usable useD)
              (by change (G4.handles.env env).Allows Δ4; rw [ghost4.envBT (henv.mono growth03)]; exact frame4.usable useEnv3)
              (by rw [(frame03.trans frame4).termLocals]; exact (inv.termScopes.closures v _ hv usable).2)
              (inv.termRoots.slots v _ hv).2
            obtain ⟨T, hT, _, _, related⟩ := result5 t rfl
            have useD4 : G4.UsableVal Δ4 d := by
              change (G4.handles.val d).Allows Δ4
              rw [ghost4.valBT hD]
              exact frame4.usable useD
            have useEnv4 : G4.UsableEnv Δ4 env := by
              change (G4.handles.env env).Allows Δ4
              rw [ghost4.envBT (henv.mono growth03)]
              exact frame4.usable useEnv3
            have eq := related.here inv5.current (frame5.allows
              (LocalOrigin.join_allows (LocalOrigin.join_allows useD4 useEnv4) (termOrigin_allows W Δ4 body)))
            subst T
            exact ⟨_, hT, withinD, within.2.1, within.2.2⟩
  | @pi _ dom env body σ hv henv =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have eq := Result.ok_injective (viewed.symm.trans hv1)
    subst view0
    have eq := Result.ok_injective (slotted.symm.trans hv2)
    subst slot
    obtain ⟨_, originEnv, free⟩ := inv.slotOriginsBT hv
    have originTerm : (G.termOrigin W Δ env dom).Refines (G.handles.val v) :=
      LocalOrigin.Refines.join originEnv (termOrigin_refines usable (fun h => free (Or.inl h)))
    obtain ⟨⟨r1, en1⟩, inferred, call⟩ := bind_eq_ok call
    obtain ⟨foot1, prefixes1, bound1⟩ := infer true self env dom _ inferred G Δ σ inv henv below
      (originEnv _ usable) (inv.termScopes.closures v _ hv usable).1 n prefixes within.1 within.2.1
    obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, result1⟩ := ih.infer self true env dom _ inferred G Δ σ inv henv below
      (originEnv _ usable) (inv.termScopes.closures v _ hv usable).1
    cases r1 with
    | Err err =>
      cases Result.ok_injective call
      exact ⟨foot1, prefixes1, fun _ h => by cases h⟩
    | Ok dt =>
      obtain ⟨DT, hDT, scopeDT, originDT, _⟩ := result1 dt rfl
      obtain ⟨DT', hDT', withinDT⟩ := bound1 dt rfl
      cases Reads.functional hDT' hDT
      obtain ⟨⟨r2, en2⟩, sorted, call⟩ := bind_eq_ok call
      obtain ⟨foot2, prefixes2⟩ := ih.sort_level_footprint en1 dt _ sorted G1 Δ1 DT inv1 hDT
        (scopeDT _ (frame1.depth ▸ below)) (originDT _ (originTerm _ (frame1.usable usable))) n prefixes1 withinDT
      obtain ⟨G2, Δ2, ghost2, frame2, inv2, growth2, result2⟩ := ih.sort_level en1 dt _ sorted G1 Δ1 DT inv1 hDT
        (scopeDT _ (frame1.depth ▸ below)) (originDT _ (originTerm _ (frame1.usable usable)))
      have ghost02 := ghost1.trans ghost2 growth1
      have frame02 := frame1.trans frame2
      have growth02 := growth1.trans growth2
      cases r2 with
      | Err err =>
        cases Result.ok_injective call
        exact ⟨foot1.trans foot2, prefixes2, fun _ h => by cases h⟩
      | Ok l1 =>
        obtain ⟨u1, hl1, _⟩ := result2 l1 rfl
        obtain ⟨⟨r3, en3⟩, domain, call⟩ := bind_eq_ok call
        have useV2 : G2.UsableVal Δ2 v := by
          change (G2.handles.val v).Allows Δ2
          rw [ghost02.valBT read0]
          exact frame02.usable usable
        obtain ⟨foot3, prefixes3, bound3⟩ := ih.lam_domain_footprint en2 v _ domain G2 Δ2 _ inv2
          (read0.mono growth02) (frame02.depth ▸ below) useV2 n prefixes2 within
        obtain ⟨G3, Δ3, ghost3, frame3, inv3, growth3, result3⟩ := ih.lam_domain en2 v _ domain G2 Δ2 _ inv2
          (read0.mono growth02) (frame02.depth ▸ below) useV2
        have ghost03 := ghost02.trans ghost3 growth02
        have frame03 := frame02.trans frame3
        have growth03 := growth02.trans growth3
        cases r3 with
        | Err err =>
          cases Result.ok_injective call
          exact ⟨(foot1.trans foot2).trans foot3, prefixes3, fun _ h => by cases h⟩
        | Ok d =>
          obtain ⟨D, hD, scopeD, originD, _⟩ := result3 d rfl
          obtain ⟨D', hD', withinD⟩ := bound3 d rfl
          cases Reads.functional hD' hD
          have useV3 : G3.UsableVal Δ3 v := by
            change (G3.handles.val v).Allows Δ3
            rw [ghost03.valBT read0]
            exact frame03.usable usable
          have useD := originD _ (frame3.usable useV2)
          have useEnv3 : G3.UsableEnv Δ3 env := by
            change (G3.handles.env env).Allows Δ3
            rw [ghost03.envBT henv]
            exact originEnv _ (frame03.usable usable)
          obtain ⟨⟨r4, en4⟩, underCall, call⟩ := bind_eq_ok call
          have safe4 := under_infer_level_footprint
            { call_once := Proof.Core.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Failure.call_once fs }
            piBinder underCall inv3 hD (henv.mono growth03) (scopeD _ (frame03.depth ▸ below))
            (frame03.depth ▸ below) useD useEnv3
            (by rw [frame03.termLocals]; exact (inv.termScopes.closures v _ hv usable).2)
            withinD within.2.1 within.2.2
          obtain ⟨G4, Δ4, ghost4, frame4, inv4, growth4, result4⟩ := under_checked_pi_spec W names fs ih.checked_type_closure_closure_1_call_once
            en3 d env body _ underCall G3 Δ3 D σ inv3 hD (henv.mono growth03)
            (scopeD _ (frame03.depth ▸ below)) (frame03.depth ▸ below) useD useEnv3
            (by rw [frame03.termLocals]; exact (inv.termScopes.closures v _ hv usable).2)
          have foot04 := ((foot1.trans foot2).trans foot3).trans safe4.1
          cases r4 with
          | Err err =>
            cases Result.ok_injective call
            exact ⟨foot04, safe4.2.1, fun _ h => by cases h⟩
          | Ok l2 =>
            obtain ⟨u2, hl2, _⟩ := result4 l2 rfl
            obtain ⟨⟨l, universes⟩, imax, call⟩ := bind_eq_ok call
            obtain ⟨inv5, _, hl⟩ := (universeConstructors_of_invBT W names).2 en4 l1 l2 l universes G4 Δ4 u1 u2 imax inv4
              (growth4.lvl (growth3.lvl hl1)) hl2
            obtain ⟨⟨t, en6⟩, sorted, call⟩ := bind_eq_ok call
            cases Result.ok_injective call
            obtain ⟨post, foot5⟩ := (NeedsBE.sort_spec W names) _ l t en6 sorted G4 Δ4 _ inv5 hl
            obtain ⟨G6, Δ6, _, _, inv6, _, result6⟩ := post
            refine ⟨foot04.trans (foot5.mono (Nat.zero_le n)), inv6.prefixes, fun r hr => ?_⟩
            cases hr
            exact ⟨_, (result6 t rfl).1, trivial⟩
  | @lamType _ d env body D σ hv hd henv =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have eq := Result.ok_injective (viewed.symm.trans hv1)
    subst view0
    have eq := Result.ok_injective (slotted.symm.trans hv2)
    subst slot
    have originD := (inv.slotOriginsBT hv).2.1
    obtain ⟨⟨r1, en1⟩, typed, call⟩ := bind_eq_ok call
    obtain ⟨foot1, prefixes1, bound1⟩ := checked self d _ typed G Δ D inv hd below.1 (originD _ usable) n prefixes within.1
    obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, result1⟩ := (ih.checked_type.exact) self d _ typed G Δ D inv hd below.1 (originD _ usable)
    cases r1 with
    | Err err =>
      cases Result.ok_injective call
      exact ⟨foot1, prefixes1, fun _ h => by cases h⟩
    | Ok dt =>
      obtain ⟨DT, hDT, scopeDT, useDT, _⟩ := result1 dt rfl
      obtain ⟨DT', hDT', withinDT⟩ := bound1 dt rfl
      cases Reads.functional hDT' hDT
      have usableDT := useDT _ (originD _ (frame1.usable usable))
      obtain ⟨⟨r2, en2⟩, sorted, call⟩ := bind_eq_ok call
      obtain ⟨foot2, prefixes2⟩ := ih.sort_level_footprint en1 dt _ sorted G1 Δ1 DT inv1 hDT
        (scopeDT _ (frame1.depth ▸ below.1)) usableDT n prefixes1 withinDT
      obtain ⟨G2, Δ2, ghost2, frame2, inv2, growth2, result2⟩ := ih.sort_level en1 dt _ sorted G1 Δ1 DT inv1 hDT
        (scopeDT _ (frame1.depth ▸ below.1)) usableDT
      have ghost02 := ghost1.trans ghost2 growth1
      have frame02 := frame1.trans frame2
      have growth02 := growth1.trans growth2
      cases r2 with
      | Err err =>
        cases Result.ok_injective call
        exact ⟨foot1.trans foot2, prefixes2, fun _ h => by cases h⟩
      | Ok l1 =>
        obtain ⟨u1, hl1, _⟩ := result2 l1 rfl
        have useD2 : G2.UsableVal Δ2 d := by
          change (G2.handles.val d).Allows Δ2
          rw [ghost02.valBT hd]
          exact originD _ (frame02.usable usable)
        have useV2 : G2.UsableVal Δ2 v := by
          change (G2.handles.val v).Allows Δ2
          rw [ghost02.valBT read0]
          exact frame02.usable usable
        obtain ⟨⟨r3, en3⟩, underCall, call⟩ := bind_eq_ok call
        have safe3 := under_value_level_footprint
          { call_once := Proof.Core.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once fs }
          typeBinder underCall inv2 (hd.mono growth02) (read0.mono growth02)
          (frame02.depth ▸ below.1) (frame02.depth ▸ below) useD2 useV2 within.1 within
        obtain ⟨G3, Δ3, _, _, inv3, growth3, result3⟩ := under_checked_lam_type_spec W names fs ih.checked_type_closure_closure_2_call_once
          en2 d v _ underCall G2 Δ2 D σ body inv2 (hd.mono growth02) (read0.mono growth02)
          (frame02.depth ▸ below.1) (frame02.depth ▸ below.2) useD2 useV2
        cases r3 with
        | Err err =>
          cases Result.ok_injective call
          exact ⟨(foot1.trans foot2).trans safe3.1, safe3.2.1, fun _ h => by cases h⟩
        | Ok l2 =>
          obtain ⟨u2, hl2, _⟩ := result3 l2 rfl
          obtain ⟨⟨l, universes⟩, imax, call⟩ := bind_eq_ok call
          obtain ⟨inv4, _, hl⟩ := (universeConstructors_of_invBT W names).2 en3 l1 l2 l universes G3 Δ3 u1 u2 imax inv3 (growth3.lvl hl1) hl2
          obtain ⟨⟨t, en5⟩, sorted, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
          obtain ⟨post, foot4⟩ := (NeedsBE.sort_spec W names) _ l t en5 sorted G3 Δ3 _ inv4 hl
          obtain ⟨G5, Δ5, _, _, inv5, _, result5⟩ := post
          refine ⟨((foot1.trans foot2).trans safe3.1).trans (foot4.mono (Nat.zero_le n)), inv5.prefixes, fun r hr => ?_⟩
          cases hr
          exact ⟨_, (result5 t rfl).1, trivial⟩

end Kernel.Proof.Nbe
