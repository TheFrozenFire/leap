import Proof.Nbe.ProjectionSupportBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1048576
set_option maxSynthPendingDepth 128

/-- The terminal field traversal checks the selected domain and Prop restriction. -/
noncomputable def projectionFinishBT (fs : Proof.Core.Functions) (self : nbe.Engine)
    (prop : Bool) (ty : nbe.Ty) :
    Result (Sum (core.result.Result nbe.V nbe.Failure × nbe.Engine) (nbe.V × nbe.Engine)) := do
  let (r, self1) ← Proof.Core.ty_pi fs self ty
  let r1 ←
    core.result.Result.map_err
      nbe.Engine.projection_type.closure.Insts.CoreOpsFunctionFnOnceTupleFailureError
      r ()
  let s11 : _root_.Sum ((core.result.Result nbe.V nbe.Failure) ×
    nbe.Engine) (nbe.V × nbe.Engine) ←
    match r1 with
    | core.result.Result.Ok val =>
      do
      let (r2, self2) ← Proof.Core.pi_domain fs self1 val
      let s12 ←
        match r2 with
        | core.result.Result.Ok val1 =>
          do
          let s13 ←
            if prop
            then
              do
              let (r3, self3) ← Proof.Core.is_prop_type fs self2 val1
              let s14 : _root_.Sum ((core.result.Result nbe.V
                nbe.Failure) × _) _ ←
                match r3 with
                | core.result.Result.Ok val2 =>
                  if val2
                  then ok (Sum.inr self3)
                  else
                    do
                    let e5 ←
                      core.convert.IntoFrom.into
                        nbe.Failure.Insts.CoreConvertFromShared0Str
                        (toStr "data projection out of Prop")
                    ok (Sum.inl (core.result.Result.Err e5, self3))
                | core.result.Result.Err e5 =>
                  ok (Sum.inl (core.result.Result.Err e5, self3))
              match s14 with
              | Sum.inl p => ok (Sum.inr p)
              | Sum.inr e5 => ok (Sum.inl e5)
            else ok (Sum.inl self2)
          match s13 with
          | Sum.inl self3 => ok (Sum.inr (val1, self3))
          | Sum.inr p => ok (Sum.inl p)
        | core.result.Result.Err _ => ok (Sum.inl (r2, self2))
      match s12 with
      | Sum.inl _ => ok s12
      | Sum.inr _ => ok s12
    | core.result.Result.Err e5 =>
      do
      let e6 ← nbe.Failure.Insts.CoreConvertFromError.«from» e5
      ok (Sum.inl (core.result.Result.Err e6, self1))
  match s11 with
  | Sum.inl _ => ok s11
  | Sum.inr _ => ok s11

/-- The terminal projection branch preserves the invariant and returns its Π domain. -/
theorem projectionFinish_specBT {W names fs} (ih : CoreSpec W names fs)
    {self prop ty out G Δ key o tc}
    (h : projectionFinishBT fs self prop ty = ok out) (hi : Inv W G Δ names self)
    (ht : TyRepBT W G Δ (Rd.ofEngine names self) key o ty tc)
    (hk : key Δ.depth) (hu : o.Allows Δ) :
    EnginePost W names G Δ self (projectionLoopResultBT out) (fun Δ' G' =>
      ValOut key o (fun Δ'' D => ∃ T P, MaterializesBT W Δ'' tc T ∧
        WhnfD W Δ'' T P ∧ IsPi P ∧ Derives W Δ'' (.dom P D) ∧
        Derives W Δ'' (.propGuard prop D)) Δ' G') := by
  unfold projectionFinishBT at h
  obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ty_pi_stateBT ih hc1 hi ht hk hu
  obtain ⟨r2, he, h⟩ := bind_eq_ok h
  cases r1 with
  | Err err =>
    simp only [core.result.Result.map_err] at he
    obtain ⟨err', _, he⟩ := bind_eq_ok he
    cases Result.ok_injective he
    obtain ⟨res, hr, h⟩ := bind_eq_ok h
    obtain ⟨_, -, hr⟩ := bind_eq_ok hr
    cases Result.ok_injective hr
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
  | Ok p =>
    simp only [core.result.Result.map_err] at he
    cases Result.ok_injective he
    obtain ⟨P, hP, hscP, hop, hatP, hcap, hscTerms⟩ := hq1 p rfl
    obtain ⟨res, hr, h⟩ := bind_eq_ok h
    obtain ⟨⟨r3, en2⟩, hc2, hr⟩ := bind_eq_ok hr
    obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := pi_domain_stateBT ih hc2 hi1 hP hscP hop hcap hscTerms
      (hf1.depth ▸ hk) (LocalOrigin.allows_frameBT hu hf1)
    have hg02 := hg1.trans hg2 hs1
    have hf02 := hf1.trans hf2
    have hs02 := hs1.trans hs2
    cases r3 with
    | Err err =>
      obtain ⟨res', hr', hr⟩ := bind_eq_ok hr
      cases Result.ok_injective hr'
      cases Result.ok_injective hr
      cases Result.ok_injective h
      exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ h => by cases h⟩
    | Ok d =>
      obtain ⟨D, hD, hscD, hod, hatD⟩ := hq2 d rfl
      obtain ⟨res', hr', hr⟩ := bind_eq_ok hr
      obtain ⟨guard, hguard, hr'⟩ := bind_eq_ok hr'
      have hbase := (hatP.growPredBT hg2.locals (fun _ _ hf h => by
        obtain ⟨T, hm, hw⟩ := h
        exact ⟨T, hm.locals_mono hf, hw.locals_mono hf⟩)).frameBT hf2
      cases prop with
      | false =>
        cases Result.ok_injective hguard
        cases Result.ok_injective hr'
        cases Result.ok_injective hr
        cases Result.ok_injective h
        exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ he => by
          cases he
          exact ⟨D, hD, hscD, hod, fun Δ'' hc ho hp hs =>
            let ⟨T, hm, hw⟩ := hbase Δ'' hc ho hp hs
            ⟨T, P, hm, hw, hP.isPiBT, hatD Δ'' hc ho hp hs, .guardData⟩⟩⟩
      | true =>
        obtain ⟨⟨r4, en3⟩, hc3, hguard⟩ := bind_eq_ok hguard
        obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ := ih.is_prop_type en2 d _ hc3 G2 Δ2 D hi2 hD
          (hscD _ (hf02.depth ▸ hk)) (hod _ (LocalOrigin.allows_frameBT hu hf02))
        have hg03 := hg02.trans hg3 hs02
        have hf03 := hf02.trans hf3
        have hs03 := hs02.trans hs3
        cases r4 with
        | Err err =>
          obtain ⟨res'', herr, hguard⟩ := bind_eq_ok hguard
          cases Result.ok_injective herr
          cases Result.ok_injective hguard
          cases Result.ok_injective hr'
          cases Result.ok_injective hr
          cases Result.ok_injective h
          exact ⟨G3, Δ3, hg03, hf03, hi3, hs03, fun _ h => by cases h⟩
        | Ok answer =>
          cases answer with
          | false =>
            obtain ⟨res'', herr, hguard⟩ := bind_eq_ok hguard
            obtain ⟨err, _, herr⟩ := bind_eq_ok herr
            cases Result.ok_injective herr
            cases Result.ok_injective hguard
            cases Result.ok_injective hr'
            cases Result.ok_injective hr
            cases Result.ok_injective h
            exact ⟨G3, Δ3, hg03, hf03, hi3, hs03, fun _ h => by cases h⟩
          | true =>
            obtain ⟨res'', herr, hguard⟩ := bind_eq_ok hguard
            cases Result.ok_injective herr
            cases Result.ok_injective hguard
            cases Result.ok_injective hr'
            cases Result.ok_injective hr
            cases Result.ok_injective h
            have hbase' := (hbase.growPredBT hg3.locals (fun _ _ hf h => by
              obtain ⟨T, hm, hw⟩ := h
              exact ⟨T, hm.locals_mono hf, hw.locals_mono hf⟩)).frameBT hf3
            have hd := (hatD.grow hg3.locals).frameBT hf3
            have hp := (hq3 true rfl).restrict hod
            exact ⟨G3, Δ3, hg03, hf03, hi3, hs03, fun _ he => by
              cases he
              exact ⟨D, hD.mono hs3.toStoreExtends, hscD, by rw [hg3.valBT hD]; exact hod,
                fun Δ'' hc ho hps hs =>
                  let ⟨T, hm, hw⟩ := hbase' Δ'' hc ho hps hs
                  ⟨T, P, hm, hw, hP.isPiBT, hd Δ'' hc ho hps hs,
                    .guardProp (hp Δ'' hc ho hps hs)⟩⟩⟩

end Kernel.Proof.Nbe
