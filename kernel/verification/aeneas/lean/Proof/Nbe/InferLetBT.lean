import Proof.Nbe.InferCompoundPartsBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Let annotations are inferred, tested for a sort, evaluated, and compared
with the inferred value type exactly when full checking is requested. -/
theorem inferLetGuard_specBT {W names fs} (ih : CoreSpec W names fs)
    {self check env ty value body out G Δ σ o} {key : Nat → Prop}
    (h : inferLetGuardBT fs self check env ty value body = ok out) (hi : Inv W G Δ names self)
    (he : EnvRep (Rd.ofEngine names self) env σ) (hscE : ∀ k, key k → σ.Below k)
    (hoe : (G.handles.env env).Refines o) (hot : (termOrigin W Δ ty).Refines o)
    (hov : (termOrigin W Δ value).Refines o) (hk : key Δ.depth) (hu : o.Allows Δ)
    (hty : TermScoped W Δ.termLocals.length ty) (hvalue : TermScoped W Δ.termLocals.length value) :
    match out with
    | .inl (en, v, b) => v = value ∧ b = body ∧ EnginePost W names G Δ self (.Ok (), en)
        (fun Δ' G' _ _ => AtOrigin G' o Δ' fun Δ'' => check = true →
          ∃ tt u vt tv, InferD W Δ'' .full σ ty tt ∧ WhnfD W Δ'' tt (.sort u) ∧
            InferD W Δ'' .full σ value vt ∧ EvalD W Δ'' σ ty tv ∧ (ConvD W Δ'' tv vt ∨ ConvD W Δ'' vt tv))
    | .inr out => EnginePost W names G Δ self out (fun _ _ _ _ => False) := by
  unfold inferLetGuardBT at h
  cases check with
  | false =>
    cases Result.ok_injective h
    exact ⟨rfl, rfl, G, Δ, GhostExtends.refl _ _, FrameGrows.refl _, hi, EngineExtends.refl _,
      fun _ he => by cases he; exact fun _ _ _ _ _ he => by cases he⟩
  | true =>
    obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := infer_stateBT ih hc1 hi he hscE hoe hot hk hu (by term_scopeBT)
    cases r1 with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
    | Ok t =>
      obtain ⟨T, hT, hscT, hoT, hatT⟩ := hq1 t rfl
      obtain ⟨⟨r2, en2⟩, hc2, h⟩ := bind_eq_ok h
      obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := ih.sort_level en1 t _ hc2 G1 Δ1 T hi1 hT
        (hscT _ (hf1.depth ▸ hk)) (hoT _ (LocalOrigin.allows_frameBT hu hf1))
      have hg02 := hg1.trans hg2 hs1
      have hf02 := hf1.trans hf2
      have hs02 := hs1.trans hs2
      cases r2 with
      | Err err =>
        cases Result.ok_injective h
        exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ h => by cases h⟩
      | Ok l =>
        obtain ⟨u, hlu, hatu⟩ := hq2 l rfl
        obtain ⟨⟨r3, en3⟩, hc3, h⟩ := bind_eq_ok h
        obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ := infer_stateBT ih hc3 hi2 (he.mono hs02) hscE
          (by rw [hg02.envBT he]; exact hoe) (by rw [termOrigin_frameBT hf02]; exact hov)
          (hf02.depth ▸ hk) (LocalOrigin.allows_frameBT hu hf02) (by term_scopeBT)
        have hg03 := hg02.trans hg3 hs02
        have hf03 := hf02.trans hf3
        have hs03 := hs02.trans hs3
        cases r3 with
        | Err err =>
          cases Result.ok_injective h
          exact ⟨G3, Δ3, hg03, hf03, hi3, hs03, fun _ h => by cases h⟩
        | Ok vt =>
          obtain ⟨VT, hVT, hscVT, hoVT, hatVT⟩ := hq3 vt rfl
          obtain ⟨⟨r4, en4⟩, hc4, h⟩ := bind_eq_ok h
          obtain ⟨G4, Δ4, hg4, hf4, hi4, hs4, hq4⟩ := eval_stateBT ih hc4 hi3 (he.mono hs03) hscE
            (by rw [hg03.envBT he]; exact hoe) (by rw [termOrigin_frameBT hf03]; exact hot)
            (hf03.depth ▸ hk) (LocalOrigin.allows_frameBT hu hf03) (by term_scopeBT)
          have hg04 := hg03.trans hg4 hs03
          have hf04 := hf03.trans hf4
          have hs04 := hs03.trans hs4
          cases r4 with
          | Err err =>
            cases Result.ok_injective h
            exact ⟨G4, Δ4, hg04, hf04, hi4, hs04, fun _ h => by cases h⟩
          | Ok tv =>
            obtain ⟨TV, hTV, hscTV, hoTV, hatTV⟩ := hq4 tv rfl
            obtain ⟨⟨r5, en5⟩, hc5, h⟩ := bind_eq_ok h
            have hoVT4 : (G4.handles.val vt).Refines o := by rw [hg4.valBT hVT]; exact hoVT
            have hup := LocalOrigin.allows_frameBT hu hf04
            obtain ⟨G5, Δ5, hg5, hf5, hi5, hs5, hq5⟩ := ih.conv_types en4 tv vt _ hc5 G4 Δ4 TV VT hi4 hTV (hVT.mono hs4)
              (hscTV _ (hf04.depth ▸ hk)) (hscVT _ (hf04.depth ▸ hk)) (hoTV _ hup) (hoVT4 _ hup)
            have hg05 := hg04.trans hg5 hs04
            have hf05 := hf04.trans hf5
            have hs05 := hs04.trans hs5
            cases r5 with
            | Err err =>
              cases Result.ok_injective h
              exact ⟨G5, Δ5, hg05, hf05, hi5, hs05, fun _ h => by cases h⟩
            | Ok answer =>
              cases answer with
              | false =>
                obtain ⟨err, _, h⟩ := bind_eq_ok h
                cases Result.ok_injective h
                exact ⟨G5, Δ5, hg05, hf05, hi5, hs05, fun _ h => by cases h⟩
              | true =>
                cases Result.ok_injective h
                have ht := ((((hatT.grow hg2.locals).grow hg3.locals).grow hg4.locals).grow hg5.locals).frameBT (((hf2.trans hf3).trans hf4).trans hf5)
                have hl := ((((hatu.restrict hoT).grow hg3.locals).grow hg4.locals).grow hg5.locals).frameBT ((hf3.trans hf4).trans hf5)
                have hv := ((hatVT.grow hg4.locals).grow hg5.locals).frameBT (hf4.trans hf5)
                have heval := (hatTV.grow hg5.locals).frameBT hf5
                have hconv := (hq5 true rfl rfl).restrict (LocalOrigin.Refines.join hoTV hoVT4)
                exact ⟨rfl, rfl, G5, Δ5, hg05, hf05, hi5, hs05, fun _ he => by
                  cases he
                  exact fun Δ'' hc ho hp hs _ => ⟨T, u, VT, TV, ht Δ'' hc ho hp hs,
                    hl Δ'' hc ho hp hs, hv Δ'' hc ho hp hs, heval Δ'' hc ho hp hs,
                    hconv Δ'' hc ho hp hs⟩⟩

/-- Let inference extends the captured environment by the evaluated value. -/
theorem inferLet_specBT {W names fs} (ih : CoreSpec W names fs)
    {self check env e ty value body out G Δ σ}
    (h : inferLetBT fs self check env e ty value body = ok out) (hi : Inv W G Δ names self)
    (hn : W.node e = some (.Let ty value body)) (he : EnvRep (Rd.ofEngine names self) env σ)
    (hb : σ.Below Δ.depth) (hu : G.UsableEnv Δ env) (hterms : TermScoped W Δ.termLocals.length e) :
    EnginePost W names G Δ self out (fun Δ' G' =>
      ValOut σ.Below (G.termOrigin W Δ env e) (fun Δ'' T => InferD W Δ'' (if check then .full else .io) σ e T) Δ' G') := by
  let o := G.termOrigin W Δ env e
  have huO : o.Allows Δ := LocalOrigin.join_allows hu (termOrigin_allows W Δ e)
  have hoe : (G.handles.env env).Refines o := LocalOrigin.Refines.join_left _ _
  have child : ∀ c ∈ [ty, value, body], (termOrigin W Δ c).Refines o := fun c hc =>
    (termOrigin_childBT hn (by simpa [nodeChildren] using hc)).trans (LocalOrigin.Refines.join_right hu (termOrigin_allows W Δ e))
  unfold inferLetBT at h
  obtain ⟨phase, hphase, h⟩ := bind_eq_ok h
  have hp := inferLetGuard_specBT ih hphase hi he (fun _ h => h) hoe (child _ (by simp)) (child _ (by simp)) hb huO (by term_scopeBT) (by term_scopeBT)
  cases phase with
  | inr out1 =>
    cases Result.ok_injective h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hp
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun t ht => False.elim (hq1 t ht)⟩
  | inl phase =>
    rcases phase with ⟨en1, v, b⟩
    obtain ⟨hv, hb', G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hp
    subst v b
    obtain ⟨⟨r2, en2⟩, hc2, h⟩ := bind_eq_ok h
    obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := eval_stateBT ih hc2 hi1 (he.mono hs1) (fun _ h => h)
      (by rw [hg1.envBT he]; exact hoe) (by rw [termOrigin_frameBT hf1]; exact child _ (by simp))
      (hf1.depth ▸ hb) (LocalOrigin.allows_frameBT huO hf1) (by rw [hf1.termLocals]; term_scopeBT)
    have hg02 := hg1.trans hg2 hs1
    have hf02 := hf1.trans hf2
    have hs02 := hs1.trans hs2
    cases r2 with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ h => by cases h⟩
    | Ok av =>
      obtain ⟨A, hA, hscA, hoA, hatA⟩ := hq2 av rfl
      obtain ⟨⟨inner, en3⟩, hc3, h⟩ := bind_eq_ok h
      obtain ⟨hs3, hok3, he3, -, -, envs, ext, rfl, hold, hnew, hext, hret⟩ :=
        extend_spec names en2 env av inner en3 σ A hi2.store.extended hc3 (he.mono hs02) hA
      have hoe2 : (G2.handles.env env).Refines o := by rw [hg02.envBT he]; exact hoe
      have hu2 := LocalOrigin.allows_frameBT huO hf02
      obtain ⟨G3, hi3, hg3, scopes3, locals3, vals3, huse3, href3⟩ :=
        hi2.extend hs3 hok3 ((extend_clearable hi2.clearable hc3).extended) hold hnew hext hret (EnvRep.isSome (he.mono hs02)) (Reads.isSome hA) (hoe2 _ hu2) (hoA _ hu2)
      have hs3 := hs3.issued (EvaluatorIssuance.of_eq rfl rfl scopes3 locals3 rfl vals3 rfl)
      have hoe3 : (G3.handles.env inner).Refines o := href3.trans (LocalOrigin.Refines.join hoe2 hoA)
      obtain ⟨G4, Δ4, hg4, hf4, hi4, hs4, hq4⟩ := infer_stateBT (key := σ.Below) ih h hi3 he3
        (fun k hk => hk.push (hscA k hk)) hoe3 (by rw [termOrigin_frameBT hf02]; exact child _ (by simp))
        (hf02.depth ▸ hb) hu2 (by rw [hf02.termLocals]; term_scopeBT)
      have hval := ((hatA.grow hg3.locals).grow hg4.locals).frameBT hf4
      have hguard := ((((hq1 () rfl).growPredBT hg2.locals (fun _ _ hf h htrue => by
        obtain ⟨tt, u, vt, tv, ht, hw, hv, he, hc⟩ := h htrue
        exact ⟨tt, u, vt, tv, ht.locals_mono hf, hw.locals_mono hf, hv.locals_mono hf, he.locals_mono hf, hc.imp (fun h => h.locals_mono hf) (fun h => h.locals_mono hf)⟩)).growPredBT hg3.locals (fun _ _ hf h htrue => by
        obtain ⟨tt, u, vt, tv, ht, hw, hv, he, hc⟩ := h htrue
        exact ⟨tt, u, vt, tv, ht.locals_mono hf, hw.locals_mono hf, hv.locals_mono hf, he.locals_mono hf, hc.imp (fun h => h.locals_mono hf) (fun h => h.locals_mono hf)⟩)).growPredBT hg4.locals (fun _ _ hf h htrue => by
        obtain ⟨tt, u, vt, tv, ht, hw, hv, he, hc⟩ := h htrue
        exact ⟨tt, u, vt, tv, ht.locals_mono hf, hw.locals_mono hf, hv.locals_mono hf, he.locals_mono hf, hc.imp (fun h => h.locals_mono hf) (fun h => h.locals_mono hf)⟩)).frameBT (hf2.trans hf4)
      refine ⟨G4, Δ4, (hg02.trans hg3 hs02).trans hg4 (hs02.trans hs3), hf02.trans hf4, hi4,
        (hs02.trans hs3).trans hs4, fun t ht => ?_⟩
      obtain ⟨T, hT, hscT, hoT, hatT⟩ := hq4 t ht
      refine ⟨T, hT, hscT, hoT, fun Δ'' hc ho hp hs => ?_⟩
      cases check with
      | false => exact .letIO hn (hval Δ'' hc ho hp hs) (hatT Δ'' hc ho hp hs)
      | true =>
        obtain ⟨tt, u, vt, tv, ht, hw, hv, he, hconv⟩ := hguard Δ'' hc ho hp hs rfl
        obtain ⟨_, hconv₁, hconv₂⟩ := ConvD.oriented hconv
        exact .letFull hn ht hw hv he hconv₁ hconv₂ (hval Δ'' hc ho hp hs) (hatT Δ'' hc ho hp hs)

end Kernel.Proof.Nbe
