import Proof.Nbe.TypingPrefixDefs
import Proof.Nbe.InferCachedPartsBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Normalized inference environments retain their represented bounds and agreement. -/
theorem inferKey_specBT {W names} (hkey : KeyEnvBT W names)
    {self env e b out G Δ σ} (h : inferKeyBT self env e b = ok out)
    (hi : Inv W G Δ names self) (he : EnvRep (Rd.ofEngine names self) env σ)
    (hb : σ.Below Δ.depth) (hu : G.UsableEnv Δ env) :
    match out with
    | .inl (en, key) => EnginePost W names G Δ self (.Ok key, en) (fun _ G' R key =>
        ∃ σ', EnvRep R key σ' ∧ (∀ k, σ.Below k → σ'.Below k) ∧
          (G'.handles.env key).Refines (G.handles.env env) ∧ Agree W e σ σ')
    | .inr out => EnginePost W names G Δ self out (fun _ _ _ _ => False) := by
  unfold inferKeyBT at h
  cases b with
  | true =>
    cases Result.ok_injective h
    exact ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun _ h => by
      cases h; exact ⟨σ, he, fun _ h => h, .refl _, .refl _ _ _⟩⟩
  | false =>
    obtain ⟨⟨r, en⟩, hc, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hkey self env e _ G Δ σ hc hi he hb hu
    cases r with
    | Ok key => cases Result.ok_injective h; exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩

/-- A cache hit replays only at its checked stamp, or at infer-only grade. -/
theorem inferCacheGet_specBT {W names} {self check env stamp b out G Δ σ} {e : Std.U32} (hbound : e.val < U32.max)
    (h : inferCacheGetBT self check env e stamp b = ok out) (hi : Inv W G Δ names self)
    (he : EnvRep (Rd.ofEngine names self) env σ)
    (hst : check = true → stamp = self.scope ∨ stamp = nbe.ANY_SCOPE) :
    match out with
    | .inl (s, key) => s = self.s ∧ key = env
    | .inr out => EnginePost W names G Δ self out (fun Δ' G' =>
        ValOut σ.Below (G.handles.env env) (fun Δ'' T => InferD W Δ'' (if check then .full else .io) σ e T) Δ' G') := by
  unfold inferCacheGetBT at h
  cases b with
  | true => cases Result.ok_injective h; exact ⟨rfl, rfl⟩
  | false =>
    obtain ⟨key, hp, h⟩ := bind_eq_ok h
    obtain ⟨entry, hg, h⟩ := bind_eq_ok h
    obtain ⟨phase, hphase, h⟩ := bind_eq_ok h
    have replay : ∀ t old, entry = some (t, old) → (check = true → old = stamp) →
        EnginePost W names G Δ self (.Ok t, self) (fun Δ' G' =>
          ValOut σ.Below (G.handles.env env) (fun Δ'' T => InferD W Δ'' (if check then .full else .io) σ e T) Δ' G') := by
      intro t old hent hsame
      have hget := table_getBT (hent ▸ hg) (packed_nonemptyBT hbound hp)
      obtain ⟨env', e', σ', T, hk, he', ht, hsc, hu, hev⟩ := hi.cache.infer key t old hget
      obtain ⟨h1, h2⟩ := pack_inj ((pack_val hp).symm.trans hk)
      subst env' e'
      have hσ := Reads.functional he he'
      subst σ'
      have hc : check = true → old = self.scope ∨ old = nbe.ANY_SCOPE := by
        intro ht
        rw [hsame ht]
        exact hst ht
      exact ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun _ h => by
        cases h
        exact ⟨T, ht, hsc, hu, hev.atStampBT hi hc⟩⟩
    cases entry with
    | none =>
      cases Result.ok_injective hphase
      cases Result.ok_injective h
      exact ⟨rfl, rfl⟩
    | some pair =>
      rcases pair with ⟨t, old⟩
      dsimp only at hphase
      cases check with
      | false =>
        cases Result.ok_injective hphase
        cases Result.ok_injective h
        exact replay t old rfl (fun h => by cases h)
      | true =>
        change (if old = stamp then ok (.inr (.Ok t, self)) else ok (.inl ())) = ok phase at hphase
        split at hphase
        · rename_i heq
          cases Result.ok_injective hphase
          cases Result.ok_injective h
          exact replay t old rfl (fun _ => heq)
        · cases Result.ok_injective hphase
          cases Result.ok_injective h
          exact ⟨rfl, rfl⟩

/-- Guarded compound inference stores its derivation at the selected stamp. -/
theorem inferCacheRun_specBT {W names fs} (ih : CoreSpec W names fs)
    (closurePrefix : InferFootprintContract W names (fun self check env e =>
      Proof.Core.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once fs (check, env, e) self))
    {self check env e stamp b out G Δ σ}
    (h : inferCacheRunBT fs self check env e stamp b = ok out) (hi : Inv W G Δ names self)
    (he : EnvRep (Rd.ofEngine names self) env σ) (hb : σ.Below Δ.depth) (hu : G.UsableEnv Δ env)
    (hterms : TermScoped W Δ.termLocals.length e)
    (hfree : b = false → ¬ HasFree W e)
    (hst : (check = false → stamp = 0#u32) ∧
      (check = true → stamp = self.scope ∨ stamp = nbe.ANY_SCOPE ∧ InferScopeFreeBT W e)) :
    EnginePost W names G Δ self out (fun Δ' G' =>
      ValOut σ.Below (G.termOrigin W Δ env e) (fun Δ'' T => InferD W Δ'' (if check then .full else .io) σ e T) Δ' G') := by
  unfold inferCacheRunBT at h
  obtain ⟨⟨r, en1⟩, hc1, h⟩ := bind_eq_ok h
  have hpost : EnginePost W names G Δ self (r, en1) (fun Δ' G' =>
      ValOut σ.Below (G.termOrigin W Δ env e) (fun Δ'' T => InferD W Δ'' (if check then .full else .io) σ e T) Δ' G') := by
    apply guarded_postBT hi hc1
    intro depth out hcall
    exact ih.infer_closure_call_once { self with depth } check env e out hcall G Δ σ (hi.setDepthBT depth) he hb hu hterms
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hpost
  cases r with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
  | Ok t =>
    cases b with
    | true =>
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩
    | false =>
      obtain ⟨key, hp, h⟩ := bind_eq_ok h
      obtain ⟨tab, htab, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨T, ht, hsc, hot, hat⟩ := hq1 t rfl
      have horigin : G.termOrigin W Δ env e = G.handles.env env := by
        unfold Ghost.termOrigin
        rw [termOrigin_closed (hfree rfl)]
        cases G.handles.env env <;> rfl
      rw [horigin] at hot hat
      have he1 := he.mono hs1.toStoreExtends
      have henv : G1.handles.env env = G.handles.env env := hg1.envBT he
      have hscope : self.scope = en1.scope := UScalar.eq_of_val_eq (hi.frame.scope.symm.trans (hf1.scope.symm.trans hi1.frame.scope))
      have hst1 : (check = false → stamp = 0#u32) ∧
          (check = true → stamp = en1.scope ∨ stamp = nbe.ANY_SCOPE ∧ InferScopeFreeBT W e) := by
        simpa only [hscope] using hst
      have hev := inferEvidence_atOriginBT hi1 hst1 (henv.symm ▸ hat)
      have bounded := guarded_read_property
        { call_once := Proof.Core.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once fs }
        (fun n => TermScoped W n e ∧ σ.LocalPrefix W n)
        (fun n R t => PrefixValReads W n R t) hc1 (by
          intro depth result callback n within r hr
          exact (closurePrefix check {self with depth} env e result callback G Δ σ (hi.recursionDepth depth)
            he hb hu hterms n hi.prefixes within.1 within.2).2.2 r hr)
      have bound : ∀ n, TermScoped W n e → σ.LocalPrefix W n → T.LocalPrefix W n := by
        intro n term within
        obtain ⟨T', read, pref⟩ := bounded n ⟨term, within⟩ t rfl
        exact Reads.functional read ht ▸ pref
      have hi2 := hi1.insertInferBT he1 ht hsc (by change UsableBy _ _; simpa only [henv] using hot) hev bound hp htab
      have hs2 := inferStoreExtendsBT (Rd.ofEngine names en1) tab
      exact ⟨G1, Δ1, hg1, hf1, hi2, hs1.trans hs2.issued, fun _ h => by
        cases h
        exact ⟨T, ht.mono hs2, hsc, horigin.symm ▸ hot, horigin.symm ▸ hat⟩⟩

end Kernel.Proof.Nbe
