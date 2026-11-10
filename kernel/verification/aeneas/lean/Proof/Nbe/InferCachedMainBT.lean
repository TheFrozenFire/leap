import Proof.Nbe.InferCachedBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Compound inference normalizes its cache key, replays compatible entries,
and records successful guarded inference at the selected checking stamp. -/
theorem inferCached_specBT {W names fs} (ih : CoreSpec W names fs)
    (closurePrefix : InferFootprintContract W names (fun self check env e =>
      Proof.Core.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once fs (check, env, e) self))
    (hkey : KeyEnvBT W names)
    (hscope : ScopeIndependentInferBT W names) (hagree : InferAgreementBT W)
    {self check env view out G Δ σ} {e : Std.U32} (hbound : e.val < U32.max)
    (h : inferCachedBranchBT fs self check env e view = ok out) (hi : Inv W G Δ names self)
    (hv : nbe.Engine.view self = ok view) (he : EnvRep (Rd.ofEngine names self) env σ)
    (hb : σ.Below Δ.depth) (hu : G.UsableEnv Δ env) (hterms : TermScoped W Δ.termLocals.length e) :
    EnginePost W names G Δ self out (fun Δ' G' =>
      ValOut σ.Below (G.termOrigin W Δ env e) (fun Δ'' T => InferD W Δ'' (if check then .full else .io) σ e T) Δ' G') := by
  change (do
    let b ← nbe.View.has_free view e
    let phase ← inferKeyBT self env e b
    match phase with
    | .inl pair => do
      let (en, key) := pair
      let stamp ← inferStampBT en check e
      let cached ← inferCacheGetBT en check key e stamp b
      match cached with
      | .inl pair => do
        let (store, key') := pair
        inferCacheRunBT fs { en with s := store } check key' e stamp b
      | .inr out => ok out
    | .inr err => ok err) = ok out at h
  obtain ⟨b, hhas, h⟩ := bind_eq_ok h
  have hnofree := hasFree_of_invBT W names self view e b G Δ hv hhas hi hterms
  obtain ⟨phase, hphase, h⟩ := bind_eq_ok h
  have hpost := inferKey_specBT hkey hphase hi he hb hu
  cases phase with
  | inr err =>
    cases Result.ok_injective h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hpost
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun t ht => False.elim (hq1 t ht)⟩
  | inl pair =>
    rcases pair with ⟨en1, key⟩
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hpost
    obtain ⟨σ', he1, hsc1, ho1, ha1⟩ := hq1 key rfl
    have hukey : G1.UsableEnv Δ1 key := ho1 _ (LocalOrigin.allows_frameBT hu hf1)
    obtain ⟨stamp, hstamp, h⟩ := bind_eq_ok h
    have hst := inferStamp_specBT hscope hi1 hstamp
    obtain ⟨cached, hcached, h⟩ := bind_eq_ok h
    have hget := inferCacheGet_specBT hbound hcached hi1 he1 (fun hc => (hst.2 hc).elim Or.inl (fun h => Or.inr h.1))
    have hresult : EnginePost W names G1 Δ1 en1 out (fun Δ' G' =>
        ValOut σ'.Below (G1.termOrigin W Δ1 key e) (fun Δ'' T => InferD W Δ'' (if check then .full else .io) σ' e T) Δ' G') := by
      cases cached with
      | inl pair =>
        rcases pair with ⟨store, key'⟩
        obtain ⟨hs, hk⟩ := hget
        subst store key'
        exact inferCacheRun_specBT ih closurePrefix h hi1 he1 (hsc1 _ (hf1.depth ▸ hb)) hukey (by rw [hf1.termLocals]; exact hterms) hnofree hst
      | inr out1 =>
        cases Result.ok_injective h
        obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := hget
        refine ⟨G2, Δ2, hg2, hf2, hi2, hs2, fun t ht => ?_⟩
        obtain ⟨T, hT, hscT, hoT, hatT⟩ := hq2 t ht
        have ho : (G1.handles.env key).Refines (G1.termOrigin W Δ1 key e) := LocalOrigin.Refines.join_left _ _
        exact ⟨T, hT, hscT, hoT.trans ho, hatT.restrict ho⟩
    obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := hresult
    have ho : (G1.termOrigin W Δ1 key e).Refines (G.termOrigin W Δ env e) := by
      unfold Ghost.termOrigin
      rw [termOrigin_frameBT hf1]
      exact LocalOrigin.Refines.join (ho1.trans (LocalOrigin.Refines.join_left _ _))
        (LocalOrigin.Refines.join_right hu (termOrigin_allows W Δ e))
    refine ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, fun t ht => ?_⟩
    obtain ⟨T, hT, hscT, hoT, hatT⟩ := hq2 t ht
    refine ⟨T, hT, fun k hk => hscT k (hsc1 k hk), hoT.trans ho, ?_⟩
    cases b with
    | false =>
      intro Δ'' hc hallow hp hsc
      exact hagree Δ'' _ σ' σ e T (hi2.rigidFree_of_current hc) (hnofree rfl) ha1.symm
        ((hatT.restrict ho) Δ'' hc hallow hp hsc)
    | true =>
      have hkeyeq : key = env := by
        have heq : (self, env) = (en1, key) := Sum.inl.inj (Result.ok_injective hphase)
        exact (congrArg Prod.snd heq).symm
      subst key
      have hσ := Reads.functional (he.mono hs1) he1
      subst σ'
      exact hatT.restrict ho

end Kernel.Proof.Nbe
