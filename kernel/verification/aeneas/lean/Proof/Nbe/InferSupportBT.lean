import Proof.Nbe.InferLoopBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A child term has no more local dependencies than its containing term. -/
theorem termOrigin_childBT {W Δ e node child} (hn : W.node e = some node)
    (hc : child ∈ nodeChildren node) : (termOrigin W Δ child).Refines (termOrigin W Δ e) := by
  apply termOrigin_refines (termOrigin_allows W Δ e)
  intro hf
  have hp : HasFree W e := .sub hn hc hf
  simp [termOrigin, hp]

/-- Inference can retain a caller's stronger binder bound and local origin. -/
theorem infer_stateBT {W names fs} (ih : CoreSpec W names fs)
    {self check env e out G Δ σ key o}
    (h : Proof.Core.infer fs self check env e = ok out) (hi : Inv W G Δ names self)
    (he : EnvRep (Rd.ofEngine names self) env σ) (hscE : ∀ k, key k → σ.Below k)
    (hoe : (G.handles.env env).Refines o) (hot : (termOrigin W Δ e).Refines o)
    (hk : key Δ.depth) (hu : o.Allows Δ) (hterms : TermScoped W Δ.termLocals.length e) :
    EnginePost W names G Δ self out (fun Δ' G' =>
      ValOut key o (fun Δ'' T => InferD W Δ'' (if check then .full else .io) σ e T) Δ' G') := by
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.infer self check env e _ h G Δ σ hi he (hscE _ hk) (hoe _ hu) hterms
  refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun t ht => ?_⟩
  obtain ⟨T, hT, hscT, hoT, hatT⟩ := hq1 t ht
  have ho : (G.termOrigin W Δ env e).Refines o := LocalOrigin.Refines.join hoe hot
  exact ⟨T, hT, fun k hk => hscT k (hscE k hk), hoT.trans ho, hatT.restrict ho⟩

/-- Evaluation can retain a caller's stronger binder bound and local origin. -/
theorem eval_stateBT {W names fs} (ih : CoreSpec W names fs)
    {self env e out G Δ σ key o}
    (h : Proof.Core.eval fs self env e = ok out) (hi : Inv W G Δ names self)
    (he : EnvRep (Rd.ofEngine names self) env σ) (hscE : ∀ k, key k → σ.Below k)
    (hoe : (G.handles.env env).Refines o) (hot : (termOrigin W Δ e).Refines o)
    (hk : key Δ.depth) (hu : o.Allows Δ) (hterms : TermScoped W Δ.termLocals.length e) :
    EnginePost W names G Δ self out (fun Δ' G' =>
      ValOut key o (fun Δ'' T => EvalD W Δ'' σ e T) Δ' G') := by
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.eval self env e _ h G Δ σ hi he (hscE _ hk) (hoe _ hu) hterms
  refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun t ht => ?_⟩
  obtain ⟨T, hT, hscT, hoT, hatT⟩ := hq1 t ht
  have ho : (G.termOrigin W Δ env e).Refines o := LocalOrigin.Refines.join hoe hot
  exact ⟨T, hT, fun k hk => hscT k (hscE k hk), hoT.trans ho, hatT.restrict ho⟩

/-- The ordinary domain-type check before entering a binder. -/
noncomputable def inferDomainBT (fs : Proof.Core.Functions) (self : nbe.Engine)
    (env : nbe.EnvId) (dom : Std.U32) (check : Bool) :
    Result (core.result.Result Std.U32 error_ast.Error × nbe.Engine) := do
  let (r, en) ← Proof.Core.infer fs self check env dom
  match r with
  | .Ok t => Proof.Core.sort_level fs en t
  | .Err err => ok (.Err err, en)

/-- Domain inference followed by a sort test retains both judgments. -/
theorem inferDomain_specBT {W names fs} (ih : CoreSpec W names fs)
    {self env dom check out G Δ σ o} {key : Nat → Prop}
    (h : inferDomainBT fs self env dom check = ok out) (hi : Inv W G Δ names self)
    (he : EnvRep (Rd.ofEngine names self) env σ) (hscE : ∀ k, key k → σ.Below k)
    (hoe : (G.handles.env env).Refines o) (hot : (termOrigin W Δ dom).Refines o)
    (hk : key Δ.depth) (hu : o.Allows Δ) (hterms : TermScoped W Δ.termLocals.length dom) :
    EnginePost W names G Δ self out (fun Δ' G' R l => ∃ u, R.LvlReads l u ∧
      AtOrigin G' o Δ' fun Δ'' => ∃ T, InferD W Δ'' (if check then .full else .io) σ dom T ∧
        WhnfD W Δ'' T (.sort u)) := by
  unfold inferDomainBT at h
  obtain ⟨⟨r, en1⟩, hc1, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := infer_stateBT ih hc1 hi he hscE hoe hot hk hu hterms
  cases r with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
  | Ok t =>
    obtain ⟨T, hT, hscT, hot, hatT⟩ := hq1 t rfl
    obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := ih.sort_level en1 t _ h G1 Δ1 T hi1 hT
      (hscT _ (hf1.depth ▸ hk)) (hot _ (LocalOrigin.allows_frameBT hu hf1))
    refine ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, fun l hl => ?_⟩
    obtain ⟨u, hlu, hatu⟩ := hq2 l hl
    have ht := (hatT.grow hg2.locals).frameBT hf2
    have hu := hatu.restrict hot
    exact ⟨u, hlu, fun Δ'' hc ho hp hs => ⟨T, ht Δ'' hc ho hp hs, hu Δ'' hc ho hp hs⟩⟩

end Kernel.Proof.Nbe
