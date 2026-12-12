import Layered.Stateful.Inductive

/-! Check-mode inference certifies the declarations of the names in its input (m3-inductive §2.9).

`Checker::infer(e, true)` (`check.rs:386-390`) runs `Engine::infer` in check mode and reads the type
back. On success the engine's soundness gives a full-inference derivation of `e` in the checker's
frame, and a full-inference derivation reads, at each constant head and projection owner of `e`, a
declaration that is safe whenever the frame is. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Layered.Nbe Layered.Nbe.Physical Layered.Check Leap.Refinement.Fixpoint

namespace Layered.Stateful

/-- `Checker::infer` in check mode: on success `e` infers fully, to some `τ`, in every frame of the
checker's scope that the origin of `e` allows. -/
theorem checker_infer_check_cert (W : World) {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker}
    {e out : U32} (hinv : Inv W G Δ ck.en)
    (h : check.Checker.infer ck e true = Result.ok (.Ok out, ck')) :
    ∃ (G1 : Ghost) (τ : CVal), (G.handles.env nbe.ROOT).Allows Δ ∧
      ∀ Δ', OFrame G1.locals Δ (evalOrigin W Δ G.handles nbe.ROOT e) Δ' →
        Derives W Δ' (.infer .full CEnv.empty e τ) := by
  have hInfer : InferSpec W nbe.Engine.infer := engine_infer_sound W
  have hroot : EnvRep (EngineRd ck.en) nbe.ROOT CEnv.empty := envRep_root_id hinv.cache.substRoots
  have hrootA : (G.handles.env nbe.ROOT).Allows Δ := by
    rw [hinv.cache.substRootsOrigin.1]; trivial
  unfold check.Checker.infer at h
  obtain ⟨⟨r, en⟩, hit, h⟩ := bind_eq_ok h
  unfold nbe.Engine.infer_term at hit
  obtain ⟨⟨ri, eni⟩, hinf, hit⟩ := bind_eq_ok hit
  obtain ⟨G1, hp1, hinfOut⟩ := hInfer hinv hroot CEnv.Below.root hrootA hinf
  cases ri with
  | Err f =>
    obtain ⟨_, rfl⟩ := verdict_err (f := f) hit
    simp at h
  | Ok val =>
    obtain ⟨rfl, rfl⟩ := verdict_ok hit
    obtain ⟨τ, -, -, -, hvEv⟩ := hinfOut
    have hvEv' : ScopedEvidence W G1 (evalOrigin W Δ G.handles nbe.ROOT e) Δ.scope
        (.infer .full CEnv.empty e τ) := hvEv
    exact ⟨G1, τ, hrootA, fun Δ' hf =>
      ScopedEvidence.oreplay hp1.inv.frame.scopeEntry hvEv' (.refl _) (fun _ _ _ h => h) Δ' hf⟩

/-- `Checker::infer` in check mode under a safe frame: every constant head and projection owner of
`e` names a declaration of `W` that is safe. -/
theorem checker_infer_check_safe_heads (W : World) {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker}
    {e out : U32} (hinv : Inv W G Δ ck.en) (hsafe : Δ.unsafe_ = false)
    (h : check.Checker.infer ck e true = Result.ok (.Ok out, ck')) :
    ∀ n, CTermNames W.node e n → ∃ d, W.decl n = some d ∧ d.Safe := by
  obtain ⟨G1, τ, hrootA, cert⟩ := checker_infer_check_cert W hinv h
  have frame : OFrame G1.locals Δ (evalOrigin W Δ G.handles nbe.ROOT e)
      { Δ with locals := G1.locals Δ.context } :=
    OFrame.weaken (oframe_current G1.locals Δ) (LocalOrigin.refines_dep (evalOrigin_allows_of_env hrootA))
  intro n occurrence
  obtain ⟨d, present, safe⟩ := full_infer_head_rows (cert _ frame) occurrence
  exact ⟨d, present, safe hsafe⟩

end Layered.Stateful
