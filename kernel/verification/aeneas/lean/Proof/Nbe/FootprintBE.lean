import Proof.Nbe.Evaluation
import Proof.Nbe.GuardBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Bound-variable lookup changes no local table; other nodes inherit their callee's footprint. -/
theorem eval_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    EvalFootprintContract W names (Proof.Core.eval (Proof.Core.body fs)) := by
  intro self env e out h G Δ σ hinv henv hb hu hterms n hp ht hσ
  dsimp only [Proof.Core.eval, Proof.Core.body] at h
  obtain ⟨view, hview, h⟩ := bind_eq_ok h
  obtain ⟨node, hn, h⟩ := bind_eq_ok h
  cases Result.ok_injective hview
  split at h
  · obtain ⟨r, hr, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    refine ⟨.refl _ _, hp, fun v hv => ?_⟩
    cases hv
    obtain ⟨⟨a, hc, ha⟩, _⟩ := lookup_spec (names := names) hinv.handles hr henv
    exact ⟨a, ha, hσ.cell hc⟩
  all_goals first
    | exact ih.eval_memo_footprint self env e out h G Δ σ hinv henv hb hu hterms n hp ht hσ
    | exact ih.eval_leaf_footprint self env e out h G Δ σ hinv henv hb hu hterms n hp ht hσ

/-- The dispatcher supplies its evaluation judgment and its bounded creation footprint. -/
theorem eval_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.eval W names (Proof.Core.body fs) :=
  ⟨eval_semantics W names fs ih, eval_footprint_body W names fs ih⟩

end Kernel.Proof.Nbe
