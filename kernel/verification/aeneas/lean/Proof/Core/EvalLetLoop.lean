import Proof.Core.Specs

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Proof.CoreExample

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The let traversal propagates the recursive state contract on nested lets, including the Rust error branch. -/
theorem evalLetLoop_body (fs : Core.Functions) (ih : CoreSpec fs) :
    EvalLetLoopSpec (Core.body fs) := by
  intro value self env body out h
  dsimp only [Core.eval_let_loop, Core.body] at h
  obtain ⟨⟨r, self1⟩, _, h⟩ := bind_eq_ok h
  cases r with
  | Ok val =>
    obtain ⟨⟨env2, self2⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨v, _, h⟩ := bind_eq_ok h
    obtain ⟨n, _, h⟩ := bind_eq_ok h
    cases n <;> simp only at h
    case Let a v b hn => exact ih.2.2 v self2 env2 b out h
    all_goals exact stateBound out.2
  | Err e =>
    have heq := Result.ok_injective h
    subst out
    exact stateBound self1

end Proof.CoreExample
