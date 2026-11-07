import Proof.Nbe.ProjectionSupportBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- The guarded inference callback delegates to compound inference at the same grade. -/
theorem infer_closure_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.infer_closure_call_once W names (Proof.Core.body fs) := by
  intro self check env e out h G Δ σ hi he hb hu hterms
  exact ih.infer_compound self check env e out h G Δ σ hi he hb hu hterms

end Kernel.Proof.Nbe
