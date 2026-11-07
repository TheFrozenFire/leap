import Proof.Nbe.LamArgsLoopFootprintBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- Lambda argument entry inherits the loop's local footprint. -/
theorem eval_lam_args_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.eval_lam_args_footprint W names (Proof.Core.body fs) := by
  intro self env args i lenv body out h
  exact ih.eval_lam_args_loop_footprint args self env i lenv body out h

end Kernel.Proof.Nbe
