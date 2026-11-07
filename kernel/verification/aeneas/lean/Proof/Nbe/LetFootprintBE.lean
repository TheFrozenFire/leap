import Proof.Nbe.LetLoopFootprintBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- The let entry point inherits the loop's bounded local-creation footprint. -/
theorem eval_let_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.eval_let_footprint W names (Proof.Core.body fs) := by
  intro self env value body out h
  exact ih.eval_let_loop_footprint value self env body out h

end Kernel.Proof.Nbe
