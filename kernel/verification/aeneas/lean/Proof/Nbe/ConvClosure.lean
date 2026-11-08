import Proof.Nbe.ConversionEffects

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- The guarded conversion continuation forwards the certified transition
for its captured pair. -/
theorem conv_closure_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.conv_closure_call_once W names (Proof.Core.body fs) := by
  intro self x y out h
  dsimp only [Proof.Core.conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFailure.call_once,
    Proof.Core.body] at h
  exact ih.conv_step self x y out h

end Kernel.Proof.Nbe
