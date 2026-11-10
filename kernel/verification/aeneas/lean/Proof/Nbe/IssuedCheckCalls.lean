import Proof.Nbe.CoreSpec
import Proof.Inductive.IssuedCheckingSequence

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- The generated evaluator and checker entry points return semantic and issuance evidence on one output ghost. -/
theorem issuedCheckCalls (names : verified_arena.Arena env.NameKey)
    (obligations : CoreObligations names) : Inductive.Needs.IssuedCheckCalls names :=
  Inductive.issuedCheckCalls_of_core (fun world => coreSpec world names obligations)
    Native.nativeTermsFrame (readback_of_obligations names obligations)

end Kernel.Proof.Nbe
