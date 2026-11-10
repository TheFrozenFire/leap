import Proof.Spec.ExecutionAgreement
import Proof.Nbe.LocalContext

open Aeneas Aeneas.Std ConLeche

namespace Kernel.Proof.ModelConstruction
open Nbe

universe v
variable {V : Type v} {R : Reading V} {allowed : Name → Prop}

/-- Universe rescoping leaves the frame's stored syntax and locals unchanged. -/
theorem Supported.frame_rescope {frame : Ctx}
    (support : Supported R allowed (.frame frame)) (parameters scope) :
    Supported R allowed (.frame (frame.rescope parameters scope)) := by
  intro n use
  cases use with
  | child member used => exact support n (.child member used)
  | «local» found used => exact support n (.local found used)

/-- Restricting the available local table preserves support of a frame whose
source declarations are unchanged. New locals need their own support evidence. -/
theorem Supported.frame_restrict {frame smaller : Ctx}
    (support : Supported R allowed (.frame frame))
    (syntaxSame : smaller.termLocals = frame.termLocals)
    (locals : ∀ i entry, smaller.locals i = some entry → frame.locals i = some entry) :
    Supported R allowed (.frame smaller) := by
  intro n use
  cases use with
  | child member used =>
    change _ ∈ smaller.termLocals.flatMap _ at member
    rw [syntaxSame] at member
    exact support n (.child member used)
  | «local» found used => exact support n (.local (locals _ _ found) used)

/-- Scoped judgments retain the same intermediate values when locals grow.
Support of the replay frame is necessary because it includes newly created
locals and annotations that the original computation did not inspect. -/
theorem ScopedDerives.locals_mono {W frame form}
    (derivation : ScopedDerives W R allowed frame form) :
    ∀ {later}, FrameExtends frame later → Supported R allowed (.frame later) →
      ScopedDerives W R allowed later form := by
  induction derivation
  all_goals
    intro later extension support
    apply_case_rule ScopedDerives
  all_goals
    first
    | assumption
    | apply_hyp_to extension support
    | apply_hyp_to (extension.rescope _ _) (support.frame_rescope _ _)
    | exact extension.locals _ _ ‹_›
    | exact extension.allowsIf ‹_›
    | exact extension.checksIf ‹_›
    | exact extension.allows ‹_›
    | (intro checked; apply_hyp_to checked extension support)

end Kernel.Proof.ModelConstruction
