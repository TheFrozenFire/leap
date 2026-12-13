import Layered.Stateful.EvalPollSimTermFrame
import Layered.Stateful.EvalPollSimArbitrary
import Layered.Stateful.EvalPollSimCancel

set_option autoImplicit false

namespace Layered.Stateful.EvalPollSim

open Aeneas Aeneas.Std Kernel
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement
open Layered.Check Layered.Stateful.EvalPollSim.Rec

/-- A returning inference run that consumes a true poll refuses the request. -/
theorem checker_infer_sort_true_poll_refusal : CheckerInferSortTruePollRefusalSpec := by
  sorry

/-- Inference preserves the physical frame on every returning verdict. -/
theorem checker_infer_sort_phys_run : CheckerInferSortPhysRunSpec := by
  sorry

end Layered.Stateful.EvalPollSim
