import Layered.Stateful.CheckerTermFrameLeaves
import Layered.Stateful.EvalPollSim
import Layered.Stateful.EvalPollSimRecBase

set_option autoImplicit false

namespace Layered.Stateful.EvalPollSim

open Aeneas Aeneas.Std Kernel
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement
open Layered.Check Layered.Stateful.EvalPollSim.Rec

/-- A returning inference run that consumes a true poll refuses the request. -/
theorem checker_infer_sort_true_poll_refusal : CheckerInferSortTruePollRefusalSpec := by
  sorry

/-- Inference preserves the physical frame on every returning verdict. -/
theorem checker_infer_sort_phys_run : CheckerInferSortPhysRunSpec := by
  sorry

/-- Recorded-mode inference, diagnostic readback and level export preserve each relation
closed under the checker term writes, including on cancellation. -/
theorem checker_infer_sort_term_frame_run
    {keeps : term.Terms → term.Terms → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {check1 : Bool}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (laws : CheckerTermFrame keeps)
    (wf : EvalTransferWF ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (legal : AllReplies (LegalReply pureClosures own) used)
    (run : (Twin.Body.Kernel.check.Checker.infer_sort ck e check1).eval
      (Twin.Body.Kernel.check.Checker.infer_sort ck e check1).entry used = .ok ((res, ck'), [])) :
    keeps ck.en.t ck'.en.t := by
  sorry

end Layered.Stateful.EvalPollSim
