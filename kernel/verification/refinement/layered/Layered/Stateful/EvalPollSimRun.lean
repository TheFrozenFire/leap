import Layered.Stateful.CheckerTermFrameLeaves
import Layered.Stateful.EvalPollSim
import Layered.Stateful.EvalPollSimRecBase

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

/-- The state carried between generated readback and diagnostic calls. The
backing relation supplies unpacked hint bases at the next call. -/
structure TermFrameRunPost (keeps : term.Terms → term.Terms → Prop)
    (before after : nbe.Engine) : Prop where
  wf : EvalTransferWF after
  mode : HasRecMode false after
  backing : TermsBackingKept before.t after.t
  kept : keeps before.t after.t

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
    TermFrameRunPost keeps ck.en ck'.en := by
  sorry

end Layered.Stateful.EvalPollSim
