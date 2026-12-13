import Layered.Stateful.CheckerTermFrameLeaves
import Layered.Stateful.EvalPollSimChecker

set_option autoImplicit false

namespace Layered.Stateful.EvalPollSim

open Aeneas Aeneas.Std Kernel
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement
open Layered.Check Layered.Stateful.EvalPollSim.Rec

/-- The state carried between generated readback and diagnostic calls. The
backing relation supplies unpacked hint bases at the next call. -/
structure TermFrameRunPost (keeps : term.Terms → term.Terms → Prop)
    (before after : nbe.Engine) : Prop where
  wf : EvalTransferWF after
  mode : HasRecMode false after
  backing : TermsBackingKept before.t after.t
  kept : keeps before.t after.t

open Twin.Body.Kernel.nbe.Engine.quote in
private def quoteEngineIn : (i : Fin 4) → In i → nbe.Engine
  | ⟨0, _⟩, x => x.1
  | ⟨1, _⟩, x => x.2
  | ⟨2, _⟩, x => x.1
  | ⟨3, _⟩, x => x.2.1
  | ⟨n + 4, h⟩, _ => (show False by omega).elim

open Twin.Body.Kernel.nbe.Engine.quote in
private def quoteEngineOut : (i : Fin 4) → Out i → nbe.Engine
  | ⟨0, _⟩, out => out.2
  | ⟨1, _⟩, out => out.2
  | ⟨2, _⟩, out => out.2
  | ⟨3, _⟩, out =>
    match (show (nbe.Engine × U32) ⊕ (core.result.Result U32 nbe.Fail × nbe.Engine) from out) with
    | .inl next => next.1
    | .inr next => next.2
  | ⟨n + 4, h⟩, _ => (show False by omega).elim

/-- The readback mutual induction relates each member's entry engine to its
returned engine on a legal consumed prefix, including error verdicts. -/
private def quoteTermRunSpec (own : Option InputId) (keeps : term.Terms → term.Terms → Prop)
    (i : Fin 4) (x : Twin.Body.Kernel.nbe.Engine.quote.In i) (q : Cursor pureSignature)
    (out : Twin.Body.Kernel.nbe.Engine.quote.Out i) (rest : Cursor pureSignature) : Prop :=
  (∃ used, q = used ++ rest) ∧
    (AllReplies (LegalReply pureClosures own) q →
      EvalTransferWF (quoteEngineIn i x) →
      HasRecMode false (quoteEngineIn i x) →
      HintBasesUnpacked (quoteEngineIn i x).t.scope.hints →
      TermFrameRunPost keeps (quoteEngineIn i x) (quoteEngineOut i out))

/-- Readback in recorded mode preserves each relation closed under checker
term writes across both returning verdicts. -/
theorem engine_quote_term_frame_run
    {keeps : term.Terms → term.Terms → Prop}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V} {res : core.result.Result U32 nbe.Fail}
    (laws : CheckerTermFrame keeps)
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (hints : HintBasesUnpacked en.t.scope.hints)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.quote en v).eval
      (Twin.Body.Kernel.nbe.Engine.quote en v).entry q = .ok ((res, en'), rest)) :
    TermFrameRunPost keeps en en' := by
  sorry

/-- Inference and diagnostic readback in recorded mode preserve each relation
closed under checker term writes, including on cancellation. -/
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
