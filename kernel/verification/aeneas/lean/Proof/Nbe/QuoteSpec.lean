import Proof.Nbe.Contracts
import Proof.QuoteBlock

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint Lean.Order

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The contracts of the read-back fixed point: `quote`, the closure it guards,
the binder callback, and the spine loop. Their bodies call the evaluator, whose
contracts `CoreSpec` states. -/
def QuoteSpec (W : World) (names : verified_arena.Arena env.NameKey) (fs : Proof.Quote.Functions) :
    Prop :=
  QuoteContract W names (Proof.Quote.quote fs) ∧
  QuoteContract W names (fun self v =>
    Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once fs v self) ∧
  QuoteBinderContract W names
    (Proof.Quote.quote.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once fs) ∧
  QuoteLoopContract W names
    (Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once_loop1 fs)

theorem quoteSpec_admissible (W : World) (names : verified_arena.Arena env.NameKey) :
    admissible (QuoteSpec W names) := by
  unfold QuoteSpec
  apply admissible_and
  · exact Proof.Quote.quote.admissible (QuoteContract W names)
      (by unfold QuoteContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once.admissible
      (fun f => QuoteContract W names (fun self v => f v self))
      (by unfold QuoteContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Quote.quote.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once.admissible
      (QuoteBinderContract W names)
      (by unfold QuoteBinderContract; admissible_ok_imp)
  · exact Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once_loop1.admissible
      (QuoteLoopContract W names)
      (by unfold QuoteLoopContract; admissible_ok_imp)

/-- The read-back contracts of the generated functions. -/
def QuoteCore (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  QuoteSpec W names Proof.Quote.functions

/-- The read-back contract of the generated `quote`. -/
theorem QuoteCore.quote {W names} (h : QuoteCore W names) :
    QuoteContract W names nbe.Engine.quote := by
  simpa only [Proof.Quote.quote.eq_functions] using h.1

end Kernel.Proof.Nbe
