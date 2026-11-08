import Proof.Nbe.QuoteConstant
import Proof.Nbe.QuoteSort
import Proof.Nbe.QuoteBinders
import Proof.Native.TermsFrame

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Every branch of the guarded read-back continuation satisfies its syntax-directed contract. -/
theorem quote_continuation_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Quote.Functions) (ih : ∀ W, QuoteSpec W names fs)
    (core : CoreSpec W names Proof.Core.functions)
    (fresh : ∀ W, NeedsBC.FreshSpec W names)
    (gate : Inductive.Needs.NativeTermsFrame) :
    QuoteContract W names (fun self v =>
      Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once
        (Proof.Quote.body fs) v self) := by
  intro self v out call G Δ a context inv read bound usable locals
  cases a with
  | neutral head es =>
    cases head with
    | rigid k D => exact quote_continuation_rigid W names fs ih gate call inv read bound usable locals
    | loc id index ty value => exact quote_continuation_local W names fs ih gate call inv read bound usable locals
    | const n us cls => exact quote_continuation_constant W names fs ih gate call inv read bound usable locals
  | sort u => exact quote_continuation_sort W names fs gate call inv read
  | nat n => exact quote_continuation_nat W names fs gate call inv read
  | str e => exact quote_continuation_str W names fs call inv read
  | unused =>
    obtain ⟨failure, rfl, _⟩ := quote_continuation_unused W names fs call inv read
      (fun _ _ _ _ (_ : U32) => False)
    exact QuotePost.error inv failure _
  | lam dom captured body =>
    exact quote_continuation_binder W names fs ih core fresh gate call inv read bound usable locals
      (.inl ⟨dom, captured, body, rfl⟩)
  | pi dom captured body =>
    exact quote_continuation_binder W names fs ih core fresh gate call inv read bound usable locals
      (.inr (.inl ⟨dom, captured, body, rfl⟩))
  | lamType dom captured body =>
    exact quote_continuation_binder W names fs ih core fresh gate call inv read bound usable locals
      (.inr (.inr ⟨dom, captured, body, rfl⟩))

/-- The generated read-back fixed point satisfies its contracts in every world. -/
theorem quote_functions_spec (names : verified_arena.Arena env.NameKey)
    (core : ∀ W, CoreSpec W names Proof.Core.functions)
    (fresh : ∀ W, NeedsBC.FreshSpec W names) :
    ∀ W, QuoteSpec W names Proof.Quote.functions := by
  apply Proof.Quote.induct (fun fs => ∀ W, QuoteSpec W names fs)
  · apply Lean.Order.admissible_pi
    intro W
    exact quoteSpec_admissible W names
  · intro fs ih W
    refine ⟨quote_body W names fs (ih W),
      quote_continuation_body W names fs ih (core W) fresh Native.nativeTermsFrame,
      quote_binder_body W names fs ih (core W), ?_⟩
    intro iter self e out call G Δ es H context inv refs bounds usable locals head
    exact quote_loop_body W names fs ih Native.nativeTermsFrame call inv refs bounds usable locals head

/-- Read-back's core contract follows from the evaluator and fresh-variable primitive contracts. -/
theorem quoteCore (W : World) (names : verified_arena.Arena env.NameKey)
    (core : ∀ W, CoreSpec W names Proof.Core.functions)
    (fresh : ∀ W, NeedsBC.FreshSpec W names) : QuoteCore W names :=
  quote_functions_spec names core fresh W


end Kernel.Proof.Nbe
