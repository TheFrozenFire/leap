import Proof.Nbe.Evaluation

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- A memo-miss closure inherits the compound evaluator's footprint. -/
theorem eval_memo_closure_1_footprint (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    EvalFootprintContract W names (fun self env e =>
      Proof.Core.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once
        (Proof.Core.body fs) (env, e) self) := by
  intro self env e out h
  exact ih.eval_compound_footprint self env e out h

/-- The compound memo-miss closure has the complete evaluation contract. -/
theorem eval_memo_closure_1_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.eval_memo_closure_1_call_once W names (Proof.Core.body fs) :=
  ⟨eval_memo_closure_1_semantics W names fs ih, eval_memo_closure_1_footprint W names fs ih⟩

end Kernel.Proof.Nbe
