import Proof.Nbe.Bodies

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The memo-miss closure evaluates the compound under its captured key environment. -/
theorem eval_memo_closure_1_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.eval_memo_closure_1_call_once W names (Proof.Core.body fs) := by
  intro self env e out h
  exact ih.eval_compound self env e out h

/-- The closure for terms with locals evaluates the captured compound directly. -/
theorem eval_memo_closure_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.eval_memo_closure_call_once W names (Proof.Core.body fs) := by
  intro self env e out h
  exact ih.eval_compound self env e out h

end Kernel.Proof.Nbe
