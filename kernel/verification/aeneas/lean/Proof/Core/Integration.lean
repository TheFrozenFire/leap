import Proof.Core.LamArgsLoop
import Proof.Core.LamArgs
import Proof.Core.EvalLetLoop

open Aeneas Aeneas.Std Result Kernel

namespace Proof.CoreExample

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- One fixed-point induction discharges the recursive assumption shared by the separately proved body cases. -/
theorem coreSpec : CoreSpec Core.functions := by
  apply Core.induct CoreSpec coreSpec_admissible
  intro fs ih
  exact ⟨lamArgsLoop_body fs ih, lamArgs_body fs ih, evalLetLoop_body fs ih⟩

/-- The generated argument-peeling loop preserves the state bound on Rust errors as well as successes, and bounds the remaining arguments on success. -/
theorem eval_lam_args_loop_spec (args : Slice U32) (self : nbe.Engine)
    (env : nbe.EnvId) (i : Usize) (lenv : nbe.EnvId) (body : U32) (out) :
    nbe.Engine.eval_lam_args_loop args self env i lenv body = ok out → LamArgsPost i out := by
  simpa only [Core.eval_lam_args_loop.eq_functions] using coreSpec.1 args self env i lenv body out

/-- The generated argument-peeling entry point inherits the same error-aware contract. -/
theorem eval_lam_args_spec (self : nbe.Engine) (env : nbe.EnvId) (args : Slice U32)
    (i : Usize) (lenv : nbe.EnvId) (body : U32) (out) :
    nbe.Engine.eval_lam_args self env args i lenv body = ok out → LamArgsPost i out := by
  simpa only [Core.eval_lam_args.eq_functions] using coreSpec.2.1 self env args i lenv body out

/-- The generated let traversal returns a state whose value arena fits the platform's address space. -/
theorem eval_let_loop_spec (value : U32) (self : nbe.Engine) (env : nbe.EnvId)
    (body : U32) (out) :
    nbe.Engine.eval_let_loop value self env body = ok out → StateBound out.2 := by
  simpa only [Core.eval_let_loop.eq_functions] using coreSpec.2.2 value self env body out

end Proof.CoreExample
