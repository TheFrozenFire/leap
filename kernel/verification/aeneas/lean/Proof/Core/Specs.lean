import Proof.CoreBlock

open Aeneas Aeneas.Std Result Kernel Lean.Order

namespace Proof.CoreExample

/-- The value arena fits in the platform's address space. -/
def StateBound (s : nbe.Engine) : Prop := s.s.vals.val.length ≤ Usize.max

theorem stateBound (s : nbe.Engine) : StateBound s := Slice.length_ineq s.s.vals.slice

/-- The state bound covers both Rust success and Rust error; successful argument peeling does not increase the remaining argument count. -/
def LamArgsPost (i : Usize)
    (out : (core.result.Result (nbe.EnvId × U32 × Usize) error_ast.Error) × nbe.Engine) : Prop :=
  StateBound out.2 ∧ ∀ env body remaining,
    out.1 = core.result.Result.Ok (env, body, remaining) → remaining.val ≤ i.val

def LamArgsLoopSpec (fs : Core.Functions) : Prop :=
  ∀ args self env i lenv body out,
    Core.eval_lam_args_loop fs args self env i lenv body = ok out → LamArgsPost i out

def LamArgsSpec (fs : Core.Functions) : Prop :=
  ∀ self env args i lenv body out,
    Core.eval_lam_args fs self env args i lenv body = ok out → LamArgsPost i out

def EvalLetLoopSpec (fs : Core.Functions) : Prop :=
  ∀ value self env body out,
    Core.eval_let_loop fs value self env body = ok out → StateBound out.2

/-- Simultaneous specifications for a slice of the shared evaluator fixed point. -/
def CoreSpec (fs : Core.Functions) : Prop :=
  LamArgsLoopSpec fs ∧ LamArgsSpec fs ∧ EvalLetLoopSpec fs

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem coreSpec_admissible : admissible CoreSpec := by
  apply admissible_and
  · unfold LamArgsLoopSpec
    apply Core.eval_lam_args_loop.admissible (fun f => ∀ args self env i lenv body out,
      f args self env i lenv body = ok out → LamArgsPost i out)
    admissible_ok_imp
  · apply admissible_and
    · unfold LamArgsSpec
      apply Core.eval_lam_args.admissible (fun f => ∀ self env args i lenv body out,
        f self env args i lenv body = ok out → LamArgsPost i out)
      admissible_ok_imp
    · unfold EvalLetLoopSpec
      apply Core.eval_let_loop.admissible (fun f => ∀ value self env body out,
        f value self env body = ok out → StateBound out.2)
      admissible_ok_imp

end Proof.CoreExample
