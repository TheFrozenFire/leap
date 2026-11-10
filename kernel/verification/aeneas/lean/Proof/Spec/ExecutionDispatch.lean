import Proof.Spec.ExecutionContracts

open Aeneas Aeneas.Std Result ConLeche Proof.Fixpoint

namespace Kernel.Proof.ModelConstruction
open Nbe

universe v
variable {V : Type v} {source : Reading V}

/-- The generated evaluator dispatches companion contracts unchanged and
returns a bound cell with provenance from the complete input capture. No
memo entry or ghost state is changed by the bound-variable branch. -/
theorem eval_dependency_body {history W names fs}
    (leaf : DependencyEvalSemantics history W source names (Proof.Core.eval_leaf fs))
    (memo : DependencyEvalSemantics history W source names (Proof.Core.eval_memo fs)) :
    DependencyEvalSemantics history W source names (Proof.Core.eval (Proof.Core.body fs)) := by
  intro self env term out called ghost frame capture invariant cache represented below usable termScope
  dsimp only [Proof.Core.eval, Proof.Core.body] at called
  obtain ⟨view, viewed, called⟩ := bind_eq_ok called
  obtain ⟨node, indexed, called⟩ := bind_eq_ok called
  have stored := invariant.world.terms view term node viewed indexed
  cases Result.ok_injective viewed
  split at called
  · obtain ⟨handle, looked, called⟩ := bind_eq_ok called
    cases Result.ok_injective called
    refine ⟨ghost, frame, .refl _ _, .refl _, invariant, .refl _, cache, .refl _ _ _, fun returned success => ?_⟩
    cases success
    obtain ⟨⟨result, cell, resultRead⟩, origin⟩ :=
      lookup_spec (names := names) invariant.handles looked represented
    refine ⟨result, resultRead, fun _ bound => bound.cell cell,
      origin.trans (LocalOrigin.Refines.join_left _ _), ?_, ?_⟩
    · exact fun _ _ _ => .bound stored cell
    · intro root replay current permitted frameSupport captureSupport termSupport
      exact .bound stored cell frameSupport
        (supported_eval captureSupport termSupport (Supported.capture_iff.mp captureSupport _ _ cell))
  all_goals first
    | exact leaf self env term out called ghost frame capture invariant cache represented below usable termScope
    | exact memo self env term out called ghost frame capture invariant cache represented below usable termScope

/-- The free-term memo callback delegates to compound evaluation at its
captured environment and term, retaining the companion execution contract. -/
theorem eval_memo_closure_dependency_body {history W names fs}
    (compound : DependencyEvalSemantics history W source names (Proof.Core.eval_compound fs)) :
    DependencyEvalSemantics history W source names (fun self env term =>
      Proof.Core.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once
        (Proof.Core.body fs) (env, term) self) := by
  intro self env term out called
  exact compound self env term out called

/-- The memo-miss callback delegates to compound evaluation at the normalized
key capture, retaining the companion execution contract. -/
theorem eval_memo_closure_1_dependency_body {history W names fs}
    (compound : DependencyEvalSemantics history W source names (Proof.Core.eval_compound fs)) :
    DependencyEvalSemantics history W source names (fun self env term =>
      Proof.Core.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once
        (Proof.Core.body fs) (env, term) self) := by
  intro self env term out called
  exact compound self env term out called

end Kernel.Proof.ModelConstruction
