import Proof.Inductive.TermsExtension
import Proof.Reader.DeclarationCapture

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

open Nbe

/-- An ordered sequence of actual evaluator entry-point calls, including calls returning Rust errors. Only the evaluator owns the intervening engine mutations. -/
inductive EvaluatorSteps : nbe.Engine → nbe.Engine → Prop
  | nil {engine} : EvaluatorSteps engine engine
  | cons {α : Type} {before middle after} {result : core.result.Result α error_ast.Error} :
      Needs.EvaluatorCall before (result, middle) → EvaluatorSteps middle after → EvaluatorSteps before after

/-- A single evaluator call is a sequence retaining its actual engine result. -/
theorem EvaluatorSteps.single {α : Type} {before after} {result : core.result.Result α error_ast.Error}
    (call : Needs.EvaluatorCall before (result, after)) : EvaluatorSteps before after :=
  .cons call .nil

/-- Consecutive evaluator sequences compose without changing any engine state. -/
theorem EvaluatorSteps.append {before middle after}
    (first : EvaluatorSteps before middle) (second : EvaluatorSteps middle after) :
    EvaluatorSteps before after := by
  induction first with
  | nil => exact second
  | cons call tail ih => exact .cons call (ih second)

/-- Every evaluator sequence preserves the full term-store invariant. The common extension supplement supplies the invariant in the next world before the following call, on either Rust verdict. -/
theorem EvaluatorSteps.storeInvariant {names}
    (extension : Needs.EnginePostTermsExtend names)
    {before after} (steps : EvaluatorSteps before after) {W G Δ locals}
    (inv : Inv W G Δ names before)
    (store : Terms.StoreInvariant before.t before.env locals) :
    Terms.StoreInvariant after.t after.env locals := by
  induction steps generalizing W G Δ with
  | nil => exact store
  | @cons α before middle after result call tail ih =>
    have store' := extension.storeInvariant W G Δ before (result, middle) locals inv store call
    obtain ⟨world, _, _, _, _, _, _, ghost, frame, _, _, invariant, _, _⟩ :=
      extension.frame W G Δ before (result, middle) locals inv store.terms call
    exact ih invariant store'

macro "checker_evaluator_steps" h:ident chain:ident : tactic => `(tactic|
  repeat' (first
    | (guard_cursor_call $h nbe.Engine.infer_term
       obtain ⟨⟨_, middle⟩, call, $h⟩ := bind_eq_ok $h
       have $chain := EvaluatorSteps.append $chain (EvaluatorSteps.single (.infer call)))
    | (guard_cursor_call $h nbe.Engine.eval_term
       obtain ⟨⟨_, middle⟩, call, $h⟩ := bind_eq_ok $h
       have $chain := EvaluatorSteps.append $chain (EvaluatorSteps.single (.eval call)))
    | (guard_cursor_call $h nbe.Engine.level_of_sort
       obtain ⟨⟨_, middle⟩, call, $h⟩ := bind_eq_ok $h
       have $chain := EvaluatorSteps.append $chain (EvaluatorSteps.single (.sortLevel call)))
    | (guard_cursor_call $h nbe.Engine.quote
       obtain ⟨⟨_, middle⟩, call, $h⟩ := bind_eq_ok $h
       have $chain := EvaluatorSteps.append $chain (EvaluatorSteps.single (.quote call)))
    | (guard_cursor_call $h nbe.Engine.whnf
       obtain ⟨⟨_, middle⟩, call, $h⟩ := bind_eq_ok $h
       have $chain := EvaluatorSteps.append $chain (EvaluatorSteps.single (.whnf call)))
    | (guard_cursor_call $h nbe.Engine.conv_types
       obtain ⟨⟨_, middle⟩, call, $h⟩ := bind_eq_ok $h
       have $chain := EvaluatorSteps.append $chain (EvaluatorSteps.single (.convTypes call)))
    | (guard_cursor_call $h nbe.Engine.export_level
       obtain ⟨⟨_, middle⟩, call, $h⟩ := bind_eq_ok $h
       have $chain := EvaluatorSteps.append $chain (EvaluatorSteps.single (.exportLevel call)))
    | (guard_cursor_call $h nbe.Engine.is_sort_zero
       obtain ⟨⟨_, middle⟩, call, $h⟩ := bind_eq_ok $h
       have $chain := EvaluatorSteps.append $chain (EvaluatorSteps.single (.isSortZero call)))
    | dependency_step $h))

/-- Term inference changes its engine only through inference and read-back calls. -/
theorem checker_infer_steps {before after input checking result}
    (h : check.Checker.infer before input checking = ok (result, after)) :
    EvaluatorSteps before.en after.en := by
  have chain : EvaluatorSteps before.en before.en := .nil
  unfold check.Checker.infer at h
  checker_evaluator_steps h chain
  all_goals cases Result.ok_injective h; exact chain

/-- Sort inference changes its engine only through inference, sort exposure and universe export. -/
theorem checker_infer_sort_steps {before after input checking result}
    (h : check.Checker.infer_sort before input checking = ok (result, after)) :
    EvaluatorSteps before.en after.en := by
  have chain : EvaluatorSteps before.en before.en := .nil
  unfold check.Checker.infer_sort at h
  checker_evaluator_steps h chain
  all_goals cases Result.ok_injective h; exact chain

/-- Conversion changes its engine only through the two evaluations and value conversion. -/
theorem checker_defeq_steps {before after left right result}
    (h : check.Checker.defeq before left right = ok (result, after)) :
    EvaluatorSteps before.en after.en := by
  have chain : EvaluatorSteps before.en before.en := .nil
  unfold check.Checker.defeq at h
  checker_evaluator_steps h chain
  all_goals cases Result.ok_injective h; exact chain

/-- Weak-head exposure either retains the checker or executes evaluation, reduction and read-back. -/
theorem checker_whnf_steps {before after input result}
    (h : check.Checker.whnf before input = ok (result, after)) :
    EvaluatorSteps before.en after.en := by
  have chain : EvaluatorSteps before.en before.en := .nil
  unfold check.Checker.whnf at h
  checker_evaluator_steps h chain
  all_goals cases Result.ok_injective h; exact chain

/-- Sort exposure changes its engine only through evaluation, sort exposure and universe export. -/
theorem checker_sort_steps {before after input result}
    (h : check.Checker.sort before input = ok (result, after)) :
    EvaluatorSteps before.en after.en := by
  have chain : EvaluatorSteps before.en before.en := .nil
  unfold check.Checker.sort at h
  checker_evaluator_steps h chain
  all_goals cases Result.ok_injective h; exact chain

/-- Proposition testing changes its engine only through inference and zero-sort testing. -/
theorem checker_is_prop_steps {before after input result}
    (h : check.Checker.is_prop before input = ok (result, after)) :
    EvaluatorSteps before.en after.en := by
  have chain : EvaluatorSteps before.en before.en := .nil
  unfold check.Checker.is_prop at h
  checker_evaluator_steps h chain
  all_goals cases Result.ok_injective h; exact chain

/-- Function-type exposure retains exactly the evaluator sequence of its weak-head exposure. -/
theorem checker_pi_steps {before after input result}
    (h : check.Checker.pi before input = ok (result, after)) :
    EvaluatorSteps before.en after.en := by
  unfold check.Checker.pi at h
  obtain ⟨⟨_, middle⟩, call, h⟩ := bind_eq_ok h
  have chain := checker_whnf_steps call
  repeat' dependency_step h
  all_goals cases Result.ok_injective h; exact chain

end Kernel.Proof.Inductive
