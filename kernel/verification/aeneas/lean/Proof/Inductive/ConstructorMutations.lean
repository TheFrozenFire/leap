import Proof.Inductive.ConstructorTelescopeRefinement
import Proof.Inductive.EvaluatorSequences

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- Successful primitive mutations used by constructor checking. Every edge retains the actual call, including its source term and returned handle. -/
inductive ConstructorMutation : check.Checker → check.Checker → Prop
  | whnf {before after term result} :
      check.Checker.whnf before term = ok (.Ok result, after) → ConstructorMutation before after
  | infer {before after term checking result} :
      check.Checker.infer before term checking = ok (.Ok result, after) → ConstructorMutation before after
  | inferSort {before after term checking result} :
      check.Checker.infer_sort before term checking = ok (.Ok result, after) → ConstructorMutation before after
  | defeq {before after left right} :
      check.Checker.defeq before left right = ok (.Ok true, after) → ConstructorMutation before after
  | local {before after type handle} :
      check.Checker.local before type none = ok (handle, after) → ConstructorMutation before after
  | subst {before body argument result terms} :
      term.Terms.subst before.en.t body argument = ok (result, terms) →
      ConstructorMutation before {en := {before.en with t := terms}}
  | substMany {before body arguments result terms} :
      term.Terms.subst_many before.en.t body arguments = ok (result, terms) →
      ConstructorMutation before {en := {before.en with t := terms}}
  | bind {before after vars body lambda closed} :
      check.Checker.bind before vars body lambda = ok (closed, after) → ConstructorMutation before after

/-- The exact primitive mutation sequence of an accepted constructor check. -/
inductive ConstructorMutations : check.Checker → check.Checker → Prop
  | nil {checker} : ConstructorMutations checker checker
  | cons {before middle after} : ConstructorMutation before middle →
      ConstructorMutations middle after → ConstructorMutations before after

/-- A single successful primitive supplies its mutation sequence. -/
theorem ConstructorMutation.steps {before after} (step : ConstructorMutation before after) :
    ConstructorMutations before after := .cons step .nil

/-- Constructor mutation sequences compose at their actual intermediate checker. -/
theorem ConstructorMutations.append {before middle after}
    (first : ConstructorMutations before middle) (second : ConstructorMutations middle after) :
    ConstructorMutations before after := by
  induction first with
  | nil => exact second
  | cons step tail ih => exact .cons step (ih second)

/-- Preservation of a checker predicate by its primitive calls composes through every constructor mutation. -/
theorem ConstructorMutations.preserves {predicate : check.Checker → Prop}
    (primitive : ∀ before after, ConstructorMutation before after → predicate before → predicate after)
    {before after} (steps : ConstructorMutations before after) (initial : predicate before) : predicate after := by
  induction steps with
  | nil => exact initial
  | cons step tail ih => exact ih (primitive _ _ step initial)

/-- Inspecting an inductive application retains the checker exactly, including its local telescope and caches. -/
theorem ind_app_checker_unchanged {before after term inds params levels result}
    (call : inductive.ind_app before term inds params levels = ok (result, after)) : after = before := by
  unfold inductive.ind_app at call
  repeat' dependency_step call
  all_goals cases Result.ok_injective call; rfl

/-- Accepted positivity checking records weak-head exposure, every local allocation, and every recursive body substitution in execution order. Application inspection contributes no mutation. -/
theorem positive_mutations (inds : Slice inductive.Ind) (params levels : Slice U32) :
    ∀ before term earlier xs recursive after,
      inductive.positive before term inds params levels earlier xs = ok (.Ok recursive, after) →
      ConstructorMutations before after := by
  intro before term earlier
  revert before term
  partial_induct inductive.positive
  intro rec ih before term xs recursive after call
  dsimp only at call
  obtain ⟨⟨verdict, normalized⟩, normalization, call⟩ := bind_eq_ok call
  cases verdict with
  | Err error => simp at call
  | Ok result =>
    have chain := (ConstructorMutation.whnf normalization).steps
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
    repeat' first
      | (guard_cursor_call call check.Checker.local
         obtain ⟨⟨handle, allocated⟩, allocation, call⟩ := bind_eq_ok call
         have chain := chain.append (ConstructorMutation.local allocation).steps)
      | (guard_cursor_call call term.Terms.subst
         obtain ⟨⟨body, terms⟩, substitution, call⟩ := bind_eq_ok call
         have chain := chain.append (ConstructorMutation.subst substitution).steps)
      | (guard_cursor_call call inductive.ind_app
         obtain ⟨⟨application, inspected⟩, inspection, call⟩ := bind_eq_ok call
         have same := ind_app_checker_unchanged inspection
         subst inspected)
      | dependency_step call
    all_goals first
      | exact chain.append (ih _ _ _ _ _ call)
      | (cases Result.ok_injective call; exact chain)
      | cases Result.ok_injective call

/-- The accepted constructor callback consists of parameter checking and comparison, or field checking, positivity, local allocation and, for a recursive field, closure of its shape. -/
theorem constructor_callback_mutations {next before position domain handle after closure back back1 back2 back3}
    (call : inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut11CheckerUsizeU32ResultOptionU32Error.call_mut
      next (before, position, domain) = ok (.Ok (some handle), after, closure, back, back1, back2, back3)) :
    ConstructorMutations before after := by
  rcases next with ⟨np, params, opened, result, inds, levels, recursiveFields, names, flag, shapes⟩
  by_cases below : position.val < np.val
  · obtain ⟨type, inferred, _, inference, comparison⟩ := constructor_callback_parameter_calls below call
    exact (ConstructorMutation.infer inference).steps.append (ConstructorMutation.defeq comparison).steps
  · obtain ⟨level, sorted, positive, shape, allocated, sorting, _, positivity, allocation, shaped⟩ :=
      constructor_callback_field_calls (Nat.le_of_not_lt below) call
    have field := (ConstructorMutation.inferSort sorting).steps.append
      ((positive_mutations inds params levels _ _ _ _ _ _ positivity).append (ConstructorMutation.local allocation).steps)
    rcases shaped with ⟨_, same, _⟩ | ⟨family, xs, binders, closed, _, _, closing, _⟩
    · subst same
      exact field
    · exact field.append (ConstructorMutation.bind closing).steps

/-- Constructor telescope opening retains domain substitution, callback checking, and final residual substitution in execution order. -/
theorem constructor_telescope_loop_mutations :
    ∀ back back1 back2 back3 before next values body out rest after closure final final1 final2 final3,
      check.Checker.telescope01check_ctorclosure_loop back back1 back2 back3 before next values body =
        ok (.Ok (out, rest), after, closure, final, final1, final2, final3) → ConstructorMutations before after := by
  partial_induct check.Checker.telescope01check_ctorclosure_loop
  intro rec ih back back1 back2 back3 before next values body out rest after closure final final1 final2 final3 call
  rcases next with ⟨np, params, opened, result, inds, levels, recursiveFields, names, flag, shapes⟩
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at call
  obtain ⟨node, indexed, call⟩ := bind_eq_ok call
  cases node <;> dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
  case Pi domain body =>
    obtain ⟨⟨substituted, terms⟩, substitution, call⟩ := bind_eq_ok call
    obtain ⟨⟨verdict, middle, next', callbackBack, callbackBack1, callbackBack2, callbackBack3⟩, callback, call⟩ :=
      bind_eq_ok call
    cases verdict with
    | Err error => simp at call
    | Ok value =>
      have supplied := constructor_callback_supplies callback
      cases value with
      | none => cases supplied
      | some handle =>
        dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
        obtain ⟨pushed, push, call⟩ := bind_eq_ok call
        exact (ConstructorMutation.substMany substitution).steps.append
          ((constructor_callback_mutations callback).append (ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ call))
  all_goals
    obtain ⟨⟨result, terms⟩, substitution, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact (ConstructorMutation.substMany substitution).steps

/-- Public constructor telescope opening has the exact mutation sequence of its loop. -/
theorem constructor_telescope_mutations {before next body out rest after closure closure1 closure2 closure3}
    (call : check.Checker.telescope01check_ctorclosure before body next =
      ok (.Ok (out, rest), after, closure, closure1, closure2, closure3)) :
    ConstructorMutations before after := by
  unfold check.Checker.telescope01check_ctorclosure at call
  rcases next with ⟨np, params, opened, result, inds, levels, recursiveFields, names, flag, shapes⟩
  obtain ⟨⟨verdict, checked, next', back, back1, back2, back3⟩, loop, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact constructor_telescope_loop_mutations _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ loop

/-- Every accepted constructor check composes its initial full sort check with telescope opening; final application and metadata guards retain the resulting checker. -/
theorem check_ctor_mutations {before after ctor inds params levels result names reflexive}
    (call : inductive.check_ctor before ctor inds params levels result names = ok (.Ok reflexive, after)) :
    ConstructorMutations before after := by
  unfold inductive.check_ctor at call
  obtain ⟨first, head, call⟩ := bind_eq_ok call
  obtain ⟨⟨verdict, inferred⟩, inference, call⟩ := bind_eq_ok call
  cases verdict with
  | Err error => simp at call
  | Ok level =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
    obtain ⟨⟨verdict, opened, closure, closure1, closure2, closure3⟩, opening, call⟩ := bind_eq_ok call
    cases verdict with
    | Err error => simp at call
    | Ok pair =>
      rcases pair with ⟨values, tail⟩
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
      obtain ⟨⟨application, inspected⟩, inspection, call⟩ := bind_eq_ok call
      have same := ind_app_checker_unchanged inspection
      subst inspected
      have chain := (ConstructorMutation.inferSort inference).steps.append
        (constructor_telescope_mutations opening)
      repeat' dependency_step call
      all_goals first | (cases Result.ok_injective call; exact chain) | cases Result.ok_injective call

/-- Constructor-loop acceptance composes every constructor's mutation sequence and retains the loop's final checker. -/
theorem check_ctors_loop_mutations (inds : Slice inductive.Ind) (params levels names : Slice U32) (result : U32) :
    ∀ iter before seen shapes outcome after,
      inductive.check_ctors_loop inds params levels names iter before result seen shapes = ok (.Ok outcome, after) →
      ConstructorMutations before after := by
  partial_induct inductive.check_ctors_loop
  intro rec ih iter before seen shapes outcome after call
  dsimp only at call
  obtain ⟨⟨item, next⟩, _, call⟩ := bind_eq_ok call
  cases item with
  | none => cases Result.ok_injective call; exact .nil
  | some ctor =>
    obtain ⟨⟨verdict, checked⟩, checking, call⟩ := bind_eq_ok call
    cases verdict with
    | Err error => simp at call
    | Ok flag =>
      have first := check_ctor_mutations checking
      rcases flag with ⟨reflexive, fieldShapes⟩
      cases reflexive <;> dsimp! only at call
      all_goals
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        exact first.append (ih _ _ _ _ _ _ call)

/-- Public constructor checking retains the exact primitive path to its accepted final checker. -/
theorem check_ctors_mutations {before after ctors inds params levels result names reflexive}
    (call : inductive.check_ctors before ctors inds params levels result names = ok (.Ok reflexive, after)) :
    ConstructorMutations before after := by
  unfold inductive.check_ctors at call
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at call
  exact check_ctors_loop_mutations inds params levels names result _ _ _ _ _ _ call

end Kernel.Proof.Inductive
