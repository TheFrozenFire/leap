import Proof.Inductive.ComputationCheckingFrame
import Proof.Inductive.RestoredCheckingFrame
import Proof.Inductive.IteratorRemaining

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Each computation-rule check runs with exactly the phase's declaration environment, including rules whose validation is still pending. -/
theorem check_computation_rules_loop_environments :
    ∀ iter before after,
      inductive.check_computation_rules_loop iter before = ok (.Ok (), after) →
      ∀ declaration ∈ iter.slice.val.drop iter.i, ∃ start finish,
        inductive.check_recursor_rules start declaration = ok (.Ok (), finish) ∧
        start.env = before.env ∧ finish.env = before.env := by
  partial_induct inductive.check_computation_rules_loop
  intro rec ih iter before after run
  dsimp only at run
  obtain ⟨⟨item, next⟩, step, run⟩ := bind_eq_ok run
  have remaining := slice_next_remaining env.Decl _ _ _ step
  cases item with
  | none => simp only [remaining, List.not_mem_nil, false_implies, implies_true]
  | some declaration =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
    obtain ⟨⟨verdict, middle⟩, checked, run⟩ := bind_eq_ok run
    have environment := congrArg parse.Input.env (check_recursor_rules_frame checked)
    cases verdict with
    | Err error => simp at run
    | Ok result =>
      cases result
      have tail := ih _ _ _ run
      dsimp only at remaining
      rw [remaining]
      intro item member
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨before, middle, checked, rfl, environment⟩
      · obtain ⟨start, finish, call, startEnv, finishEnv⟩ := tail item member
        exact ⟨start, finish, call, startEnv.trans environment, finishEnv.trans environment⟩

/-- Computation-rule validation observes every provisional binding unchanged at each actual recursor-check boundary. -/
theorem check_computation_rules_generated_bindings {before after declarations}
    (run : inductive.check_computation_rules before declarations = ok (.Ok (), after))
    (installed : ∀ declaration ∈ declarations.val,
      lookupDecl before.env declaration.name = ok (some declaration)) :
    ∀ declaration ∈ declarations.val, ∃ start finish,
      inductive.check_recursor_rules start declaration = ok (.Ok (), finish) ∧
      ∀ generated ∈ declarations.val,
        lookupDecl start.env generated.name = ok (some generated) ∧
        lookupDecl finish.env generated.name = ok (some generated) := by
  unfold inductive.check_computation_rules at run
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at run
  intro declaration member
  obtain ⟨start, finish, call, startEnv, finishEnv⟩ :=
    check_computation_rules_loop_environments _ _ _ run declaration (by simpa using member)
  exact ⟨start, finish, call, fun generated member => by
    rw [startEnv, finishEnv]
    exact ⟨installed generated member, installed generated member⟩⟩

/-- Each restored-type check runs with the entire restored package already installed, including rule bodies whose full inference has not yet run. -/
theorem check_all_restored_loop_environments :
    ∀ iter before after,
      inductive.check_all_restored_loop iter before = ok (.Ok (), after) →
      ∀ declaration ∈ iter.slice.val.drop iter.i, ∃ start finish,
        inductive.check_restored start declaration = ok (.Ok (), finish) ∧
        start.env = before.env ∧ finish.env = before.env := by
  partial_induct inductive.check_all_restored_loop
  intro rec ih iter before after run
  dsimp only at run
  obtain ⟨⟨item, next⟩, step, run⟩ := bind_eq_ok run
  have remaining := slice_next_remaining env.Decl _ _ _ step
  cases item with
  | none => simp only [remaining, List.not_mem_nil, false_implies, implies_true]
  | some declaration =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
    obtain ⟨⟨verdict, middle⟩, checked, run⟩ := bind_eq_ok run
    have environment := congrArg parse.Input.env (check_restored_frame checked)
    cases verdict with
    | Err error => simp at run
    | Ok result =>
      cases result
      have tail := ih _ _ _ run
      dsimp only at remaining
      rw [remaining]
      intro item member
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨before, middle, checked, rfl, environment⟩
      · obtain ⟨start, finish, call, startEnv, finishEnv⟩ := tail item member
        exact ⟨start, finish, call, startEnv.trans environment, finishEnv.trans environment⟩

/-- Restored-type validation keeps every provisional restored declaration visible at every actual check boundary. -/
theorem check_all_restored_generated_bindings {before after declarations}
    (run : inductive.check_all_restored before declarations = ok (.Ok (), after))
    (installed : ∀ declaration ∈ declarations.val,
      lookupDecl before.env declaration.name = ok (some declaration)) :
    ∀ declaration ∈ declarations.val, ∃ start finish,
      inductive.check_restored start declaration = ok (.Ok (), finish) ∧
      ∀ generated ∈ declarations.val,
        lookupDecl start.env generated.name = ok (some generated) ∧
        lookupDecl finish.env generated.name = ok (some generated) := by
  unfold inductive.check_all_restored at run
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at run
  intro declaration member
  obtain ⟨start, finish, call, startEnv, finishEnv⟩ :=
    check_all_restored_loop_environments _ _ _ run declaration (by simpa using member)
  exact ⟨start, finish, call, fun generated member => by
    rw [startEnv, finishEnv]
    exact ⟨installed generated member, installed generated member⟩⟩

/-- Computation-rule validation creates a checker over the phase's exact environment and declared universe parameters, then runs subject-reduction checks before returning its syntax and store. -/
theorem check_recursor_rules_checker {before after declaration}
    (run : inductive.check_recursor_rules before declaration = ok (.Ok (), after)) :
    ∃ checker checked,
      check.Checker.new before.t before.env before.checks declaration.params = ok checker ∧
      checker.en.env = before.env ∧
      inductive.recursor_rules_preserve_types checker declaration = ok (.Ok (), checked) ∧
      after = {before with t := checked.en.t, checks := checked.en.s} := by
  unfold inductive.check_recursor_rules at run
  obtain ⟨⟨terms, _⟩, takenTerms, run⟩ := bind_eq_ok run
  have termsEq : terms = before.t := mem_take_original takenTerms
  subst terms
  obtain ⟨⟨store, _⟩, takenStore, run⟩ := bind_eq_ok run
  have storeEq : store = before.checks := mem_take_original takenStore
  subst store
  obtain ⟨params, copied, run⟩ := bind_eq_ok run
  have paramsEq := Reader.vec_clone_result (clone := core.clone.CloneU32) (fun _ => rfl) copied
  subst params
  obtain ⟨checker, created, run⟩ := bind_eq_ok run
  obtain ⟨⟨result, checked⟩, checking, run⟩ := bind_eq_ok run
  simp only [check.Checker.into_parts, nbe.Engine.into_parts, bind_ok] at run
  cases Result.ok_injective run
  exact ⟨checker, checked, created, (checker_new_shape created).2.1, checking, rfl⟩

/-- The live checker performing each computation-rule validation sees the complete provisional generated package. Rule validation does not hide rules whose own check is pending. -/
theorem check_computation_rules_generated_checkers {before after declarations}
    (run : inductive.check_computation_rules before declarations = ok (.Ok (), after))
    (installed : ∀ declaration ∈ declarations.val,
      lookupDecl before.env declaration.name = ok (some declaration)) :
    ∀ declaration ∈ declarations.val, ∃ checker checked,
      inductive.recursor_rules_preserve_types checker declaration = ok (.Ok (), checked) ∧
      ∀ generated ∈ declarations.val,
        lookupDecl checker.en.env generated.name = ok (some generated) := by
  intro declaration member
  obtain ⟨start, finish, call, present⟩ := check_computation_rules_generated_bindings run installed declaration member
  obtain ⟨checker, checked, _, environment, checking, _⟩ := check_recursor_rules_checker call
  exact ⟨checker, checked, checking, fun generated member => by
    rw [environment]
    exact (present generated member).1⟩

/-- Restored-declaration validation creates a checker over the phase's exact environment and declared universe parameters, then runs the full signature and rule checks before returning its syntax and store. -/
theorem check_restored_checker {before after declaration}
    (run : inductive.check_restored before declaration = ok (.Ok (), after)) :
    ∃ checker checked,
      check.Checker.new before.t before.env before.checks declaration.params = ok checker ∧
      checker.en.env = before.env ∧
      inductive.restored_types checker declaration = ok (.Ok (), checked) ∧
      after = {before with t := checked.en.t, checks := checked.en.s} := by
  unfold inductive.check_restored at run
  obtain ⟨⟨terms, _⟩, takenTerms, run⟩ := bind_eq_ok run
  have termsEq : terms = before.t := mem_take_original takenTerms
  subst terms
  obtain ⟨⟨store, _⟩, takenStore, run⟩ := bind_eq_ok run
  have storeEq : store = before.checks := mem_take_original takenStore
  subst store
  obtain ⟨params, copied, run⟩ := bind_eq_ok run
  have paramsEq := Reader.vec_clone_result (clone := core.clone.CloneU32) (fun _ => rfl) copied
  subst params
  obtain ⟨checker, created, run⟩ := bind_eq_ok run
  obtain ⟨⟨result, checked⟩, checking, run⟩ := bind_eq_ok run
  simp only [check.Checker.into_parts, nbe.Engine.into_parts, bind_ok] at run
  cases Result.ok_injective run
  exact ⟨checker, checked, created, (checker_new_shape created).2.1, checking, rfl⟩

/-- Every live restored-declaration checker sees the complete provisional restored package, including rules whose full inference is pending. -/
theorem check_all_restored_generated_checkers {before after declarations}
    (run : inductive.check_all_restored before declarations = ok (.Ok (), after))
    (installed : ∀ declaration ∈ declarations.val,
      lookupDecl before.env declaration.name = ok (some declaration)) :
    ∀ declaration ∈ declarations.val, ∃ checker checked,
      inductive.restored_types checker declaration = ok (.Ok (), checked) ∧
      ∀ generated ∈ declarations.val,
        lookupDecl checker.en.env generated.name = ok (some generated) := by
  intro declaration member
  obtain ⟨start, finish, call, present⟩ := check_all_restored_generated_bindings run installed declaration member
  obtain ⟨checker, checked, _, environment, checking, _⟩ := check_restored_checker call
  exact ⟨checker, checked, checking, fun generated member => by
    rw [environment]
    exact (present generated member).1⟩

end Kernel.Proof.Inductive
