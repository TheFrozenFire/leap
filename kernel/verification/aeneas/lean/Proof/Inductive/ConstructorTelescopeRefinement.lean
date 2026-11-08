import Proof.Inductive.CheckedExtractionCount

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- The constructor callback retains its exact returned closure and checker; its backward closure only transports the recursive flag. -/
noncomputable def constructorTelescopeCallback : core.ops.function.FnMut inductive.check_ctor.closure
    (check.Checker × Usize × U32)
    ((core.result.Result (Option U32) error_ast.Error) × check.Checker) where
  FnOnceInst := ⟨fun next input => do
    let (result, checker, _, _) ←
      inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut8CheckerUsizeU32ResultOptionU32Error.call_mut next input
    ok (result, checker)⟩
  call_mut next input := do
    let (result, checker, closure, _) ←
      inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut8CheckerUsizeU32ResultOptionU32Error.call_mut next input
    ok ((result, checker), closure)

set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- The specialized constructor telescope and the generic telescope execute the same forward callbacks. The generated backward closures affect only the final recursive flag. -/
theorem constructor_telescope_loop_forward :
    ∀ back before next values body out rest after closure finalBack,
      check.Checker.telescope01check_ctorclosure_loop back before next values body =
        ok (.Ok (out, rest), after, closure, finalBack) →
      check.Checker.telescope_loop constructorTelescopeCallback before next values body =
        ok (.Ok (out, rest), after) := by
  partial_induct check.Checker.telescope01check_ctorclosure_loop
  intro rec ih back before next values body out rest after closure finalBack h
  rw [check.Checker.telescope_loop.eq_def]
  rcases next with ⟨np, params, result, inds, levels, names, flag⟩
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h ⊢
  obtain ⟨node, indexed, h⟩ := bind_eq_ok h
  rw [indexed]
  simp only [bind_ok]
  cases node with
  | Pi domain tail =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h ⊢
    obtain ⟨⟨openedDomain, terms⟩, substitution, h⟩ := bind_eq_ok h
    rw [substitution]
    simp only [bind_ok, constructorTelescopeCallback]
    try dsimp! (config := {zeta := true, iota := true, proj := true}) only
    obtain ⟨⟨verdict, middle, next, callbackBack⟩, call, h⟩ := bind_eq_ok h
    rw [call]
    simp only [bind_ok]
    dsimp! (config := {zeta := true, iota := true, proj := true}) only
    simp only [bind_ok]
    cases verdict with
    | Err error => simp at h
    | Ok value =>
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h ⊢
      cases value with
      | none =>
        dsimp! (config := {zeta := true, iota := true, proj := true}) only at h ⊢
        obtain ⟨⟨residual, finalTerms⟩, substitution, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        simp only [substitution, bind_ok]
        rfl
      | some handle =>
        dsimp! (config := {zeta := true, iota := true, proj := true}) only at h ⊢
        obtain ⟨pushed, push, h⟩ := bind_eq_ok h
        rw [push]
        simp only [bind_ok]
        exact ih _ _ _ _ _ _ _ _ _ _ h
  | _ =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h ⊢
    obtain ⟨⟨residual, finalTerms⟩, substitution, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    simp only [substitution, bind_ok]
    rfl

/-- Every successful constructor callback supplies a parameter or a newly allocated field; it never stops on a Π. -/
theorem constructor_callback_supplies {next before position domain value after closure back}
    (call : inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut8CheckerUsizeU32ResultOptionU32Error.call_mut
      next (before, position, domain) = ok (.Ok value, after, closure, back)) : value.isSome = true := by
  unfold inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut8CheckerUsizeU32ResultOptionU32Error.call_mut at call
  rcases next with ⟨np, params, result, inds, levels, names, flag⟩
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
  repeat' dependency_step call
  all_goals first | (cases Result.ok_injective call; rfl) | cases Result.ok_injective call

/-- Successful specialized opening inherits generic telescope refinement, retaining source readings and all store invariants. The callback contract is required only for the actual forward callback. -/
theorem constructor_telescope_refines {valid accept environment locals before next body out rest after closure source}
    (contract : TelescopeCallback constructorTelescopeCallback valid accept before.en.t environment locals)
    (environmentEq : before.en.env = environment) (nextValid : valid next [])
    (invariant : Terms.StoreInvariant before.en.t environment locals)
    (reading : ExprReads before.en.t environment locals body source)
    (call : check.Checker.telescope01check_ctorclosure before body next = ok (.Ok (out, rest), after, closure)) :
    after.en.env = environment ∧ Terms.StoreInvariant after.en.t environment locals ∧
    ReadingExtends before.en.t after.en.t environment environment ∧
    ∃ values result, TelescopeOpened accept [] source values result ∧
      List.Forall₂ (ExprReads after.en.t environment locals) out.val values ∧
      ExprReads after.en.t environment locals rest result := by
  unfold check.Checker.telescope01check_ctorclosure at call
  rcases next with ⟨np, params, result, inds, levels, names, flag⟩
  obtain ⟨⟨verdict, checked, finalClosure, back⟩, loop, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  have forward := constructor_telescope_loop_forward _ _ _ _ _ _ _ _ _ _ loop
  simpa only [List.nil_append] using checker_telescope_loop_refines constructorTelescopeCallback valid accept
    environment locals contract before _ _ body out rest after [] source environmentEq nextValid
    ⟨.refl _, .refl _, .refl _⟩ invariant reading (by simp [alloc.vec.Vec.new]) forward

/-- Source-aware forward callback refinement constructs the exact accepted constructor telescope certificate. Sort inference and the telescope retain their actual generated calls. -/
theorem check_ctor_telescope_certificate {before after ctor inds params levels result names reflexive source assignment}
    (invariant : Terms.StoreInvariant before.en.t before.en.env assignment)
    (reading : ExprReads before.en.t before.en.env assignment ctor.d.ty source)
    (inferenceStorage : ∀ level inferred,
      check.Checker.infer_sort before ctor.d.ty true = ok (.Ok level, inferred) →
      inferred.en.env = before.en.env ∧ Terms.StoreInvariant inferred.en.t before.en.env assignment ∧
        ReadingExtends before.en.t inferred.en.t before.en.env before.en.env)
    (callbackStorage : ∀ first level inferred,
      Slice.index_usize inds 0#usize = ok first →
      check.Checker.infer_sort before ctor.d.ty true = ok (.Ok level, inferred) →
      ∃ valid, valid (first.params, params, result, inds, levels, names, false) [] ∧
        TelescopeCallback constructorTelescopeCallback valid (fun _ _ value => value.isSome = true)
          inferred.en.t before.en.env assignment)
    (checked : inductive.check_ctor before ctor inds params levels result names = ok (.Ok reflexive, after)) :
    Nonempty (CheckedConstructorTelescope before ctor inds params levels result names source) := by
  obtain ⟨first, inferred, level, opened, closure, values, tail, headCall, inferCall, telescopeCall, _⟩ :=
    check_ctor_opened_fields checked
  obtain ⟨environmentEq, inferredInvariant, growth⟩ := inferenceStorage level inferred inferCall
  obtain ⟨valid, nextValid, contract⟩ := callbackStorage first level inferred headCall inferCall
  obtain ⟨openedEnvironment, openedInvariant, _, expressions, residual, opening, fieldReadings, _⟩ :=
    constructor_telescope_refines contract environmentEq nextValid inferredInvariant (reading.mono growth) telescopeCall
  exact ⟨⟨first, inferred, level, opened, closure, values, tail, assignment, expressions, residual,
    invariant, reading, headCall, inferCall, telescopeCall, by simpa only [openedEnvironment] using openedInvariant, opening, by simpa only [openedEnvironment] using fieldReadings⟩⟩

/-- Constructor checking retains an actual successful check and its complete telescope certificate for every remaining constructor in order. The per-call certificate hypothesis is applied at each call's actual checker state. -/
theorem check_ctors_loop_telescope_certificates (inds : Slice inductive.Ind) (params levels names : Slice U32) (result : U32)
    (sources : inductive.Ctor → ConLeche.Expr)
    (certify : ∀ before after ctor reflexive,
      inductive.check_ctor before ctor inds params levels result names = ok (.Ok reflexive, after) →
      Nonempty (CheckedConstructorTelescope before ctor inds params levels result names (sources ctor))) :
    ∀ iter before seen reflexive after,
      inductive.check_ctors_loop inds params levels names iter before result seen = ok (.Ok reflexive, after) →
      ∀ ctor ∈ iter.slice.val.drop iter.i, ∃ start finish flag,
        inductive.check_ctor start ctor inds params levels result names = ok (.Ok flag, finish) ∧
        Nonempty (CheckedConstructorTelescope start ctor inds params levels result names (sources ctor)) := by
  partial_induct inductive.check_ctors_loop
  intro rec ih iter before seen reflexive after h
  dsimp only at h
  obtain ⟨⟨item, next⟩, step, h⟩ := bind_eq_ok h
  have remaining := slice_next_remaining inductive.Ctor _ _ _ step
  cases item with
  | none => simp [remaining]
  | some ctor =>
    obtain ⟨⟨checked, middle⟩, call, h⟩ := bind_eq_ok h
    cases checked with
    | Err error => simp at h
    | Ok flag =>
      have certificate := certify before middle ctor flag call
      cases flag <;> dsimp! only at h
      all_goals
        have tail := ih _ _ _ _ _ h
        dsimp only at remaining
        rw [remaining]
        intro item member
        rcases List.mem_cons.mp member with rfl | member
        · exact ⟨before, middle, _, call, certificate⟩
        · exact tail item member

/-- Public constructor checking supplies the source count equation for every constructor once its callback invariant is established at the actual checking boundaries. -/
theorem check_ctors_telescope_counts {before after ctors inds params levels result names reflexive}
    (sources : inductive.Ctor → ConLeche.Expr)
    (certify : ∀ before after ctor reflexive,
      inductive.check_ctor before ctor inds params levels result names = ok (.Ok reflexive, after) →
      Nonempty (CheckedConstructorTelescope before ctor inds params levels result names (sources ctor)))
    (checked : inductive.check_ctors before ctors inds params levels result names = ok (.Ok reflexive, after)) :
    ∀ ctor ∈ ctors.val, ∃ first,
      Slice.index_usize inds 0#usize = ok first ∧ piArity (sources ctor) = first.params.val + ctor.fields.val := by
  unfold inductive.check_ctors at checked
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at checked
  intro ctor member
  obtain ⟨start, finish, flag, call, ⟨certificate⟩⟩ :=
    check_ctors_loop_telescope_certificates inds params levels names result sources certify _ _ _ _ _ checked
      ctor (by simpa using member)
  exact ⟨certificate.first, certificate.headCall, certificate.count call⟩

end Kernel.Proof.Inductive
