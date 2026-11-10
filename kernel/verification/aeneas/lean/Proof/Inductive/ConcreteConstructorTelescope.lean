import Proof.Inductive.ConstructorBindState
import Proof.Terms.Rebinding

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- Existing active readings retain their annotations when constructor checking extends both syntax and the explicit telescope. -/
theorem ConstructorStateExtension.expr {names before after source target handle expression}
    (extension : @ConstructorStateExtension names before after source target)
    (reading : ExprReads before.en.t before.en.env (localTypes source.context) handle expression) :
    ExprReads after.en.t after.en.env (localTypes target.context) handle expression :=
  exprReads_context_prefix (reading.mono extension.reading) extension.context

/-- The executable constructor telescope preserves its complete readable state and refines the source Π-prefix, including every actual domain substitution and callback. -/
theorem constructor_telescope_loop_state (names : verified_arena.Arena env.NameKey)
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) :
    ∀ back back1 back2 back3 before next values body out rest after closure final final1 final2 final3 accumulated
      source,
      check.Checker.telescope01check_ctorclosure_loop back back1 back2 back3 before next values body =
        ok (.Ok (out, rest), after, closure, final, final1, final2, final3) →
      ∀ state : ConstructorState names before,
      ExprReads before.en.t before.en.env (localTypes state.context) body source →
      List.Forall₂ (ExprReads before.en.t before.en.env (localTypes state.context)) values.val accumulated →
      (∀ parameter ∈ next.2.1.val, ∃ binder, OpenedLocal state parameter binder) →
      (∃ binders, List.Forall₂ (OpenedLocal state) next.2.2.1.val binders) →
      ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
        ∃ suffix result, TelescopeOpened (fun _ _ value => value.isSome = true) accumulated source suffix result ∧
          List.Forall₂ (ExprReads after.en.t after.en.env (localTypes target.context)) out.val (accumulated ++ suffix) ∧
          ExprReads after.en.t after.en.env (localTypes target.context) rest result := by
  partial_induct check.Checker.telescope01check_ctorclosure_loop
  intro rec ih back back1 back2 back3 before next values body out rest after closure final final1 final2 final3
    accumulated source call state input inputs parameters openedLocals
  have inputs' : List.Forall₂ (ExprReads before.en.t before.en.env (localTypes state.context)) values.deref.val accumulated := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using inputs
  rcases next with ⟨np, params, opened, level, inds, levels, recursiveFields, sourceNames, flag, shapes⟩
  obtain ⟨openedBinders, openedLocals⟩ := openedLocals
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at call
  obtain ⟨node, indexed, call⟩ := bind_eq_ok call
  have stored : (arenaData before.en.t.scope.nodes)[body.val]? = some node := by
    simpa using Terms.node_index indexed state.store.terms.nodes
  obtain ⟨actual, entry, shape⟩ := Terms.exprReads_node input
  have equal := Option.some.inj (entry.symm.trans stored)
  subst node
  cases shape with
  | pi domainRead bodyRead =>
    obtain ⟨⟨domain, terms⟩, substitution, call⟩ := bind_eq_ok call
    obtain ⟨⟨verdict, middle, next', callbackBack, callbackBack1, callbackBack2, callbackBack3⟩, callback, call⟩ :=
      bind_eq_ok call
    cases verdict with
    | Err error => simp at call
    | Ok raw =>
      have supplied := constructor_callback_supplies callback
      cases raw with
      | none => cases supplied
      | some handle =>
        obtain ⟨substitutedState, substitutionGrowth, substitutedRead⟩ :=
          constructorState_subst_many gate state domainRead inputs' substitution
        have substitutedParameters : ∀ parameter ∈ params.val, ∃ binder,
            OpenedLocal substitutedState parameter binder := by
          intro parameter member
          obtain ⟨binder, opened⟩ := parameters parameter member
          exact ⟨binder, opened.extend substitutionGrowth⟩
        obtain ⟨middleState, callbackGrowth, binder, handleOpened⟩ :=
          constructor_callback_state core readback gate substitutedState substitutedRead substitutedParameters
            (openedLocals.imp fun _ _ entry => entry.extend substitutionGrowth) callback
        have valueRead := handleOpened.1
        have firstGrowth := substitutionGrowth.trans callbackGrowth
        have nextParameters : ∀ parameter ∈ next'.2.1.val, ∃ binder, OpenedLocal middleState parameter binder := by
          rw [constructor_callback_parameters callback]
          intro parameter member
          obtain ⟨binder, opened⟩ := parameters parameter member
          exact ⟨binder, opened.extend firstGrowth⟩
        have nextOpened : ∃ binders, List.Forall₂ (OpenedLocal middleState) next'.2.2.1.val binders := by
          obtain ⟨opened', _, _, _, same, openedEq, _⟩ := constructor_callback_closure callback
          rw [same]
          refine ⟨openedBinders ++ [binder], ?_⟩
          rw [openedEq]
          exact List.rel_append (openedLocals.imp fun _ _ entry => entry.extend firstGrowth) (.cons handleOpened .nil)
        obtain ⟨pushed, push, call⟩ := bind_eq_ok call
        have valuesRead : List.Forall₂ (ExprReads middle.en.t middle.en.env (localTypes middleState.context))
            pushed.val (accumulated ++ [binder.expr]) := by
          rw [Levels.vec_push_val push]
          exact List.rel_append (inputs.imp (fun _ _ reading => firstGrowth.expr reading)) (.cons valueRead .nil)
        obtain ⟨target, tailGrowth, suffix, result, opening, outputRead, resultRead⟩ :=
          ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ call middleState (firstGrowth.expr bodyRead) valuesRead nextParameters
            nextOpened
        exact ⟨target, firstGrowth.trans tailGrowth, binder.expr :: suffix, result, .step rfl opening,
          by simpa only [List.append_assoc, List.singleton_append] using outputRead, resultRead⟩
  | bound | free | sort | const | app | lam | letE | proj | nat | str =>
    obtain ⟨⟨result, finalTerms⟩, substitution, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    obtain ⟨target, growth, resultRead⟩ := constructorState_subst_many gate state input inputs' substitution
    refine ⟨target, growth, [], _, .exhausted ?_, ?_, resultRead⟩
    · intro a b impossible
      cases impossible
    · simpa only [List.append_nil] using inputs.imp (fun _ _ reading => growth.expr reading)

/-- The public specialized constructor telescope needs active source and parameter readings; its callback preservation follows from the executable constructor-state proofs. -/
theorem constructor_telescope_state {names before next body out rest after closure closure1 closure2 closure3 source}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names before)
    (reading : ExprReads before.en.t before.en.env (localTypes state.context) body source)
    (parameters : ∀ parameter ∈ next.2.1.val, ∃ binder, OpenedLocal state parameter binder)
    (opened : next.2.2.1.val = [])
    (call : check.Checker.telescope01check_ctorclosure before body next =
      ok (.Ok (out, rest), after, closure, closure1, closure2, closure3)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      ∃ values result, TelescopeOpened (fun _ _ value => value.isSome = true) [] source values result ∧
        List.Forall₂ (ExprReads after.en.t after.en.env (localTypes target.context)) out.val values ∧
        ExprReads after.en.t after.en.env (localTypes target.context) rest result := by
  unfold check.Checker.telescope01check_ctorclosure at call
  rcases next with ⟨np, params, openedHandles, result, inds, levels, recursiveFields, sourceNames, flag, shapes⟩
  obtain ⟨⟨verdict, checked, finalClosure, back, back1, back2, back3⟩, loop, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  simpa only [List.nil_append] using constructor_telescope_loop_state names core readback gate
    _ _ _ _ before _ _ body out rest after _ back back1 back2 back3 [] source loop state reading
      (by simp [alloc.vec.Vec.new]) parameters ⟨[], by simp only [opened]; exact .nil⟩

/-- The final constructor guards inspect application shape and metadata without changing the telescope's returned checker. -/
theorem check_ctor_telescope_final {before after ctor inds params levels result names reflexive}
    (call : inductive.check_ctor before ctor inds params levels result names = ok (.Ok reflexive, after)) :
    ∃ first inferred level openedClosure recursiveClosure reflexiveClosure shapesClosure values tail,
      Slice.index_usize inds 0#usize = ok first ∧
      check.Checker.infer_sort before ctor.d.ty true = ok (.Ok level, inferred) ∧
      check.Checker.telescope01check_ctorclosure inferred ctor.d.ty
        (first.params, params, alloc.vec.Vec.new U32, result, inds, levels, alloc.vec.Vec.new U32, names, false,
          alloc.vec.Vec.new (Option U32)) =
        ok (.Ok (values, tail), after, openedClosure, recursiveClosure, reflexiveClosure, shapesClosure) := by
  unfold inductive.check_ctor at call
  obtain ⟨first, head, call⟩ := bind_eq_ok call
  obtain ⟨⟨verdict, inferred⟩, inference, call⟩ := bind_eq_ok call
  cases verdict with
  | Err error => simp at call
  | Ok level =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
    obtain ⟨⟨verdict, opened, openedClosure, recursiveClosure, reflexiveClosure, shapesClosure⟩, opening, call⟩ :=
      bind_eq_ok call
    cases verdict with
    | Err error => simp at call
    | Ok pair =>
      rcases pair with ⟨values, tail⟩
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
      obtain ⟨⟨application, inspected⟩, inspection, call⟩ := bind_eq_ok call
      have same := ind_app_checker_unchanged inspection
      subst inspected
      repeat' dependency_step call
      all_goals first
        | (cases Result.ok_injective call
           exact ⟨first, inferred, level, openedClosure, recursiveClosure, reflexiveClosure, shapesClosure, values, tail,
             head, inference, opening⟩)
        | cases Result.ok_injective call

/-- An accepted constructor check supplies its complete final readable state and source-aware telescope certificate from the concrete callback proofs. The closed source reading is independent of local allocations. -/
theorem check_ctor_concrete_telescope {names before after ctor inds params levels result sourceNames reflexive source}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names before)
    (reading : ExprReads before.en.t before.en.env noLocals ctor.d.ty source)
    (parameters : ∀ parameter ∈ params.val, ∃ binder, OpenedLocal state parameter binder)
    (call : inductive.check_ctor before ctor inds params levels result sourceNames = ok (.Ok reflexive, after)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      Nonempty (CheckedConstructorTelescope before ctor inds params levels result sourceNames source) := by
  obtain ⟨first, inferred, level, openedClosure, recursiveClosure, reflexiveClosure, shapesClosure, values, tail,
    headCall, inferCall, telescopeCall⟩ := check_ctor_telescope_final call
  have active : ExprReads before.en.t before.en.env (localTypes state.context) ctor.d.ty source :=
    exprReads_assignment_mono reading (by intro index type impossible; cases impossible)
  obtain ⟨sorted, sortingGrowth⟩ := constructorState_infer_sort core gate state active inferCall
  have paramsRead : ∀ parameter ∈ params.val, ∃ binder, OpenedLocal sorted parameter binder := by
    intro parameter member
    obtain ⟨binder, opened⟩ := parameters parameter member
    exact ⟨binder, opened.extend sortingGrowth⟩
  obtain ⟨target, openingGrowth, expressions, residual, opening, fieldReadings, resultRead⟩ :=
    constructor_telescope_state core readback gate sorted (sortingGrowth.expr active) paramsRead
      (by simp [alloc.vec.Vec.new]) telescopeCall
  refine ⟨target, sortingGrowth.trans openingGrowth, ⟨{
    first := first, inferred := inferred, level := level, opened := after,
    openedClosure := openedClosure, recursiveClosure := recursiveClosure, reflexiveClosure := reflexiveClosure,
    shapesClosure := shapesClosure, values := values, tail := tail, assignment := target.ambient.assignment,
    valuesRead := expressions, residual := residual,
    sourceInvariant := state.store.rebind (fun index => ⟨target.ambient.types index, rfl⟩),
    sourceRead := exprReads_assignment_mono reading (by intro index type impossible; cases impossible),
    headCall := headCall, inferCall := inferCall, telescopeCall := telescopeCall,
    invariant := target.store, opening := opening,
    fieldReadings := fieldReadings.imp (fun _ _ reading => target.ambient.reads reading) }⟩⟩

/-- Concrete constructor-loop execution threads source readings, parameter readings and complete checker states, and retains the actual source telescope certificate of every constructor. -/
theorem check_ctors_loop_concrete_telescopes (names : verified_arena.Arena env.NameKey)
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (inds : Slice inductive.Ind) (params levels sourceNames : Slice U32)
    (result : U32) (sources : inductive.Ctor → ConLeche.Expr) :
    ∀ iter before seen shapes outcome after,
      inductive.check_ctors_loop inds params levels sourceNames iter before result seen shapes =
        ok (.Ok outcome, after) →
      ∀ state : ConstructorState names before,
      (∀ ctor ∈ iter.slice.val.drop iter.i,
        ExprReads before.en.t before.en.env noLocals ctor.d.ty (sources ctor)) →
      (∀ parameter ∈ params.val, ∃ binder, OpenedLocal state parameter binder) →
      ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
        ∀ ctor ∈ iter.slice.val.drop iter.i, ∃ start finish flag,
          inductive.check_ctor start ctor inds params levels result sourceNames = ok (.Ok flag, finish) ∧
          Nonempty (CheckedConstructorTelescope start ctor inds params levels result sourceNames (sources ctor)) := by
  partial_induct inductive.check_ctors_loop
  intro rec ih iter before seen shapes outcome after call state readings parameters
  dsimp only at call
  obtain ⟨⟨item, next⟩, step, call⟩ := bind_eq_ok call
  have remaining := slice_next_remaining inductive.Ctor _ _ _ step
  cases item with
  | none =>
    cases Result.ok_injective call
    refine ⟨state, ⟨rfl, List.prefix_refl _, List.prefix_refl _, ?_, List.prefix_refl _, .refl _, .refl _ _, rfl⟩, ?_⟩
    · exact .refl _ _ _
    · simp [remaining]
  | some ctor =>
    dsimp only at remaining
    rw [remaining] at readings
    obtain ⟨⟨checked, middle⟩, checking, call⟩ := bind_eq_ok call
    cases checked with
    | Err error => simp at call
    | Ok flag =>
      obtain ⟨current, firstGrowth, certificate⟩ := check_ctor_concrete_telescope core readback gate state
        (readings ctor (by simp)) parameters checking
      have tailReadings : ∀ item ∈ next.slice.val.drop next.i,
          ExprReads middle.en.t middle.en.env noLocals item.d.ty (sources item) := by
        intro item member
        exact (readings item (by simp [member])).mono firstGrowth.reading
      have nextParameters : ∀ parameter ∈ params.val, ∃ binder, OpenedLocal current parameter binder := by
        intro parameter member
        obtain ⟨binder, opened⟩ := parameters parameter member
        exact ⟨binder, opened.extend firstGrowth⟩
      rcases flag with ⟨reflexive, fieldShapes⟩
      cases reflexive <;> dsimp! only at call
      all_goals
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨target, tailGrowth, sites⟩ := ih _ _ _ _ _ _ call current tailReadings nextParameters
        refine ⟨target, firstGrowth.trans tailGrowth, ?_⟩
        rw [remaining]
        intro item member
        rcases List.mem_cons.mp member with rfl | member
        · exact ⟨before, middle, _, checking, certificate⟩
        · exact sites item member

/-- The public constructor loop supplies exact source arities and representable metadata counts, with no callback or per-constructor certification premise. -/
theorem check_ctors_concrete_counts {names before after ctors inds params levels result sourceNames reflexive}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names before)
    (sources : inductive.Ctor → ConLeche.Expr)
    (readings : ∀ ctor ∈ ctors.val, ExprReads before.en.t before.en.env noLocals ctor.d.ty (sources ctor))
    (parameters : ∀ parameter ∈ params.val, ∃ binder, OpenedLocal state parameter binder)
    (call : inductive.check_ctors before ctors inds params levels result sourceNames = ok (.Ok reflexive, after)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      ∀ ctor ∈ ctors.val, ∃ first,
        Slice.index_usize inds 0#usize = ok first ∧
        piArity (sources ctor) = first.params.val + ctor.fields.val ∧ ctor.fields.val ≤ U32.max := by
  unfold inductive.check_ctors at call
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at call
  obtain ⟨target, growth, sites⟩ := check_ctors_loop_concrete_telescopes names core readback gate inds params levels
    sourceNames result sources _ _ _ _ _ _ call state (by simpa using readings) parameters
  refine ⟨target, growth, ?_⟩
  intro ctor member
  obtain ⟨start, finish, flag, checked, ⟨certificate⟩⟩ := sites ctor (by simpa using member)
  exact ⟨certificate.first, certificate.headCall, certificate.count checked, certificate.fields_bound checked⟩

end Kernel.Proof.Inductive
