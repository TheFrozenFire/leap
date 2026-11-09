import Proof.Inductive.ConcreteConstructorTelescope
import Proof.Inductive.StoredSyntax

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

/-- Each field callback retains its actual sort inference and conditional
universe bound in the complete output state. The guard is interpreted in the
store where it executes, before positivity can allocate further locals. -/
theorem constructor_callback_field_checked
    {names before after np params result inds levels sourceNames flag position domain handle closure back expression resultLevel}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names before)
    (field : np.val ≤ position.val)
    (domainRead : ExprReads before.en.t before.en.env (localTypes state.context) domain expression)
    (resultRead : LevelReads before.en.env.name_keys before.en.t.u.levels result resultLevel)
    (call : inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut8CheckerUsizeU32ResultOptionU32Error.call_mut
      (np, params, result, inds, levels, sourceNames, flag) (before, position, domain) =
        ok (.Ok (some handle), after, closure, back)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      ∃ code level, InferD target.world target.frame .io (.mk id []) domain code ∧
        WhnfD target.world target.frame code (.sort (fun valuation => level.eval valuation)) ∧
        (¬ LevelEq resultLevel .zero → LevelLE level resultLevel) ∧
        ∃ index, ExprReads after.en.t after.en.env (localTypes target.context) handle
          (.fvar index expression) := by
  obtain ⟨levelHandle, sorted, positive, sorting, guard, positivity, allocation⟩ :=
    constructor_callback_field_calls field call
  obtain ⟨sortedState, sortingGrowth, code, level, typing, reduced, levelRead⟩ :=
    constructorState_infer_sort_checked core gate state domainRead sorting
  have resultRead' := resultRead.mono sortingGrowth.reading.names sortingGrowth.reading.levels
  have bound := constructor_field_level_guard levelRead resultRead' sortedState.store.terms.levels.zero_reads guard
  obtain ⟨positiveState, positivityGrowth⟩ := positive_constructorState names core readback gate
    inds params levels _ _ _ positivity sortedState _ (sortingGrowth.expr domainRead)
  obtain ⟨target, allocationGrowth, handleRead⟩ := constructorState_local gate positiveState
    (positivityGrowth.expr (sortingGrowth.expr domainRead)) allocation
  have growth := positivityGrowth.trans allocationGrowth
  exact ⟨target, sortingGrowth.trans growth, code, level, growth.derives typing,
    growth.derives reduced, bound, positiveState.context.length, handleRead⟩

/-- The actual full constructor-signature check survives all telescope substitutions, positivity callbacks and field allocations. The final state retains the original signature's check and its sort witness; no fresh inference of an opened codomain is asserted. -/
theorem check_ctor_concrete_typing {names before after ctor inds params levels result sourceNames reflexive expression}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names before)
    (reading : ExprReads before.en.t before.en.env noLocals ctor.d.ty expression)
    (parameters : ∀ parameter ∈ params.val, ∃ expr,
      ExprReads before.en.t before.en.env (localTypes state.context) parameter expr)
    (call : inductive.check_ctor before ctor inds params levels result sourceNames = ok (.Ok reflexive, after)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      (∃ (type : CVal) (level : ConLeche.Level), InferD target.world target.frame .full (.mk id []) ctor.d.ty type ∧
        WhnfD target.world target.frame type (.sort (fun valuation => level.eval valuation))) ∧
      Nonempty (CheckedConstructorType target.world state.frame.params ctor.d.ty) := by
  obtain ⟨first, inferred, level, closure, values, tail, headCall, inferCall, telescopeCall⟩ :=
    check_ctor_telescope_final call
  have active : ExprReads before.en.t before.en.env (localTypes state.context) ctor.d.ty expression :=
    exprReads_assignment_mono reading (by intro index type impossible; cases impossible)
  obtain ⟨sorted, sortingGrowth, type, sort, checked, reduced, _⟩ :=
    constructorState_infer_sort_checked core gate state active inferCall
  have paramsRead : ∀ parameter ∈ params.val, ∃ expr,
      ExprReads inferred.en.t inferred.en.env (localTypes sorted.context) parameter expr := by
    intro parameter member
    obtain ⟨expr, parameterRead⟩ := parameters parameter member
    exact ⟨expr, sortingGrowth.expr parameterRead⟩
  obtain ⟨target, openingGrowth, _⟩ := constructor_telescope_state core readback gate sorted
    (sortingGrowth.expr active) paramsRead telescopeCall
  have growth := sortingGrowth.trans openingGrowth
  have finalCheck := openingGrowth.derives checked
  have finalSort := openingGrowth.derives reduced
  have finalReading := reading.mono growth.reading
  exact ⟨target, growth, ⟨type, sort, finalCheck, finalSort⟩,
    ⟨checkedConstructorType_of_inv target.invariant finalReading
      ⟨target.frame, type, growth.frame.params, finalCheck⟩⟩⟩

/-- Every constructor's initial full signature check is retained in the final loop world, even when later constructors allocate locals and syntax. -/
theorem check_ctors_loop_concrete_typing (names : verified_arena.Arena env.NameKey)
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (inds : Slice inductive.Ind) (params levels sourceNames : Slice U32)
    (result : U32) (sources : inductive.Ctor → ConLeche.Expr) :
    ∀ iter before seen reflexive after,
      inductive.check_ctors_loop inds params levels sourceNames iter before result seen = ok (.Ok reflexive, after) →
      ∀ state : ConstructorState names before,
      (∀ ctor ∈ iter.slice.val.drop iter.i,
        ExprReads before.en.t before.en.env noLocals ctor.d.ty (sources ctor)) →
      (∀ parameter ∈ params.val, ∃ expr,
        ExprReads before.en.t before.en.env (localTypes state.context) parameter expr) →
      ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
        ∀ ctor ∈ iter.slice.val.drop iter.i,
          Nonempty (CheckedConstructorType target.world state.frame.params ctor.d.ty) := by
  partial_induct inductive.check_ctors_loop
  intro rec ih iter before seen reflexive after call state readings parameters
  dsimp only at call
  obtain ⟨⟨item, next⟩, step, call⟩ := bind_eq_ok call
  have remaining := slice_next_remaining inductive.Ctor _ _ _ step
  cases item with
  | none =>
    cases Result.ok_injective call
    refine ⟨state, ⟨rfl, List.prefix_refl _, List.prefix_refl _,
      TermsWorldExtends.refl _ _ _, List.prefix_refl _, .refl _, .refl _ _⟩, ?_⟩
    simp [remaining]
  | some ctor =>
    dsimp only at remaining
    rw [remaining] at readings
    obtain ⟨⟨checked, middle⟩, checking, call⟩ := bind_eq_ok call
    cases checked with
    | Err error => simp at call
    | Ok flag =>
      obtain ⟨current, firstGrowth, _, ⟨certificate⟩⟩ := check_ctor_concrete_typing core readback gate state
        (readings ctor (by simp)) parameters checking
      have tailReadings : ∀ item ∈ next.slice.val.drop next.i,
          ExprReads middle.en.t middle.en.env noLocals item.d.ty (sources item) := by
        intro item member
        exact (readings item (by simp [member])).mono firstGrowth.reading
      have nextParameters : ∀ parameter ∈ params.val, ∃ expr,
          ExprReads middle.en.t middle.en.env (localTypes current.context) parameter expr := by
        intro parameter member
        obtain ⟨expr, reading⟩ := parameters parameter member
        exact ⟨expr, firstGrowth.expr reading⟩
      cases flag <;> dsimp! only at call
      all_goals
        obtain ⟨target, tailGrowth, certificates⟩ := ih _ _ _ _ _ call current tailReadings nextParameters
        refine ⟨target, firstGrowth.trans tailGrowth, ?_⟩
        rw [remaining]
        intro item member
        rcases List.mem_cons.mp member with rfl | member
        · exact ⟨certificate.mono tailGrowth.worldReading tailGrowth.world.toWorldExtends⟩
        · simpa only [firstGrowth.frame.params] using certificates item member

/-- The public constructor loop establishes current-world signature certificates directly from its executed checks and complete readable starting state. -/
theorem check_ctors_concrete_typing {names before after ctors inds params levels result sourceNames reflexive}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names before)
    (sources : inductive.Ctor → ConLeche.Expr)
    (readings : ∀ ctor ∈ ctors.val, ExprReads before.en.t before.en.env noLocals ctor.d.ty (sources ctor))
    (parameters : ∀ parameter ∈ params.val, ∃ expr,
      ExprReads before.en.t before.en.env (localTypes state.context) parameter expr)
    (call : inductive.check_ctors before ctors inds params levels result sourceNames = ok (.Ok reflexive, after)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      ∀ ctor ∈ ctors.val, Nonempty (CheckedConstructorType target.world state.frame.params ctor.d.ty) := by
  unfold inductive.check_ctors at call
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at call
  simpa only [List.drop_zero] using check_ctors_loop_concrete_typing names core readback gate inds params levels
    sourceNames result sources _ _ _ _ _ call state (by simpa using readings) parameters

end Kernel.Proof.Inductive
