import Proof.Inductive.ConcreteConstructorTelescope
import Proof.Inductive.StoredSyntax

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

/-- Readings in constructor states also extend between their exact evaluator worlds. -/
theorem ConstructorStateExtension.worldReading {names before after source target}
    (extension : @ConstructorStateExtension names before after source target) :
    ReadingExtends source.world.terms target.world.terms source.world.environment target.world.environment := by
  rw [← source.invariant.world.storage, ← target.invariant.world.storage,
    ← source.invariant.world.environment, ← target.invariant.world.environment]
  exact extension.reading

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
      TermsWorldExtends.refl _ _ _, List.prefix_refl _, .refl _⟩, ?_⟩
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
