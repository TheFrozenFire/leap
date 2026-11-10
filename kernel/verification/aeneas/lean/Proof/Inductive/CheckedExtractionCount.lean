import Proof.Inductive.ConstructorExtraction
import Proof.Inductive.CheckedConstructorFields
import Proof.Inductive.LocalTelescopeRenaming

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- The exact constructor-checking telescope, together with its source reading, store invariants and mathematical opening. The later acceptance guard determines its count from constructor metadata. -/
structure CheckedConstructorTelescope (before : check.Checker) (ctor : inductive.Ctor)
    (inds : Slice inductive.Ind) (params levels : Slice U32) (result : U32) (names : Slice U32)
    (source : ConLeche.Expr) where
  first : inductive.Ind
  inferred : check.Checker
  level : U32
  opened : check.Checker
  openedClosure : inductive.check_ctor.closure
  recursiveClosure : inductive.check_ctor.closure
  reflexiveClosure : inductive.check_ctor.closure
  shapesClosure : inductive.check_ctor.closure
  values : alloc.vec.Vec U32
  tail : U32
  assignment : U32 → Option ConLeche.Expr
  valuesRead : List ConLeche.Expr
  residual : ConLeche.Expr
  sourceInvariant : Terms.StoreInvariant before.en.t before.en.env assignment
  sourceRead : ExprReads before.en.t before.en.env assignment ctor.d.ty source
  headCall : Slice.index_usize inds 0#usize = ok first
  inferCall : check.Checker.infer_sort before ctor.d.ty true = ok (.Ok level, inferred)
  telescopeCall : check.Checker.telescope01check_ctorclosure inferred ctor.d.ty
    (first.params, params, alloc.vec.Vec.new U32, result, inds, levels, alloc.vec.Vec.new U32, names, false,
      alloc.vec.Vec.new (Option U32)) =
    ok (.Ok (values, tail), opened, openedClosure, recursiveClosure, reflexiveClosure, shapesClosure)
  invariant : Terms.StoreInvariant opened.en.t opened.en.env assignment
  opening : TelescopeOpened (fun _ _ value => value.isSome = true) [] source valuesRead residual
  fieldReadings : List.Forall₂ (ExprReads opened.en.t opened.en.env assignment) values.val valuesRead

/-- Acceptance identifies the mathematical checking telescope's length with the declared parameter and field counts. The length equation comes from the actual `check_ctor` guard. -/
theorem CheckedConstructorTelescope.count {before after ctor inds params levels result names source outcome}
    (witness : CheckedConstructorTelescope before ctor inds params levels result names source)
    (checked : inductive.check_ctor before ctor inds params levels result names = ok (.Ok outcome, after)) :
    piArity source = witness.first.params.val + ctor.fields.val := by
  obtain ⟨first, inferred, level, opened, openedClosure, recursiveClosure, reflexiveClosure, shapesClosure, values, tail,
    headCall, inferCall, telescopeCall, count⟩ :=
    check_ctor_opened_fields checked
  cases Result.ok_injective (witness.headCall.symm.trans headCall)
  cases Result.ok_injective (witness.inferCall.symm.trans inferCall)
  cases Result.ok_injective (witness.telescopeCall.symm.trans telescopeCall)
  have lengths := witness.fieldReadings.length_eq
  have openedCount := witness.opening.full_count (by intro accumulated domain impossible; cases impossible)
  exact openedCount.symm.trans (lengths.symm.trans count)

/-- The accepted checking telescope's exact source arity bounds the constructor metadata independently of subsequent field extraction. -/
theorem CheckedConstructorTelescope.fields_bound {before after ctor inds params levels result names source outcome}
    (witness : CheckedConstructorTelescope before ctor inds params levels result names source)
    (checked : inductive.check_ctor before ctor inds params levels result names = ok (.Ok outcome, after)) :
    ctor.fields.val ≤ U32.max :=
  constructor_fields_bound witness.sourceInvariant.terms witness.sourceRead (witness.count checked).symm


/-- The accepted checking telescope and generation's actual extraction agree on the declared field count. Only their common source reading and the checked parameter count connect the two separately allocated telescopes. -/
theorem ConstructorFieldsWitness.count_of_checked_telescope
    {params ctor arguments before after inds checkedParams levels result names outcome}
    (extracted : ConstructorFieldsWitness params ctor arguments)
    (opening : CheckedConstructorTelescope before ctor inds checkedParams levels result names extracted.source.type)
    (parameters : opening.first.params.val = params.val.length)
    (checked : inductive.check_ctor before ctor inds checkedParams levels result names = ok (.Ok outcome, after)) :
    arguments.1.val.length = ctor.fields.val ∧ ctor.fields.val ≤ U32.max := by
  have count := opening.count checked
  rw [parameters] at count
  have fields := extracted.arity
  refine ⟨by omega, constructor_fields_bound extracted.source.invariant.terms extracted.source.reading count.symm⟩

end Kernel.Proof.Inductive
