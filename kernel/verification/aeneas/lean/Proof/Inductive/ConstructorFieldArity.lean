import Proof.Inductive.AllocatedFieldCount
import Proof.Inductive.ParameterTelescopeCount

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

private theorem forall2_options {α β : Type} {R : α → β → Prop} {left right}
    (readings : List.Forall₂ R left right) (position : Nat) :
    match left[position]?, right[position]? with
    | none, none => True
    | some a, some b => R a b
    | _, _ => False := by
  induction readings generalizing position with
  | nil => simp
  | cons head tail ih => cases position with
    | zero => exact head
    | succ position => exact ih position

/-- The captured parameter callback returns the next parameter's exact reading and preserves storage. Captured readings remain valid throughout the growing telescope store. -/
theorem ctor_parameter_callback {initialTerms environment locals values} (params : Slice U32)
    (readings : List.Forall₂ (ExprReads initialTerms environment locals) params.val values) :
    TelescopeCallback
      inductive.ctor_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32ResultOptionU32Error
      (fun captured _ => captured = params) (ParameterTelescopeAccept values) initialTerms environment locals := by
  intro captured accumulated before position domain raw after next type valid environmentEq count
    initialGrowth invariant reading call
  subst captured
  simp only [inductive.ctor_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32ResultOptionU32Error.call_mut,
    core.slice.Slice.get, core.slice.index.Usize.get, core.option.OptionShared0T.copied,
    Slice.getElem?_Usize_eq, bind_ok] at call
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
  obtain ⟨output, emitted, call⟩ := bind_eq_ok call
  cases Result.ok_injective emitted
  cases Result.ok_injective call
  refine ⟨environmentEq, invariant, ⟨.refl _, .refl _, .refl _⟩, values[position.val]?, ?_, ?_, rfl⟩
  · have paired := forall2_options (readings.imp (fun _ _ r => r.mono initialGrowth)) position.val
    cases rawEntry : params.val[position.val]? <;> cases valueEntry : values[position.val]? <;>
      simp only [rawEntry, valueEntry] at paired ⊢ <;> exact paired
  · simp only [ParameterTelescopeAccept, count]

/-- Successful constructor-field extraction opens exactly the source's syntactic Π arity minus its supplied parameter prefix. This certificate follows from both actual telescope calls and their accepted length guard, preserving the full term-store invariant. -/
theorem ctor_fields_refine {before after ctor params fields rest environment locals source values}
    (names : Levels.NamesInjective environment.name_keys)
    (total : ∀ index, ∃ type, locals index = some type)
    (environmentEq : before.en.env = environment)
    (invariant : Terms.StoreInvariant before.en.t environment locals)
    (reading : ExprReads before.en.t environment locals ctor.d.ty source)
    (paramsRead : List.Forall₂ (ExprReads before.en.t environment locals) params.val values)
    (nonPi : ∀ value ∈ values, piArity value = 0)
    (h : inductive.ctor_fields before ctor params = ok (.Ok (fields, rest), after)) :
    fields.val.length + params.val.length = piArity source ∧ after.en.env = environment ∧
      Terms.StoreInvariant after.en.t environment locals ∧
      ReadingExtends before.en.t after.en.t environment environment ∧
      ∃ fieldValues result,
        List.Forall₂ (ExprReads after.en.t environment locals) fields.val fieldValues ∧
        ExprReads after.en.t environment locals rest result := by
  unfold inductive.ctor_fields at h
  obtain ⟨⟨verdict, middle⟩, parameters, h⟩ := bind_eq_ok h
  cases verdict with
  | Err error => simp at h
  | Ok pair =>
    rcases pair with ⟨used, tail⟩
    obtain ⟨environmentMiddle, invariantMiddle, firstGrowth, actualValues, actualResult,
      opened, usedRead, tailRead⟩ := checker_telescope_refines (ctor_parameter_callback params paramsRead)
        environmentEq rfl invariant reading parameters
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp at h
    · next enough =>
      have upper := opened.parameter_bound (by simp)
      have rawCount := usedRead.length_eq
      have paramsCount := paramsRead.length_eq
      have consumed : actualValues.length = values.length := by
        have usedCount := alloc.vec.Vec.len_val used
        have parameterCount := Slice.len_val params
        scalar_tac
      obtain ⟨environmentAfter, preserved, lastGrowth, fieldValues, result, _, fieldsRead, restRead, count⟩ :=
        allocated_fields_refine names total
        environmentMiddle invariantMiddle tailRead h
      have arity := opened.parameter_arity nonPi
      refine ⟨?_, environmentAfter, preserved, Terms.readingExtends_trans firstGrowth lastGrowth,
        fieldValues, result, fieldsRead, restRead⟩
      have fieldCount := fieldsRead.length_eq
      omega

/-- The source and opened-field readings determine the extraction's exact arity while preserving the full term-store invariant. -/
theorem ctor_fields_arity {before after ctor params fields rest environment locals source values}
    (names : Levels.NamesInjective environment.name_keys)
    (total : ∀ index, ∃ type, locals index = some type)
    (environmentEq : before.en.env = environment)
    (invariant : Terms.StoreInvariant before.en.t environment locals)
    (reading : ExprReads before.en.t environment locals ctor.d.ty source)
    (paramsRead : List.Forall₂ (ExprReads before.en.t environment locals) params.val values)
    (nonPi : ∀ value ∈ values, piArity value = 0)
    (h : inductive.ctor_fields before ctor params = ok (.Ok (fields, rest), after)) :
    fields.val.length + params.val.length = piArity source ∧ after.en.env = environment ∧
      Terms.StoreInvariant after.en.t environment locals ∧
      ReadingExtends before.en.t after.en.t environment environment := by
  obtain ⟨count, environmentAfter, invariantAfter, growth, _⟩ :=
    ctor_fields_refine names total environmentEq invariant reading paramsRead nonPi h
  exact ⟨count, environmentAfter, invariantAfter, growth⟩

end Kernel.Proof.Inductive
