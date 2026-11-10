import Proof.Inductive.TelescopeArity

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- The field-allocation callback preserves every store invariant under a total ambient assignment. Its output always has a reading as a free local; counting fields does not depend on the ambient type of retained arena locals. -/
theorem ctor_field_callback {initialTerms environment locals}
    (names : Levels.NamesInjective environment.name_keys)
    (total : ∀ index, ∃ type, locals index = some type) :
    TelescopeCallback
      inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32ResultOptionU32Error
      (fun _ _ => True) (fun _ _ value => value.isSome = true) initialTerms environment locals := by
  intro next accumulated before position domain raw after next' type valid environmentEq count initialGrowth invariant reading call
  simp only [inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32ResultOptionU32Error.call_mut] at call
  obtain ⟨⟨verdict, middle, closure⟩, allocated, call⟩ := bind_eq_ok call
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at allocated
  obtain ⟨⟨handle, final⟩, allocation, allocated⟩ := bind_eq_ok allocated
  cases Result.ok_injective allocated
  cases Result.ok_injective call
  obtain ⟨index, length, entries, interned, frame⟩ := checker_local_shape allocation
  obtain ⟨annotation, assigned⟩ := total index
  have nodeRead : Terms.NodeReads before.en.t environment locals (.Free index) (.fvar index.val annotation) :=
    .free assigned
  obtain ⟨growth, outputRead⟩ := Terms.node_spec invariant.terms.nodes nodeRead interned
  have preserved := invariant.node names nodeRead interned
  refine ⟨?_, preserved, growth, some (.fvar index.val annotation), outputRead, rfl, trivial⟩
  rw [frame]
  exact environmentEq

/-- Complete field allocation retains the source traversal, every opened field reading and the residual reading, together with the full output store invariant. -/
theorem allocated_fields_refine {before after body fields rest environment locals source}
    (names : Levels.NamesInjective environment.name_keys)
    (total : ∀ index, ∃ type, locals index = some type)
    (environmentEq : before.en.env = environment)
    (invariant : Terms.StoreInvariant before.en.t environment locals)
    (reading : ExprReads before.en.t environment locals body source)
    (h : check.Checker.telescope
      inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32ResultOptionU32Error
      before body () = ok (.Ok (fields, rest), after)) :
    after.en.env = environment ∧ Terms.StoreInvariant after.en.t environment locals ∧
      ReadingExtends before.en.t after.en.t environment environment ∧
      ∃ values result,
        TelescopeOpened (fun _ _ value => value.isSome = true) [] source values result ∧
        List.Forall₂ (ExprReads after.en.t environment locals) fields.val values ∧
        ExprReads after.en.t environment locals rest result ∧ values.length = piArity source := by
  obtain ⟨environmentAfter, preserved, growth, values, result, opened, fieldsRead, resultRead⟩ :=
    checker_telescope_refines (ctor_field_callback names total) environmentEq trivial invariant reading h
  exact ⟨environmentAfter, preserved, growth, values, result, opened, fieldsRead, resultRead,
    opened.full_count (by intro accumulated domain impossible; cases impossible)⟩

/-- The actual complete field-allocation telescope opens exactly the source's syntactic Π arity, and preserves declarations and all term-store invariants. The type annotations of stale free nodes play no role in this metadata certificate. -/
theorem allocated_field_count {before after body fields rest environment locals source}
    (names : Levels.NamesInjective environment.name_keys)
    (total : ∀ index, ∃ type, locals index = some type)
    (environmentEq : before.en.env = environment)
    (invariant : Terms.StoreInvariant before.en.t environment locals)
    (reading : ExprReads before.en.t environment locals body source)
    (h : check.Checker.telescope
      inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32ResultOptionU32Error
      before body () = ok (.Ok (fields, rest), after)) :
    fields.val.length = piArity source ∧ after.en.env = environment ∧
      Terms.StoreInvariant after.en.t environment locals ∧
      ReadingExtends before.en.t after.en.t environment environment := by
  obtain ⟨environmentAfter, preserved, growth, values, result, _, fieldsRead, _, count⟩ :=
    allocated_fields_refine names total environmentEq invariant reading h
  exact ⟨fieldsRead.length_eq.trans count, environmentAfter, preserved, growth⟩

end Kernel.Proof.Inductive
