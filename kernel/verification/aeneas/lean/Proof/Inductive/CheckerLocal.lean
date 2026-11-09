import Proof.Inductive.CloseLocals
import Proof.Levels.Polynomial

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Local allocation appends exactly one telescope entry and interns the free node at its former length. All other engine fields are retained. -/
theorem checker_local_shape {before after ty value handle}
    (h : check.Checker.local before ty value = ok (handle, after)) :
    ∃ index, index.val = before.en.locals.val.length ∧
      after.en.locals.val = before.en.locals.val ++ [(ty, value)] ∧
      term.Terms.node before.en.t (.Free index) = ok (handle, after.en.t) ∧
      after.en = {before.en with t := after.en.t, locals := after.en.locals} := by
  unfold check.Checker.local at h
  obtain ⟨converted, conversion, h⟩ := bind_eq_ok h
  cases converted with
  | Err error => simp [core.result.Result.expect] at h
  | Ok index =>
    simp only [core.result.Result.expect, bind_ok] at h
    obtain ⟨entries, pushed, h⟩ := bind_eq_ok h
    obtain ⟨⟨result, terms⟩, interned, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    refine ⟨index, ?_, Levels.vec_push_val pushed, interned, rfl⟩
    have spec := core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec
      (alloc.vec.Vec.len before.en.locals)
    rw [conversion, WP.spec_ok] at spec
    by_cases bounded : (alloc.vec.Vec.len before.en.locals).val ≤ U32.max
    · obtain ⟨i, equal, length⟩ := spec.1 bounded
      cases core.result.Result.Ok.inj equal
      simpa only [alloc.vec.Vec.len_val] using length
    · have error := spec.2 (by omega)
      contradiction

/-- Under an ambient assignment for the appended binder, local allocation preserves every term-store invariant and reads as the exact typed local. Canonical free handles may be reused across checking phases. -/
theorem checker_local_refines {before after ty value handle locals type}
    (names : Levels.NamesInjective before.en.env.name_keys)
    (invariant : Terms.StoreInvariant before.en.t before.en.env locals)
    (typeRead : ExprReads before.en.t before.en.env locals ty type)
    (assigned : ∀ index : U32, index.val = before.en.locals.val.length → locals index = some type)
    (h : check.Checker.local before ty value = ok (handle, after)) :
    after.en = {before.en with t := after.en.t, locals := after.en.locals} ∧
    after.en.locals.val = before.en.locals.val ++ [(ty, value)] ∧
    Terms.StoreInvariant after.en.t before.en.env locals ∧
    ReadingExtends before.en.t after.en.t before.en.env before.en.env ∧
    BinderReading after.en.t before.en.env locals after.en.locals handle
      ⟨before.en.locals.val.length, type⟩ := by
  obtain ⟨index, length, entries, interned, frame⟩ := checker_local_shape h
  have freeRead : Terms.NodeReads before.en.t before.en.env locals (.Free index) (.fvar index.val type) :=
    .free (assigned index length)
  obtain ⟨growth, reading⟩ := Terms.node_spec invariant.terms.nodes freeRead interned
  have slot : (arenaData after.en.t.scope.nodes)[handle.val]? = some (.Free index) := by
    generalize idEq : index.val = id at reading
    cases reading with
    | @free _ var _ node assignment =>
      have same : var = index := UScalar.eq_of_val_eq idEq.symm
      simpa only [same] using node
  refine ⟨frame, entries, invariant.node names freeRead interned, growth, index, ty, value,
    length.symm, slot, assigned index length, ?_, typeRead.mono growth⟩
  rw [entries, length]
  simp

end Kernel.Proof.Inductive
