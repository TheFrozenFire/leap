import Proof.Inductive.CheckedConstructorParent

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- An accepted constructor check opens exactly its declared parameters plus fields. The successful inference and telescope calls are retained so expression refinements can identify this count with the source Π arity. -/
theorem check_ctor_opened_fields {before after ctor inds params levels result names reflexive}
    (h : inductive.check_ctor before ctor inds params levels result names = ok (.Ok reflexive, after)) :
    ∃ first inferred level opened openedClosure recursiveClosure reflexiveClosure shapesClosure values tail,
      Slice.index_usize inds 0#usize = ok first ∧
      check.Checker.infer_sort before ctor.d.ty true = ok (.Ok level, inferred) ∧
      check.Checker.telescope01check_ctorclosure inferred ctor.d.ty
        (first.params, params, alloc.vec.Vec.new U32, result, inds, levels, alloc.vec.Vec.new U32, names, false,
          alloc.vec.Vec.new (Option U32)) =
        ok (.Ok (values, tail), opened, openedClosure, recursiveClosure, reflexiveClosure, shapesClosure) ∧
      values.val.length = first.params.val + ctor.fields.val := by
  unfold inductive.check_ctor at h
  obtain ⟨first, head, h⟩ := bind_eq_ok h
  obtain ⟨⟨verdict, inferred⟩, inference, h⟩ := bind_eq_ok h
  cases verdict with
  | Err error => simp at h
  | Ok level =>
    obtain ⟨⟨verdict, opened, openedClosure, recursiveClosure, reflexiveClosure, shapesClosure⟩, telescope, h⟩ :=
      bind_eq_ok h
    cases verdict with
    | Err error => simp at h
    | Ok pair =>
      rcases pair with ⟨values, tail⟩
      obtain ⟨⟨found, checked⟩, _, h⟩ := bind_eq_ok h
      cases found with
      | none => obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h
      | some pair =>
        obtain ⟨parent, _, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h
        · split at h
          · obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h
          · next enough =>
            obtain ⟨difference, subtraction, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h
            · next equal =>
              refine ⟨first, inferred, level, opened, openedClosure, recursiveClosure, reflexiveClosure, shapesClosure,
                values, tail, head, inference, telescope, ?_⟩
              have sub := UScalar.sub_equiv (alloc.vec.Vec.len values) first.params
              rw [subtraction] at sub
              simp only [Result.match.ok] at sub
              have count : (alloc.vec.Vec.len values).val = values.val.length := alloc.vec.Vec.len_val _
              scalar_tac

end Kernel.Proof.Inductive
