import Proof.Inductive.Declare

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- A constructor's installed declaration has the source signature and the checked block parameter and field metadata. -/
def constructorDeclaration (np : Usize) (c : inductive.Ctor) : env.Decl :=
  { c.d with kind := .Constructor c.induct np c.fields }

/-- The generated constructor-installation loop installs precisely its remaining constructor records with the prescribed final kinds. -/
theorem declare_constructors_loop_spec (np : Usize) :
    ∀ iter input after, inductive.declare_constructors_loop iter input np = ok (.Ok (), after) →
      ∃ e, after = { input with env := e } ∧
        Insertions input.env e ((iter.slice.val.drop iter.i).map (constructorDeclaration np)) := by
  partial_induct inductive.declare_constructors_loop
  intro rec ih iter input after h
  dsimp only at h
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · next hbound =>
    simp only [bind_ok] at h
    obtain ⟨cloned, hc, h⟩ := bind_eq_ok h
    have he := Reader.declaration_clone_result hc
    subst cloned
    obtain ⟨⟨result, e⟩, hi, h⟩ := bind_eq_ok h
    cases result with
    | Err error => simp at h
    | Ok value =>
      cases value
      obtain ⟨final, hfinal, trace⟩ := ih _ _ after h
      refine ⟨final, ?_, ?_⟩
      · simpa using hfinal
      · rw [List.drop_eq_getElem_cons hbound, List.map_cons]
        exact .cons hi trace
  · simp only [bind_ok] at h
    cases Result.ok_injective h
    refine ⟨input.env, rfl, ?_⟩
    have hi : iter.slice.val.length ≤ iter.i := by scalar_tac
    simp only [List.drop_eq_nil_iff.mpr hi, List.map_nil]
    exact .nil

/-- The public generated constructor installer changes only the declaration map and installs exactly the final constructor declarations. -/
theorem declare_constructors_spec {input after ctors np}
    (h : inductive.declare_constructors input ctors np = ok (.Ok (), after)) :
    ∃ e, after = { input with env := e } ∧
      Insertions input.env e (ctors.val.map (constructorDeclaration np)) := by
  unfold inductive.declare_constructors at h
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at h
  simpa using declare_constructors_loop_spec np _ _ _ h

end Kernel.Proof.Inductive
