import Layered.Check.Iter

/-! # Declaration keys in artifact registration order -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (vec_push_val)

namespace Layered.Check

private def ctorNames (t : declaration.Inductive) : List U32 :=
  t.constructors.val.map (·.signature.name)

private def familyNames (t : declaration.Inductive) : List U32 :=
  t.signature.name :: ctorNames t

private theorem shared_vec_iter_rest {T : Type} {v : alloc.vec.Vec T} {iter : core.slice.iter.Iter T}
    (call : SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
      alloc.alloc.Global v = ok iter) :
    sliceRest iter = v.val := by
  unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter at call
  unfold core.slice.Slice.iter at call
  cases Result.ok_injective call
  rfl

private theorem constructor_names_loop :
    ∀ (iter : core.slice.iter.Iter declaration.Constructor) (names out : alloc.vec.Vec U32),
      declaration.Declaration.names_loop0_loop0 iter names = ok out →
      out.val = names.val ++ (sliceRest iter).map (·.signature.name) := by
  partial_induct declaration.Declaration.names_loop0_loop0
  intro loop ih iter names out call
  obtain ⟨⟨item, next⟩, pop, call⟩ := bind_eq_ok call
  obtain ⟨head, tail⟩ := slice_next_rest pop
  cases hs : sliceRest iter with
  | nil =>
    rw [hs] at head
    subst item
    cases Result.ok_injective call
    simp
  | cons c cs =>
    rw [hs] at head tail
    subst item
    obtain ⟨added, push, rest⟩ := bind_eq_ok call
    rw [ih next added out rest, vec_push_val push, tail]
    simp only [List.tail_cons, List.map_cons, List.append_assoc, List.singleton_append]

private theorem family_names_loop :
    ∀ (iter : core.slice.iter.Iter declaration.Inductive) (names types out formers : alloc.vec.Vec U32),
      declaration.Declaration.names_loop0 iter names types = ok (out, formers) →
      out.val = names.val ++ (sliceRest iter).flatMap familyNames ∧
      formers.val = types.val ++ (sliceRest iter).map (·.signature.name) := by
  partial_induct declaration.Declaration.names_loop0
  intro loop ih iter names types out formers call
  obtain ⟨⟨item, next⟩, pop, call⟩ := bind_eq_ok call
  obtain ⟨head, tail⟩ := slice_next_rest pop
  cases hs : sliceRest iter with
  | nil =>
    rw [hs] at head
    subst item
    cases Result.ok_injective call
    simp
  | cons t ts =>
    rw [hs] at head tail
    subst item
    obtain ⟨names', pushName, call⟩ := bind_eq_ok call
    obtain ⟨types', pushType, call⟩ := bind_eq_ok call
    obtain ⟨ci, started, call⟩ := bind_eq_ok call
    obtain ⟨names'', addedCtors, call⟩ := bind_eq_ok call
    obtain ⟨outNames, outTypes⟩ := ih next names'' types' out formers call
    rw [outNames, constructor_names_loop ci names' names'' addedCtors, outTypes, vec_push_val pushName,
      vec_push_val pushType, shared_vec_iter_rest started, tail]
    simp only [List.tail_cons, List.flatMap_cons, List.map_cons, List.append_assoc,
      familyNames, ctorNames, List.cons_append, List.nil_append, and_self]

/-- The registration input enumerates each former immediately before its own
constructors, and supplies the former list separately for recursor registration. -/
theorem declaration_inductive_names {block : declaration.InductiveBlock}
    {names types : alloc.vec.Vec U32} (call : declaration.Declaration.names (.Inductive block) = ok (names, types)) :
    names.val = block.types.val.flatMap (fun t => t.signature.name :: t.constructors.val.map (·.signature.name)) ∧
    types.val = block.types.val.map (·.signature.name) := by
  unfold declaration.Declaration.names at call
  dsimp only at call
  obtain ⟨iter, started, call⟩ := bind_eq_ok call
  have listed := family_names_loop iter _ _ names types call
  rw [shared_vec_iter_rest started] at listed
  exact listed

/-- Registration order and canonical public-role order contain the same keys
with the same multiplicities. Generated recursor keys are appended in both. -/
theorem declaration_inductive_role_order {block : declaration.InductiveBlock}
    {names types : alloc.vec.Vec U32} (call : declaration.Declaration.names (.Inductive block) = ok (names, types))
    (recursors : List U32) :
    (names.val ++ recursors).Perm (types.val ++ block.types.val.flatMap ctorNames ++ recursors) := by
  obtain ⟨decls, formers⟩ := declaration_inductive_names call
  rw [decls, formers]
  apply List.Perm.append_right
  generalize block.types.val = fs
  induction fs with
  | nil => exact .refl _
  | cons t ts ih =>
    simp only [List.flatMap_cons, List.map_cons, List.cons_append]
    apply List.Perm.cons
    exact (ih.append_left (ctorNames t)).trans (by
      simp only [← List.append_assoc]
      exact (List.perm_append_comm).append_right _)

end Layered.Check
