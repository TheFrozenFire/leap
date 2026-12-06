import Layered.Check.EnvTransaction
import LeapRefinement.Image.Install

/-!
# The declaration map's flat part across the environment's transaction writers

`begin_transaction`, `commit_transaction`, `rollback_transaction` and `replace_view_declaration`
borrow the declaration map exclusively, change it by a step that keeps its flat part, and write it
back, so the environment's declaration map keeps its flat part, and with it `DeclsShape`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Image

namespace Layered.Check

set_option hygiene false in
/-- Walk the remaining binds of `h` and close its return by the written-back map's flat part. -/
macro "decls_leaves" hb:ident lem:ident : tactic => `(tactic| (
  repeat (
    fail_if_success (have _e := Result.ok_injective h)
    first
    | (obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h; simp only [uncurry_apply_pair] at h)
    | (obtain ⟨_, _, h⟩ := bind_eq_ok h))
  have e := Result.ok_injective h
  first | subst e | (simp only [Prod.mk.injEq] at e; obtain ⟨-, e⟩ := e; subst e)
  dsimp only
  rw [$hb:ident]
  exact $lem (by assumption)))

theorem rollback_transaction_flat (hArc : ArcGetMutLaw) {e e' : env.Environment} {n : Usize}
    (h : env.Environment.rollback_transaction e n = Result.ok e') : e'.decls.flat = e.decls.flat := by
  unfold env.Environment.rollback_transaction at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨m, back⟩, hx, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hx
  decls_leaves hback map_rollback_flat

theorem commit_transaction_flat (hArc : ArcGetMutLaw) {e e' : env.Environment}
    (h : env.Environment.commit_transaction e = Result.ok e') : e'.decls.flat = e.decls.flat := by
  unfold env.Environment.commit_transaction at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨m, back⟩, hx, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hx
  decls_leaves hback map_commit_flat

theorem replace_view_declaration_flat (hArc : ArcGetMutLaw) {e e' : env.Environment}
    {d : alloc.sync.Arc env.Decl} (h : env.Environment.replace_view_declaration e d = Result.ok e') :
    e'.decls.flat = e.decls.flat := by
  unfold env.Environment.replace_view_declaration at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨m, back⟩, hx, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hx
  decls_leaves hback map_insert_flat

theorem begin_transaction_flat (hArc : ArcGetMutLaw) {e e' : env.Environment} {r}
    (h : env.Environment.begin_transaction e = Result.ok (r, e')) : e'.decls.flat = e.decls.flat := by
  unfold env.Environment.begin_transaction at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    have hh := Result.ok_injective h
    simp only [Prod.mk.injEq] at hh
    rw [← hh.2]
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨_, -, h⟩ := bind_eq_ok h
      have hh := Result.ok_injective h
      simp only [Prod.mk.injEq] at hh
      rw [← hh.2]
    · obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨m, back⟩, hx, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hx
      decls_leaves hback map_begin_flat

end Layered.Check
