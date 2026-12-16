import Layered.Check.EnvTransaction
import LeapRefinement.Image.Install

/-!
# The declaration map's shape across the environment's writers

`begin_transaction`, `commit_transaction`, `rollback_transaction` and `replace_view_declaration`
borrow the declaration map exclusively, change it by a step that keeps its flat part, and write it
back, so the environment's declaration map keeps its flat part, and with it `DeclsShape`.
`trim_pass` visits the map's page cache under the budget: a trimmed cache stays in the family
(`PagesHandle.trim`) and is written back in place of its source, so the map keeps `DeclsShape`
(`visit_decls_shape`, `trim_pass_decls_shape`). The remaining writers install a given map:
`decls_mut` lends the map and writes back what it is given, a default environment's map has no flat
part, `from_loaded` installs its argument, a checking snapshot shares the map and leaves it, and
`restore_decls` installs the saved map. Renewal keeps the shape (`DeclsShape.renew`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Image Leap.Refinement.Terms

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

set_option hygiene false in
/-- Walk the binds of `h` to its return. -/
macro "walk_return" : tactic => `(tactic| (
  repeat (
    fail_if_success (have _e := Result.ok_injective h)
    first
    | (obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h; simp only [uncurry_apply_pair] at h)
    | (obtain ⟨_, _, h⟩ := bind_eq_ok h))))

/-- A checking snapshot shares the declaration map, and the environment keeps it. -/
theorem snapshot_for_checking_decls {e e' : env.Environment} {s lease}
    (h : env.Environment.snapshot_for_checking e = Result.ok ((s, lease), e')) :
    e'.decls = e.decls ∧ s.decls = e.decls := by
  unfold env.Environment.snapshot_for_checking at h
  simp only [lift, alloc.sync.Arc.clone, Std.bind_ok] at h
  walk_return
  have hh := Result.ok_injective h
  simp only [Prod.mk.injEq] at hh
  obtain ⟨⟨rfl, -⟩, rfl⟩ := hh
  exact ⟨rfl, rfl⟩

end Layered.Check
