import Proof.Inductive.Declare
import Proof.Terms.OverlayMap

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Shared declaration replacement overwrites exactly the named binding and
changes only the declaration map, including frozen and transactional maps. -/
theorem replace_spec {before after declaration}
    (call : inductive.replace before declaration = ok after) :
    ∃ updated,
      (∀ n, lookupDecl {before.env with decls := updated} n =
        if n = declaration.name then ok (some declaration) else lookupDecl before.env n) ∧
      after = {before with env := {before.env with decls := updated}} := by
  unfold inductive.replace at call
  obtain ⟨⟨borrowed, back⟩, clone, call⟩ := bind_eq_ok call
  obtain ⟨contents, commit⟩ := Terms.copy_on_write_overlay
    U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    Terms.u32_eq_spec core.clone.CloneU32 (core.clone.CloneArc env.Decl)
    (by intro k; rfl) (by intro v; rfl) clone
  simp only [lift, alloc.sync.Arc.new, bind_ok] at call
  obtain ⟨updated, inserted, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  refine ⟨back updated, ?_, rfl⟩
  intro n
  simp only [commit, lookupDecl]
  rw [Terms.overlay_insert_get U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 Terms.u32_eq_spec inserted n,
    contents n]
  by_cases same : n = declaration.name <;> simp only [same, ↓reduceIte]

end Kernel.Proof.Inductive
