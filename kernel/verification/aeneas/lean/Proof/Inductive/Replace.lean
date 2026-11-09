import Proof.Inductive.Declare
import Proof.Reader.NameCoherence

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Shared declaration replacement has an exact overwrite effect and changes only the declaration map. -/
theorem replace_spec {before after declaration}
    (call : inductive.replace before declaration = ok after) :
    ∃ updated, updated.contents = before.env.decls.contents.put declaration.name declaration ∧
      after = {before with env := {before.env with decls := updated}} := by
  unfold inductive.replace at call
  obtain ⟨⟨borrowed, back⟩, clone, call⟩ := bind_eq_ok call
  obtain ⟨contents, commit⟩ := Terms.copy_on_write_map (by intro k; rfl) (by intro v; rfl) clone
  simp only [lift, alloc.sync.Arc.new, bind_ok] at call
  obtain ⟨⟨old, updated⟩, inserted, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  refine ⟨back updated, ?_, rfl⟩
  rw [commit]
  have effect := Reader.map_insert_contents Terms.u32_eq_spec inserted
  simpa only [contents] using effect

end Kernel.Proof.Inductive
