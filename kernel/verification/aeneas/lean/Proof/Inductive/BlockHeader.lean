import Proof.Inductive.GenerationDeclarations

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Header preparation collects the ordered block names and constructs the first member's formal universe levels without changing its environment. -/
theorem block_header_spec {before after inds header}
    (call : inductive.block_header before inds = ok (.Ok header, after)) :
    ∃ first terms,
      Slice.index_usize inds 0#usize = ok first ∧ header.np = first.params ∧
      header.ps = first.d.params ∧ header.names.val = inds.val.map (·.d.name) ∧
      term.Terms.param_levels before.t first.d.params.deref = ok (header.levels, terms) ∧
      after = {before with t := terms} := by
  unfold inductive.block_header at call
  obtain ⟨empty, _, call⟩ := bind_eq_ok call
  cases empty with
  | true => obtain ⟨_, _, call⟩ := bind_eq_ok call; simp at call
  | false =>
    dsimp! only at call
    obtain ⟨iter, iteration, call⟩ := bind_eq_ok call
    cases Result.ok_injective iteration
    obtain ⟨mapped, mapping, call⟩ := bind_eq_ok call
    cases Result.ok_injective mapping
    obtain ⟨names, collection, call⟩ := bind_eq_ok call
    have namesEq := generate_names_spec collection
    obtain ⟨first, head, call⟩ := bind_eq_ok call
    obtain ⟨params, clone, call⟩ := bind_eq_ok call
    have same := Reader.vec_clone_result (clone := core.clone.CloneU32) (fun _ => rfl) clone
    subst params
    obtain ⟨⟨levels, terms⟩, construction, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨first, terms, head, rfl, rfl, namesEq, construction, rfl⟩

end Kernel.Proof.Inductive
