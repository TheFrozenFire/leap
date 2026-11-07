import Proof.Inductive.Declare

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- The exact declaration effect of fresh installation: old bindings survive, every supplied declaration is installed, and there are no other new bindings. The relation depends only on declaration maps, so name allocation may occur between installation phases. -/
structure DeclarationAdditions (before after : env.Environment) (declarations : List env.Decl) : Prop where
  retains : ∀ n d, lookupDecl before n = ok (some d) → lookupDecl after n = ok (some d)
  present : ∀ d ∈ declarations, lookupDecl after d.name = ok (some d)
  coverage : ∀ n d, lookupDecl after n = ok (some d) →
    lookupDecl before n = ok (some d) ∨ d ∈ declarations ∧ d.name = n
  fresh : ∀ d ∈ declarations, lookupDecl before d.name = ok none

/-- Every successful generated insertion sequence has its exact fresh declaration effect. -/
theorem Insertions.effect {before after ds} (trace : Insertions before after ds) :
    DeclarationAdditions before after ds := by
  refine ⟨trace.retains, trace.present, trace.coverage, ?_⟩
  induction trace with
  | nil => simp
  | @cons before middle after d ds call tail ih =>
    intro declaration member
    obtain ⟨absent, lookup, _, _⟩ := environment_insert_spec call
    rcases List.mem_cons.mp member with rfl | member
    · exact absent
    · have missing := ih declaration member
      rw [lookup] at missing
      split at missing
      · simp at missing
      · exact missing

/-- Consecutive declaration effects compose in the supplied declaration order. -/
theorem DeclarationAdditions.append {before middle after ds es}
    (first : DeclarationAdditions before middle ds) (second : DeclarationAdditions middle after es) :
    DeclarationAdditions before after (ds ++ es) := by
  refine ⟨fun n d h => second.retains n d (first.retains n d h), ?_, ?_, ?_⟩
  · intro d member
    rcases List.mem_append.mp member with member | member
    · exact second.retains d.name d (first.present d member)
    · exact second.present d member
  · intro n d found
    rcases second.coverage n d found with old | ⟨member, key⟩
    · rcases first.coverage n d old with old | ⟨member, key⟩
      · exact .inl old
      · exact .inr ⟨List.mem_append_left _ member, key⟩
    · exact .inr ⟨List.mem_append_right _ member, key⟩
  · intro d member
    rcases List.mem_append.mp member with member | member
    · exact first.fresh d member
    · have absent := second.fresh d member
      rw [lookupDecl_eq] at absent ⊢
      cases original : before.decls.contents.lookup d.name with
      | none => rfl
      | some old =>
        have retained := first.retains d.name old (by rw [lookupDecl_eq, original])
        rw [lookupDecl_eq] at retained
        rw [retained] at absent
        simp at absent

/-- Changing name arenas or other environment fields while retaining both declaration maps preserves the exact installation effect. -/
theorem DeclarationAdditions.maps {before after before' after' ds}
    (effect : DeclarationAdditions before after ds)
    (source : before'.decls = before.decls) (target : after'.decls = after.decls) :
    DeclarationAdditions before' after' ds := by
  have sourceLookup : ∀ n, lookupDecl before' n = lookupDecl before n := by
    intro n; rw [lookupDecl_eq, lookupDecl_eq, source]
  have targetLookup : ∀ n, lookupDecl after' n = lookupDecl after n := by
    intro n; rw [lookupDecl_eq, lookupDecl_eq, target]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [sourceLookup, targetLookup] using effect.retains
  · simpa only [targetLookup] using effect.present
  · simpa only [sourceLookup, targetLookup] using effect.coverage
  · simpa only [sourceLookup] using effect.fresh

end Kernel.Proof.Inductive
