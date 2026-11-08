import Proof.Inductive.Declare

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- Every declaration in a successful insertion sequence was absent from its initial environment. -/
theorem Insertions.fresh {before after ds} (trace : Insertions before after ds) :
    ∀ d ∈ ds, lookupDecl before d.name = ok none := by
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

/-- Successful insertions give every declaration a distinct name, including repeated records with otherwise identical fields. -/
theorem Insertions.names_nodup {before after ds} (trace : Insertions before after ds) :
    (ds.map env.Decl.name).Nodup := by
  induction trace with
  | nil => simp
  | @cons before middle after d ds call tail ih =>
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih⟩
    intro member
    obtain ⟨other, member, nameEq⟩ := List.mem_map.mp member
    have absent := tail.fresh other member
    have present : lookupDecl middle d.name = ok (some d) := by
      rw [(environment_insert_spec call).2.1]
      simp
    rw [nameEq, present] at absent
    simp at absent

/-- The exact declaration effect of fresh installation: old bindings survive, every supplied declaration is installed once at a distinct name, and there are no other new bindings. The relation depends only on declaration maps, so name allocation may occur between installation phases. -/
structure DeclarationAdditions (before after : env.Environment) (declarations : List env.Decl) : Prop where
  retains : ∀ n d, lookupDecl before n = ok (some d) → lookupDecl after n = ok (some d)
  present : ∀ d ∈ declarations, lookupDecl after d.name = ok (some d)
  coverage : ∀ n d, lookupDecl after n = ok (some d) →
    lookupDecl before n = ok (some d) ∨ d ∈ declarations ∧ d.name = n
  fresh : ∀ d ∈ declarations, lookupDecl before d.name = ok none
  unique : (declarations.map env.Decl.name).Nodup

/-- Every successful generated insertion sequence has its exact fresh declaration effect and a distinct declaration-name list. -/
theorem Insertions.effect {before after ds} (trace : Insertions before after ds) :
    DeclarationAdditions before after ds :=
  ⟨trace.retains, trace.present, trace.coverage, trace.fresh, trace.names_nodup⟩

/-- Consecutive declaration effects compose in the supplied declaration order. -/
theorem DeclarationAdditions.append {before middle after ds es}
    (first : DeclarationAdditions before middle ds) (second : DeclarationAdditions middle after es) :
    DeclarationAdditions before after (ds ++ es) := by
  refine ⟨fun n d h => second.retains n d (first.retains n d h), ?_, ?_, ?_, ?_⟩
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
  · rw [List.map_append, List.nodup_append]
    refine ⟨first.unique, second.unique, ?_⟩
    intro n inFirst m inSecond equal
    subst m
    obtain ⟨old, oldMember, oldName⟩ := List.mem_map.mp inFirst
    obtain ⟨fresh, freshMember, freshName⟩ := List.mem_map.mp inSecond
    have present := first.present old oldMember
    have absent := second.fresh fresh freshMember
    rw [oldName] at present
    rw [freshName, present] at absent
    simp at absent

/-- Changing name arenas or other environment fields while retaining both declaration maps preserves the exact installation effect. -/
theorem DeclarationAdditions.maps {before after before' after' ds}
    (effect : DeclarationAdditions before after ds)
    (source : before'.decls.contents = before.decls.contents)
    (target : after'.decls.contents = after.decls.contents) :
    DeclarationAdditions before' after' ds := by
  have sourceLookup : ∀ n, lookupDecl before' n = lookupDecl before n := by
    intro n; rw [lookupDecl_eq, lookupDecl_eq, source]
  have targetLookup : ∀ n, lookupDecl after' n = lookupDecl after n := by
    intro n; rw [lookupDecl_eq, lookupDecl_eq, target]
  refine ⟨?_, ?_, ?_, ?_, effect.unique⟩
  · simpa only [sourceLookup, targetLookup] using effect.retains
  · simpa only [targetLookup] using effect.present
  · simpa only [sourceLookup, targetLookup] using effect.coverage
  · simpa only [sourceLookup] using effect.fresh

/-- Lookup after fresh installation selects the matching declaration, or retains the original lookup if no installed name matches. -/
theorem DeclarationAdditions.lookup {before after ds}
    (effect : DeclarationAdditions before after ds) (n : U32) :
    after.decls.contents.lookup n =
      match ds.find? (fun d => decide (d.name = n)) with
      | some d => some d
      | none => before.decls.contents.lookup n := by
  cases found : ds.find? (fun d => decide (d.name = n)) with
  | some d =>
    have member := List.mem_of_find?_eq_some found
    have key : d.name = n := by simpa using List.find?_some found
    have present := effect.present d member
    simpa only [key, lookupDecl_eq, Result.ok.injEq] using present
  | none =>
    have absent : ∀ d ∈ ds, d.name ≠ n := by
      simpa using List.find?_eq_none.mp found
    cases original : before.decls.contents.lookup n with
    | some d =>
      have retained := effect.retains n d (by rw [lookupDecl_eq, original])
      simpa only [lookupDecl_eq, Result.ok.injEq] using retained
    | none =>
      cases final : after.decls.contents.lookup n with
      | none => rfl
      | some d =>
        rcases effect.coverage n d (by rw [lookupDecl_eq, final]) with old | ⟨member, key⟩
        · rw [lookupDecl_eq, original] at old; simp at old
        · exact (absent d member key).elim

end Kernel.Proof.Inductive
