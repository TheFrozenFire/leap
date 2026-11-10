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

/-- Successful insertion preserves the complete operational lookup outside
its fresh names, including errors from unrelated malformed frozen tables. -/
theorem Insertions.lookup {before after ds} (trace : Insertions before after ds) (n : U32) :
    lookupDecl after n = match ds.find? (fun d => decide (d.name = n)) with
      | some d => ok (some d)
      | none => lookupDecl before n := by
  induction trace with
  | nil => rfl
  | @cons before middle after d ds call tail ih =>
    rw [List.find?_cons]
    by_cases same : d.name = n
    · simp only [same, decide_true, ↓reduceIte]
      subst n
      apply tail.retains
      rw [(environment_insert_spec call).2.1]
      simp
    · simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      cases ds.find? (fun d => decide (d.name = n)) with
      | some found => rfl
      | none => exact ((environment_insert_spec call).2.1 n).trans (by simp [Ne.symm same])

/-- The exact declaration effect of fresh installation: old bindings survive, every supplied declaration is installed once at a distinct name, and there are no other new bindings. The relation depends only on declaration maps, so name allocation may occur between installation phases. -/
structure DeclarationAdditions (before after : env.Environment) (declarations : List env.Decl) : Prop where
  retains : ∀ n d, lookupDecl before n = ok (some d) → lookupDecl after n = ok (some d)
  present : ∀ d ∈ declarations, lookupDecl after d.name = ok (some d)
  coverage : ∀ n d, lookupDecl after n = ok (some d) →
    lookupDecl before n = ok (some d) ∨ d ∈ declarations ∧ d.name = n
  fresh : ∀ d ∈ declarations, lookupDecl before d.name = ok none
  unique : (declarations.map env.Decl.name).Nodup
  lookup : ∀ n, lookupDecl after n =
    match declarations.find? (fun d => decide (d.name = n)) with
    | some d => ok (some d)
    | none => lookupDecl before n

/-- Every successful generated insertion sequence has its exact fresh declaration effect and a distinct declaration-name list. -/
theorem Insertions.effect {before after ds} (trace : Insertions before after ds) :
    DeclarationAdditions before after ds :=
  ⟨trace.retains, trace.present, trace.coverage, trace.fresh, trace.names_nodup, trace.lookup⟩

/-- Consecutive declaration effects compose in the supplied declaration order. -/
theorem DeclarationAdditions.append {before middle after ds es}
    (first : DeclarationAdditions before middle ds) (second : DeclarationAdditions middle after es) :
    DeclarationAdditions before after (ds ++ es) := by
  refine ⟨fun n d h => second.retains n d (first.retains n d h), ?_, ?_, ?_, ?_, ?_⟩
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
      have lookup := first.lookup d.name
      cases found : ds.find? (fun old => decide (old.name = d.name)) with
      | none => rw [found] at lookup; rwa [lookup] at absent
      | some old => rw [found] at lookup; rw [lookup] at absent; simp at absent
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

  · intro n
    rw [second.lookup, first.lookup, List.find?_append]
    cases hf : ds.find? (fun d => decide (d.name = n)) with
    | none => rfl
    | some d =>
      cases hs : es.find? (fun d => decide (d.name = n)) with
      | none => rfl
      | some e =>
        have old := first.present d (List.mem_of_find?_eq_some hf)
        have fresh := second.fresh e (List.mem_of_find?_eq_some hs)
        have dn : d.name = n := by simpa using List.find?_some hf
        have en : e.name = n := by simpa using List.find?_some hs
        rw [dn] at old
        rw [en, old] at fresh
        simp at fresh

/-- Changes to the name arenas or map layout preserve the exact installation
effect when every source and target operational lookup is retained. -/
theorem DeclarationAdditions.maps {before after before' after' ds}
    (effect : DeclarationAdditions before after ds)
    (source : ∀ n, lookupDecl before' n = lookupDecl before n)
    (target : ∀ n, lookupDecl after' n = lookupDecl after n) :
    DeclarationAdditions before' after' ds := by
  refine ⟨?_, ?_, ?_, ?_, effect.unique, ?_⟩
  · simpa only [source, target] using effect.retains
  · simpa only [target] using effect.present
  · simpa only [source, target] using effect.coverage
  · simpa only [source] using effect.fresh
  · intro n; simpa only [source, target] using effect.lookup n

/-- Exact installation preserves total declaration lookup from the input boundary. -/
theorem DeclarationAdditions.lookup_valid {before after ds}
    (effect : DeclarationAdditions before after ds) (valid : DeclarationLookupValid before) :
    DeclarationLookupValid after := by
  intro handle
  rw [effect.lookup]
  cases ds.find? (fun d => decide (d.name = handle)) with
  | none => exact valid handle
  | some declaration => exact ⟨some declaration, rfl⟩

end Kernel.Proof.Inductive
