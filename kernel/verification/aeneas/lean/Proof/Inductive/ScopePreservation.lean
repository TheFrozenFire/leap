import Proof.Inductive.ScopeSelection

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe
open Classical

/-- Engine creation retains the scope-table size on reuse and adds exactly one entry on fresh issuance. -/
theorem engine_new_scope_size {terms nodes metadata environment store params unsafe_ partial_ engine}
    (created : nbe.Engine.new terms nodes metadata environment store params unsafe_ partial_ = ok engine) :
    store.scopes.contents.entries.length ≤ engine.s.scopes.contents.entries.length ∧
      (Kernel.Model.FiniteMap.lookup store.scopes.contents (params, unsafe_, partial_) = none →
        engine.s.scopes.contents.entries.length = store.scopes.contents.entries.length + 1) := by
  unfold nbe.Engine.new at created
  obtain ⟨size, sizeCall, created⟩ := bind_eq_ok created
  obtain ⟨index, indexCall, created⟩ := bind_eq_ok created
  obtain ⟨next, increment, created⟩ := bind_eq_ok created
  obtain ⟨copied, cloned, created⟩ := bind_eq_ok created
  have same := Reader.vec_clone_result (clone := core.clone.CloneU32) (fun _ => rfl) cloned
  subst copied
  obtain ⟨⟨entry, back⟩, entered, created⟩ := bind_eq_ok created
  unfold std.collections.hash.map.HashMap.entry at entered
  rw [Kernel.Model.search_identity _ scope_key_eq_spec] at entered
  simp only [bind_ok] at entered
  split at entered
  · next stored value found =>
    cases Result.ok_injective entered
    obtain ⟨⟨scope, orBack⟩, inserted, created⟩ := bind_eq_ok created
    simp only [std.collections.hash.map.Entry.or_insert] at inserted
    cases Result.ok_injective inserted
    iterate 4
      obtain ⟨_, _, created⟩ := bind_eq_ok created
    obtain ⟨known, _, created⟩ := bind_eq_ok created
    cases Result.ok_injective created
    simp only [Kernel.Model.updateValue, List.length_map]
    constructor
    · exact Nat.le_refl _
    · intro absent
      simp only [Kernel.Model.FiniteMap.lookup, found, Option.map_some] at absent
      cases absent
  · next found =>
    split at entered
    · cases Result.ok_injective entered
      obtain ⟨⟨scope, orBack⟩, inserted, created⟩ := bind_eq_ok created
      simp only [std.collections.hash.map.Entry.or_insert] at inserted
      cases Result.ok_injective inserted
      iterate 4
        obtain ⟨_, _, created⟩ := bind_eq_ok created
      obtain ⟨known, _, created⟩ := bind_eq_ok created
      cases Result.ok_injective created
      have absent : ∀ p ∈ store.scopes.contents.entries, p.1 ≠ (params, unsafe_, partial_) := by
        simpa only [List.find?_eq_none, Bool.not_eq_true, decide_eq_false_iff_not] using found
      have unchanged : (store.scopes.contents.erase (params, unsafe_, partial_)).entries =
          store.scopes.contents.entries := by
        apply List.filter_eq_self.mpr
        intro p member
        simpa using absent p member
      simp only [Kernel.Model.FiniteMap.put, unchanged, List.length_cons]
      exact ⟨Nat.le_succ _, fun _ => trivial⟩
    · simp at entered

/-- Every scope-table entry remains ordinary when engine creation reuses or inserts its selected scope. -/
theorem engine_new_storeScopeBounds {terms nodes metadata environment store params unsafe_ partial_ engine}
    (bounds : StoreScopeBoundsBT store)
    (created : nbe.Engine.new terms nodes metadata environment store params unsafe_ partial_ = ok engine) :
    StoreScopeBoundsBT engine.s := by
  have selected := engine_new_scope_boundsBT bounds created
  unfold nbe.Engine.new at created
  obtain ⟨_, _, created⟩ := bind_eq_ok created
  obtain ⟨_, _, created⟩ := bind_eq_ok created
  obtain ⟨next, _, created⟩ := bind_eq_ok created
  obtain ⟨copied, cloned, created⟩ := bind_eq_ok created
  have same := Reader.vec_clone_result (clone := core.clone.CloneU32) (fun _ => rfl) cloned
  subst copied
  obtain ⟨⟨entry, back⟩, entered, created⟩ := bind_eq_ok created
  unfold std.collections.hash.map.HashMap.entry at entered
  rw [Kernel.Model.search_identity _ scope_key_eq_spec] at entered
  simp only [bind_ok] at entered
  split at entered
  · next stored value found =>
    cases Result.ok_injective entered
    obtain ⟨⟨scope, orBack⟩, inserted, created⟩ := bind_eq_ok created
    simp only [std.collections.hash.map.Entry.or_insert] at inserted
    cases Result.ok_injective inserted
    iterate 4
      obtain ⟨_, _, created⟩ := bind_eq_ok created
    obtain ⟨known, _, created⟩ := bind_eq_ok created
    cases Result.ok_injective created
    intro output member
    dsimp only [Kernel.Model.updateValue] at member
    obtain ⟨input, inputMember, equal⟩ := List.mem_map.mp member
    cases equal
    dsimp only
    split
    · exact selected
    · exact bounds input inputMember
  · next found =>
    split at entered
    · cases Result.ok_injective entered
      obtain ⟨⟨scope, orBack⟩, inserted, created⟩ := bind_eq_ok created
      simp only [std.collections.hash.map.Entry.or_insert] at inserted
      cases Result.ok_injective inserted
      iterate 4
        obtain ⟨_, _, created⟩ := bind_eq_ok created
      obtain ⟨known, _, created⟩ := bind_eq_ok created
      cases Result.ok_injective created
      intro pair member
      rcases List.mem_cons.mp member with rfl | member
      · exact selected
      · exact bounds pair (List.mem_of_mem_filter member)
    · simp at entered

/-- Checker creation preserves both the table size bound and ordinary scope entries while incrementing its local context. -/
theorem checker_new_scope_preservation {terms environment store params checker}
    (bounds : StoreScopeBoundsBT store)
    (created : check.Checker.new terms environment store params = ok checker) :
    StoreScopeBoundsBT checker.en.s ∧
      store.scopes.contents.entries.length ≤ checker.en.s.scopes.contents.entries.length ∧
      (Kernel.Model.FiniteMap.lookup store.scopes.contents (params, false, false) = none →
        checker.en.s.scopes.contents.entries.length = store.scopes.contents.entries.length + 1) := by
  unfold check.Checker.new at created
  obtain ⟨middle, context, created⟩ := bind_eq_ok created
  have scopes : middle.scopes = store.scopes := by
    unfold nbe.Store.new_local_context at context
    obtain ⟨_, _, context⟩ := bind_eq_ok context
    cases Result.ok_injective context
    rfl
  obtain ⟨engine, call, created⟩ := bind_eq_ok created
  cases Result.ok_injective created
  exact ⟨engine_new_storeScopeBounds (by simpa only [StoreScopeBoundsBT, scopes] using bounds) call,
    by simpa only [scopes] using engine_new_scope_size call⟩

/-- Issuing a reused checker's exact selected scope preserves the complete ghost-catalog bound. -/
theorem ScopeCatalogBounds.checker_new {W G Δ names before params checker parameters}
    (catalog : ScopeCatalogBounds G before.s)
    (invariant : Inv W G Δ names before)
    (bounds : StoreScopeBoundsBT before.s)
    (created : check.Checker.new before.t before.env before.s params = ok checker) :
    ScopeCatalogBounds (issueCheckerScope G checker.en.scope.val parameters) checker.en.s := by
  obtain ⟨_, size, freshSize⟩ := checker_new_scope_preservation bounds created
  have selected : checker.en.scope.val ≤ checker.en.s.scopes.contents.entries.length := by
    rcases (checker_new_scope_selection created).1 with reused | fresh
    · obtain ⟨oldParameters, _, issued⟩ := invariant.cache.scopes params false false checker.en.scope reused
      exact (catalog _ _ issued).trans size
    · have absent : Kernel.Model.FiniteMap.lookup before.s.scopes.contents (params, false, false) = none := by
        cases stored : Kernel.Model.FiniteMap.lookup before.s.scopes.contents (params, false, false) with
        | none => rfl
        | some stamp =>
          obtain ⟨oldParameters, _, issued⟩ := invariant.cache.scopes params false false stamp stored
          have bound := catalog _ _ issued
          have impossible : stamp = checker.en.scope := by
            unfold check.Checker.new at created
            obtain ⟨middle, context, created⟩ := bind_eq_ok created
            unfold nbe.Store.new_local_context at context
            obtain ⟨tag, _, context⟩ := bind_eq_ok context
            cases Result.ok_injective context
            obtain ⟨engine, engineCall, created⟩ := bind_eq_ok created
            cases Result.ok_injective created
            unfold nbe.Engine.new at engineCall
            obtain ⟨_, _, engineCall⟩ := bind_eq_ok engineCall
            obtain ⟨_, _, engineCall⟩ := bind_eq_ok engineCall
            obtain ⟨_, _, engineCall⟩ := bind_eq_ok engineCall
            obtain ⟨copy, cloned, engineCall⟩ := bind_eq_ok engineCall
            have same := Reader.vec_clone_result (clone := core.clone.CloneU32) (fun _ => rfl) cloned
            subst copy
            obtain ⟨⟨entry, back⟩, entered, engineCall⟩ := bind_eq_ok engineCall
            have effect := Reader.map_entry_effect scope_key_eq_spec entered
            cases entry with
            | Vacant vacant => simp_all
            | Occupied occupied =>
              obtain ⟨⟨_, _⟩, inserted, engineCall⟩ := bind_eq_ok engineCall
              simp only [std.collections.hash.map.Entry.or_insert] at inserted
              cases Result.ok_injective inserted
              repeat' (first
                | dsimp! only at engineCall
                | simp only [lift, bind_ok] at engineCall
                | (guard_cursor_bind engineCall; obtain ⟨_, _, engineCall⟩ := bind_eq_ok engineCall))
              cases Result.ok_injective engineCall
              exact Option.some.inj (stored.symm.trans effect.1)
          rw [impossible, fresh] at bound
          omega
      rw [freshSize absent, fresh]
  intro stamp names issued
  by_cases same : stamp = checker.en.scope.val
  · simpa only [same] using selected
  · simp only [issueCheckerScope, ite_eq_right same] at issued
    exact (catalog _ _ issued).trans size

end Kernel.Proof.Inductive
