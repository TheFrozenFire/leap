import Proof.Inductive.ScopePreservation

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- The issued-context, ghost-catalog and ordinary-scope bounds retained between installer checker phases. -/
structure CheckerPhaseBounds (ghost : Ghost) (store : nbe.Store) : Prop where
  contexts : StoreContextBounds ghost store
  catalog : ScopeCatalogBounds ghost store
  scopes : StoreScopeBoundsBT store

/-- Reused checker creation returns all issuance bounds for the next phase, with its selected scope recorded in the ghost. -/
theorem CheckerPhaseBounds.checker_new {W G Δ names before params checker parameters}
    (bounds : CheckerPhaseBounds G before.s)
    (invariant : Inv W G Δ names before)
    (created : check.Checker.new before.t before.env before.s params = ok checker) :
    CheckerPhaseBounds (issueCheckerScope G checker.en.scope.val parameters) checker.en.s :=
  ⟨(bounds.contexts.checker_new created).issueCheckerScope,
    bounds.catalog.checker_new invariant bounds.scopes created,
    (checker_new_scope_preservation bounds.scopes created).1⟩

/-- The default store and first successful checker creation establish every issuance bound. -/
theorem checker_new_default_phaseBounds {terms environment store params checker parameters}
    (W : World)
    (default : nbe.Store.Insts.CoreDefaultDefault.default = ok store)
    (created : check.Checker.new terms environment store params = ok checker) :
    CheckerPhaseBounds (checkerInitialGhost checker.en parameters) checker.en.s := by
  have scopes : StoreScopeBoundsBT store := by
    have empty := (defaultStore_spec store default environment.name_keys environment W).1.scopes
    intro pair member
    have impossible : store.scopes.contents.entries = [] := by
      cases entries : store.scopes.contents.entries with
      | nil => rfl
      | cons entry rest =>
        have absent := empty entry.1
        simp [Kernel.Model.FiniteMap.lookup, entries] at absent
    simp only [impossible, List.not_mem_nil] at member
  exact ⟨(store_default_contextBounds W default).checker_new created,
    checker_new_default_scopeCatalog W default created,
    (checker_new_scope_preservation scopes created).1⟩

end Kernel.Proof.Inductive
