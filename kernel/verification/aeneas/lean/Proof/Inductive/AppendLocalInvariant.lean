import Proof.Inductive.CheckerLocal
import Proof.Inductive.AppendTermInvariant
import Proof.Nbe.QuoteNode

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

private theorem append_singleton_entry {α : Type} {xs : List α} {x y : α} {i : Nat}
    (entry : (xs ++ [x])[i]? = some y) :
    (i < xs.length ∧ xs[i]? = some y) ∨ (i = xs.length ∧ y = x) := by
  by_cases before : i < xs.length
  · exact .inl ⟨before, by simpa only [List.getElem?_append_left before] using entry⟩
  · rw [List.getElem?_append_right (by omega)] at entry
    have bound := (List.getElem?_eq_some_iff.mp entry).1
    have index : i - xs.length = 0 := by simp only [List.length_singleton] at bound; omega
    have equal : x = y := by simpa only [index, List.getElem?_cons_zero, Option.some.injEq] using entry
    exact .inr ⟨by omega, equal.symm⟩

/-- Appending a scoped raw declaration preserves the evaluator invariant. Its value and type codes remain lazy: the current table of evaluated locals is retained. -/
theorem inv_append_local {W G Δ names before} {locals : alloc.vec.Vec (U32 × Option U32)} {ty value}
    (invariant : Inv W G Δ names before)
    (entries : locals.val = before.locals.val ++ [(ty, value)])
    (typeRoot : (W.node ty).isSome)
    (typeScope : TermScoped W before.locals.val.length ty)
    (valueRoots : ∀ term, value = some term → (W.node term).isSome)
    (valueScopes : ∀ term, value = some term → TermScoped W before.locals.val.length term) :
    Inv W G {Δ with termLocals := locals.val} names {before with locals := locals} := by
  have frameExtension : FrameExtends Δ {Δ with termLocals := locals.val} := ⟨rfl, fun _ _ h => h⟩
  have count : Δ.termLocals.length ≤ locals.val.length := by
    rw [entries, invariant.frame.termLocals, List.length_append, List.length_singleton]
    omega
  have declarations : ∀ i rawTy rawValue, locals.val[i]? = some (rawTy, rawValue) →
      (i < before.locals.val.length ∧ before.locals.val[i]? = some (rawTy, rawValue)) ∨
      (i = before.locals.val.length ∧ (rawTy, rawValue) = (ty, value)) := by
    intro i rawTy rawValue entry
    rw [entries] at entry
    exact append_singleton_entry entry
  refine ⟨?_, invariant.current, invariant.scope, ?_, invariant.store, invariant.cache,
    invariant.handles, ?_, invariant.prefixes, invariant.termStore, ?_, invariant.clearable,
    invariant.memoPrefixes, invariant.localFresh⟩
  · refine ⟨invariant.frame.depth, invariant.frame.scope, invariant.frame.params,
      invariant.frame.context, ?_, invariant.frame.rigidFree, invariant.frame.created, rfl, ?_⟩
    · intro i decl present
      obtain ⟨info, term, raw, stored, index, val, reading, evaluated⟩ := invariant.frame.locals i decl present
      have bound := (List.getElem?_eq_some_iff.mp raw).1
      exact ⟨info, term, by simpa only [entries, List.getElem?_append_left bound] using raw,
        stored, index, val, reading, evaluated.locals_mono frameExtension⟩
    · intro i decl present
      obtain ⟨rawTy, handle, raw, cached⟩ := invariant.frame.recorded i decl present
      have bound := (List.getElem?_eq_some_iff.mp raw).1
      exact ⟨rawTy, handle, by simpa only [entries, List.getElem?_append_left bound] using raw, cached⟩
  · refine { invariant.world with terms := ?_ }
    intro view term node viewed stored
    cases Result.ok_injective viewed
    exact invariant.world.terms _ term node rfl stored
  · refine ⟨?_, ?_, ?_⟩
    · intro i rawTy rawValue raw
      rcases declarations i rawTy rawValue raw with ⟨_, old⟩ | ⟨index, equal⟩
      · exact invariant.termScopes.declarations i rawTy rawValue
          (by simpa only [invariant.frame.termLocals] using old)
      · cases equal
        rw [index]
        exact ⟨typeScope, valueScopes⟩
    · intro handle val raw usable
      have old := invariant.termScopes.closures handle val raw (by
        cases origin : G.handles.val handle <;>
          simpa only [Ghost.UsableVal, origin, LocalOrigin.Allows] using usable)
      cases val <;> try trivial
      all_goals first
        | exact ⟨old.1.mono count, old.2.mono count⟩
        | exact old.mono count
    · intro handle lid spine raw usable
      obtain ⟨info, present, bound⟩ := invariant.termScopes.localHeads handle lid spine raw (by
        cases origin : G.handles.val handle <;>
          simpa only [Ghost.UsableVal, origin, LocalOrigin.Allows] using usable)
      exact ⟨info, present, Nat.lt_of_lt_of_le bound count⟩
  · refine ⟨invariant.termRoots.slots, invariant.termRoots.locals, ?_⟩
    intro i rawTy rawValue raw
    rcases declarations i rawTy rawValue raw with ⟨_, old⟩ | ⟨_, equal⟩
    · exact invariant.termRoots.declarations i rawTy rawValue
        (by simpa only [invariant.frame.termLocals] using old)
    · cases equal
      exact ⟨typeRoot, valueRoots⟩

/-- An actual checker-local allocation preserves the full evaluator invariant and the complete term-store invariant under a total source assignment. The appended declaration is required to occupy scoped source syntax. -/
theorem checker_local_inv {W G Δ names before after ty value handle assignment}
    (gate : Needs.NativeTermsFrame)
    (invariant : Inv W G Δ names before.en)
    (store : Terms.StoreInvariant before.en.t before.en.env assignment)
    (total : ∀ index, ∃ annotation, assignment index = some annotation)
    (typeRoot : (W.node ty).isSome)
    (typeScope : TermScoped W before.en.locals.val.length ty)
    (valueRoots : ∀ term, value = some term → (W.node term).isSome)
    (valueScopes : ∀ term, value = some term → TermScoped W before.en.locals.val.length term)
    (call : check.Checker.local before ty value = ok (handle, after)) :
    ∃ W', TermsWorldExtends W W' before.en.t after.en.t before.en.env ∧
      Inv W' G {Δ with termLocals := after.en.locals.val} names after.en ∧
      Terms.StoreInvariant after.en.t before.en.env assignment := by
  obtain ⟨index, _, entries, interned, frame⟩ := checker_local_shape call
  obtain ⟨annotation, assigned⟩ := total index
  have freeRead : Terms.NodeReads before.en.t before.en.env assignment (.Free index)
      (.fvar index.val annotation) := .free assigned
  have preserved := store.node invariant.world.namesInjective freeRead interned
  obtain ⟨nodes, metas, universes⟩ := Terms.node_prefix interned
  have levels : arenaData before.en.t.u.levels <+: arenaData after.en.t.u.levels := by rw [universes]
  obtain ⟨growth, withTerms⟩ := inv_withTerms gate invariant nodes metas levels preserved.terms
    (Terms.node_count_bound (invariant.termStore.choose_spec.1.nodes) invariant.termStore.choose_spec.2.2.2.2 interned)
  have keep : ∀ term, (W.node term).isSome →
      ((worldWithTerms W before.en after.en.t).node term).isSome := by
    intro term present
    obtain ⟨node, raw⟩ := Option.isSome_iff_exists.mp present
    rw [growth.node term node raw]
    rfl
  have appended := inv_append_local withTerms entries (keep ty typeRoot)
    (typeScope.replay growth.toWorldExtends (inv_closed invariant) typeRoot)
    (fun term present => keep term (valueRoots term present))
    (fun term present => (valueScopes term present).replay growth.toWorldExtends
      (inv_closed invariant) (valueRoots term present))
  refine ⟨worldWithTerms W before.en after.en.t, growth, ?_, preserved⟩
  exact (congrArg (fun engine => Inv (worldWithTerms W before.en after.en.t) G
    {Δ with termLocals := after.en.locals.val} names engine) frame).mpr appended

end Kernel.Proof.Inductive
