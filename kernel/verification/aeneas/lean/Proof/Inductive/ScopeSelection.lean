import Proof.Inductive.ScopeIssuance
import Proof.Reader.NameAllocation

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

private theorem scope_parameter_list_eq (xs ys : List U32) (lengths : xs.length = ys.length) :
    List.allM (fun (pair : U32 × U32) => core.cmp.PartialEqU32.eq pair.1 pair.2) (xs.zip ys) =
      ok (decide (xs = ys)) := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp_all [List.allM] <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp_all
    | cons y ys =>
      have length : xs.length = ys.length := by simpa using lengths
      by_cases same : x = y
      · subst y
        simpa [List.allM, core.cmp.PartialEqU32, core.cmp.impls.PartialEqU32.eq] using ih ys length
      · simp [List.allM, core.cmp.PartialEqU32, core.cmp.impls.PartialEqU32.eq, same] <;> rfl

/-- The actual scope key compares the universe vector and both checking flags. -/
theorem scope_key_eq_spec : Kernel.Model.EqSpec (TupleVUT.Insts.CoreCmpEq
    (alloc.vec.Vec.Insts.CoreCmpEq alloc.alloc.Global core.cmp.EqU32)
    Bool.Insts.CoreCmpEq Bool.Insts.CoreCmpEq) := by
  intro first second
  rcases first with ⟨parameters, unsafe_, partial_⟩
  rcases second with ⟨parameters', unsafe_', partial_'⟩
  have vectors : alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU32 parameters parameters' =
      ok (decide (parameters = parameters')) := by
    unfold alloc.vec.partial_eq.PartialEqVec.eq
    split
    · next same =>
      rw [scope_parameter_list_eq _ _ same]
      simp only [alloc.vec.Vec.eq_iff]
    · next different =>
      have unequal : parameters ≠ parameters' := by intro equal; subst parameters'; exact different rfl
      simp only [unequal, decide_false]
  simp only [TupleVUT.Insts.CoreCmpEq, TupleVUT.Insts.CoreCmpPartialEqTupleVUT,
    TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq, alloc.vec.Vec.Insts.CoreCmpEq,
    core.cmp.PartialEqVec, vectors, bind_ok]
  by_cases same : parameters = parameters' <;>
    by_cases safe : unsafe_ = unsafe_' <;>
    simp [same, safe, Bool.Insts.CoreCmpEq, core.cmp.PartialEqBool,
      core.cmp.impls.PartialEqBool.eq]

/-- Scope selection reuses an exact old key or installs one new key at `len + 1`. Every resulting table lookup is old or is that selected key. -/
theorem engine_new_scope_selection {terms nodes metadata environment store params unsafe_ partial_ engine}
    (created : nbe.Engine.new terms nodes metadata environment store params unsafe_ partial_ = ok engine) :
    (Kernel.Model.FiniteMap.lookup store.scopes.contents (params, unsafe_, partial_) = some engine.scope ∨
      engine.scope.val = store.scopes.contents.entries.length + 1) ∧
    (∀ ps u p stamp,
      Kernel.Model.FiniteMap.lookup engine.s.scopes.contents (ps, u, p) = some stamp →
      Kernel.Model.FiniteMap.lookup store.scopes.contents (ps, u, p) = some stamp ∨
        ps = params ∧ stamp = engine.scope) ∧
    Kernel.Model.FiniteMap.lookup engine.s.scopes.contents (params, unsafe_, partial_) = some engine.scope := by
  unfold nbe.Engine.new at created
  obtain ⟨size, sizeCall, created⟩ := bind_eq_ok created
  obtain ⟨index, indexCall, created⟩ := bind_eq_ok created
  obtain ⟨next, increment, created⟩ := bind_eq_ok created
  obtain ⟨copied, cloning, created⟩ := bind_eq_ok created
  have same := Reader.vec_clone_result (clone := core.clone.CloneU32) (fun _ => rfl) cloning
  subst copied
  obtain ⟨⟨entry, back⟩, entered, created⟩ := bind_eq_ok created
  have effect := Reader.map_entry_effect scope_key_eq_spec entered
  obtain ⟨⟨scope, orBack⟩, insertion, created⟩ := bind_eq_ok created
  iterate 4
    obtain ⟨_, _, created⟩ := bind_eq_ok created
  obtain ⟨known, _, created⟩ := bind_eq_ok created
  cases Result.ok_injective created
  cases entry with
  | Occupied occupied =>
    simp only [std.collections.hash.map.Entry.or_insert] at insertion
    cases Result.ok_injective insertion
    refine ⟨.inl effect.1, ?_, ?_⟩
    · intro ps u p stamp found
      exact .inl ((effect.2 (ps, u, p)) ▸ found)
    · exact (effect.2 (params, unsafe_, partial_)).trans effect.1
  | Vacant vacant =>
    simp only [std.collections.hash.map.Entry.or_insert] at insertion
    cases Result.ok_injective insertion
    have sizeEq : size.val = store.scopes.contents.entries.length := by
      unfold std.collections.hash.map.HashMap.len at sizeCall
      cases Result.ok_injective sizeCall
      rfl
    have indexEq := id_val indexCall
    have added := UScalar.add_equiv index 1#u32
    rw [increment] at added
    have nextEq : next.val = store.scopes.contents.entries.length + 1 := by
      simp only [Result.match.ok] at added
      scalar_tac
    refine ⟨.inr nextEq, ?_, ?_⟩
    swap
    · change Kernel.Model.FiniteMap.lookup (back (.Vacant {vacant with value := some next})).contents
        (params, unsafe_, partial_) = some next
      rw [effect.2.2, Kernel.Model.FiniteMap.lookup_put_same]
    intro ps u p stamp found
    change Kernel.Model.FiniteMap.lookup
      (back (.Vacant {vacant with value := some next})).contents (ps, u, p) = some stamp at found
    rw [effect.2.2] at found
    by_cases key : (ps, u, p) = (params, unsafe_, partial_)
    · cases key
      rw [Kernel.Model.FiniteMap.lookup_put_same] at found
      cases Option.some.inj found
      exact .inr ⟨rfl, rfl⟩
    · exact .inl (by rw [Kernel.Model.FiniteMap.lookup_put_other _ _ _ _ key] at found; exact found)

/-- Checker creation changes the local-context identity before selecting its scope; the old scope table and the formal-parameter key are retained exactly. -/
theorem checker_new_scope_selection {terms environment store params checker}
    (created : check.Checker.new terms environment store params = ok checker) :
    (Kernel.Model.FiniteMap.lookup store.scopes.contents (params, false, false) = some checker.en.scope ∨
      checker.en.scope.val = store.scopes.contents.entries.length + 1) ∧
    (∀ ps u p stamp,
      Kernel.Model.FiniteMap.lookup checker.en.s.scopes.contents (ps, u, p) = some stamp →
      Kernel.Model.FiniteMap.lookup store.scopes.contents (ps, u, p) = some stamp ∨
        ps = params ∧ stamp = checker.en.scope) ∧
    Kernel.Model.FiniteMap.lookup checker.en.s.scopes.contents (params, false, false) = some checker.en.scope := by
  unfold check.Checker.new at created
  obtain ⟨middle, context, created⟩ := bind_eq_ok created
  have unchanged : middle.scopes = store.scopes := by
    unfold nbe.Store.new_local_context at context
    obtain ⟨tag, increment, context⟩ := bind_eq_ok context
    cases Result.ok_injective context
    rfl
  simp only [lift, bind_ok] at created
  obtain ⟨engine, call, created⟩ := bind_eq_ok created
  cases Result.ok_injective created
  simpa only [unchanged] using engine_new_scope_selection call

/-- Every ghost checking scope has already been allocated by the store. This excludes a future ghost assignment at the next fresh scope. -/
def ScopeCatalogBounds (G : Ghost) (store : nbe.Store) : Prop :=
  ∀ stamp parameters, G.scopes stamp = some parameters → stamp ≤ store.scopes.contents.entries.length

/-- The first checker establishes the issued-scope catalog bound from the default store's empty table and its exact selected entry. -/
theorem checker_new_default_scopeCatalog {terms environment store params checker parameters}
    (W : World)
    (default : nbe.Store.Insts.CoreDefaultDefault.default = ok store)
    (created : check.Checker.new terms environment store params = ok checker) :
    ScopeCatalogBounds (checkerInitialGhost checker.en parameters) checker.en.s := by
  have empty : store.scopes.contents.entries = [] := by
    cases entries : store.scopes.contents.entries with
    | nil => rfl
    | cons entry rest =>
      have absent := (defaultStore_spec store default environment.name_keys environment W).1.scopes entry.1
      simp [Kernel.Model.FiniteMap.lookup, entries] at absent
  obtain ⟨selected, _, present⟩ := checker_new_scope_selection created
  have first : checker.en.scope.val = 1 := by
    rcases selected with found | fresh
    · simp [Kernel.Model.FiniteMap.lookup, empty] at found
    · simpa only [empty, List.length_nil, Nat.zero_add] using fresh
  have size : 1 ≤ checker.en.s.scopes.contents.entries.length := by
    cases entries : checker.en.s.scopes.contents.entries with
    | nil => simp [Kernel.Model.FiniteMap.lookup, entries] at present
    | cons entry rest => simp
  intro stamp names issued
  by_cases same : stamp = checker.en.scope.val
  · simpa only [same, first] using size
  · simp only [checkerInitialGhost, same, ↓reduceIte] at issued
    cases issued

/-- The store's selected scope agrees with its formal universe parameters. Existing keys use their cached readings; fresh keys cannot already have a ghost assignment. -/
theorem checker_new_scope_compatible {W G Δ names before params checker parameters}
    (invariant : Inv W G Δ names before)
    (catalog : ScopeCatalogBounds G before.s)
    (universes : List.Forall₂ (CNameReads before.env) params.val parameters)
    (created : check.Checker.new before.t before.env before.s params = ok checker) :
    ∀ previous, G.scopes checker.en.scope.val = some previous → previous = parameters := by
  intro previous present
  rcases (checker_new_scope_selection created).1 with reused | fresh
  · obtain ⟨storedParameters, readings, issued⟩ := invariant.cache.scopes params false false checker.en.scope reused
    have same := Option.some.inj (issued.symm.trans present)
    subst storedParameters
    have read : List.Forall₂ (CNameReads before.env) params.val previous := by
      change List.Forall₂ (fun p n => ∃ ln, NameReads before.env.name_keys p ln ∧
        n = ConLeche.Name.ofLeanName ln) params.val previous
      simpa only [invariant.world.nameKeys, Rd.ofEngine] using readings
    exact forall₂_functional (r := CNameReads before.env) CNameReads.functional read universes
  · have bound := catalog _ _ present
    omega

/-- Actual scope selection discharges both scope-issuance premises of reused checker initialization. Only bounds on already issued contexts and scopes remain as phase invariants. -/
theorem checker_new_reused_issued_inv {W G Δ names before params checker parameters}
    (invariant : Inv W G Δ names before)
    (contexts : StoreContextBounds G before.s)
    (catalog : ScopeCatalogBounds G before.s)
    (scopes : StoreScopeBoundsBT before.s)
    (created : check.Checker.new before.t before.env before.s params = ok checker)
    (matching : StructuralWorldMatches W names checker.en)
    (universes : List.Forall₂ (CNameReads before.env) params.val parameters) :
    Inv W (issueCheckerScope G checker.en.scope.val parameters)
      (checkerInitialFrame checker.en parameters) names checker.en :=
  checker_new_issued_scope_inv invariant contexts scopes created matching universes
    (checker_new_scope_compatible invariant catalog universes created)
    (checker_new_scope_selection created).2.1

end Kernel.Proof.Inductive
