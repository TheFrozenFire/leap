import Proof.Inductive.MetadataReplacement
import Proof.Inductive.IteratorRemaining

open Aeneas Aeneas.Std Aeneas.Std.WP Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Removing declarations erases exactly the selected names and retains every other lookup. -/
def RemovedDeclarations (before after : env.Environment) (removed : List U32) : Prop :=
  ∀ handle, lookupDecl after handle =
    if handle ∈ removed then ok none else lookupDecl before handle

/-- Verified installation replaces the supplied declarations and removes a subset of the generated names. -/
def PrunedOverrides (before after : env.Environment) (declarations generated : List env.Decl) : Prop :=
  ∃ middle removed, Overrides before middle declarations ∧ RemovedDeclarations middle after removed ∧
    ∀ handle ∈ removed, ∃ declaration ∈ generated, declaration.name = handle

/-- Every declaration returned as a generated recursor has the recursor kind. -/
def RecursorDeclarations (declarations : List env.Decl) : Prop :=
  ∀ declaration ∈ declarations, ∃ np ni nm minors rules k parent,
    declaration.kind = .Recursor np ni nm minors rules k parent

theorem RecursorDeclarations.not_target {declarations} (recursors : RecursorDeclarations declarations) :
    ∀ declaration ∈ declarations, ¬ MetadataTarget declaration := by
  intro declaration member
  obtain ⟨np, ni, nm, minors, rules, k, parent, kind⟩ := recursors declaration member
  simp only [MetadataTarget, kind, not_false_eq_true]

private abbrev nameIterator := core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
  (core.iter.traits.iterator.IteratorSliceIter env.Decl)
  inductive.verify_recs.closure.Insts.CoreOpsFunctionFnMutTupleShared0DeclU32

private abbrev omissionPredicate :=
  inductive.verify_recs.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool

private abbrev omissionIterator := core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator
  nameIterator omissionPredicate

private theorem omission_next_sources : ∀ self item next,
    StdModel.filterNext nameIterator omissionPredicate self = ok (item, next) →
    next.iter.iter.slice = self.iter.iter.slice ∧
      ∀ handle, item = some handle → ∃ declaration ∈ self.iter.iter.slice.val, declaration.name = handle := by
  partial_induct StdModel.filterNext
  intro rec ih self item next call
  dsimp only at call
  unfold core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next
    StdModel.mapIterator StdModel.mapNext at call
  dsimp only at call
  unfold core.slice.iter.IteratorSliceIter.next at call
  split at call
  · next bound =>
    simp only [bind_ok,
      inductive.verify_recs.closure.Insts.CoreOpsFunctionFnMutTupleShared0DeclU32.call_mut] at call
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
    simp only [bind_ok] at call
    obtain ⟨⟨keep, predicate⟩, tested, call⟩ := bind_eq_ok call
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
    cases keep with
    | true =>
      cases Result.ok_injective call
      refine ⟨rfl, ?_⟩
      intro handle same
      cases Option.some.inj same
      exact ⟨_, List.getElem_mem _, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at call
      have tail := ih _ _ _ call
      exact tail
  · simp only [bind_ok] at call
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
    simp only [bind_ok] at call
    cases Result.ok_injective call
    exact ⟨rfl, by intro handle impossible; cases impossible⟩

private theorem omission_collection_sources : ∀ iter acc out,
    alloc.vec.FromIteratorVec.iterToList omissionIterator iter acc = ok out →
    ∀ handle ∈ out, handle ∈ acc ∨ ∃ declaration ∈ iter.iter.iter.slice.val, declaration.name = handle := by
  partial_induct alloc.vec.FromIteratorVec.iterToList
  intro rec ih iter acc out call
  dsimp only at call
  obtain ⟨⟨item, next⟩, step, call⟩ := bind_eq_ok call
  have source := omission_next_sources _ _ _ step
  cases item with
  | none =>
    cases Result.ok_injective call
    intro handle member
    exact .inl (by simpa using member)
  | some handle =>
    intro selected member
    rcases ih _ _ _ call selected member with accumulated | generated
    · rcases List.mem_cons.mp accumulated with rfl | accumulated
      · exact .inr (source.2 _ rfl)
      · exact .inl accumulated
    · exact .inr (by simpa only [source.1] using generated)

/-- Every name selected for omission comes from the generated declaration slice. The predicate may discard names but cannot invent one. -/
theorem omitted_names_sources {generated : Slice env.Decl} {recs : Slice inductive.Rec} {omitted}
    (collection : core.iter.traits.iterator.Iterator.collect.default omissionIterator
      (core.iter.traits.collect.FromIteratorVec U32) ⟨⟨⟨generated, 0⟩, ()⟩, recs⟩ = ok omitted) :
    ∀ handle ∈ omitted.val, ∃ declaration ∈ generated.val, declaration.name = handle := by
  unfold core.iter.traits.iterator.Iterator.collect.default core.iter.traits.collect.FromIteratorVec
    alloc.vec.FromIteratorVec.from_iter at collection
  simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at collection
  obtain ⟨list, collected, collection⟩ := bind_eq_ok collection
  have sources := omission_collection_sources _ _ _ collected
  split at collection
  · cases Result.ok_injective collection
    intro handle member
    simp only [alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val] at member
    exact (sources handle member).resolve_left (by simp)
  · simp at collection

private noncomputable abbrev declarationLookup (map : storage.Map U32 (alloc.sync.Arc env.Decl)) (key : U32) :=
  storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    (core.borrow.Borrow.Blanket U32) map key

private theorem remove_declaration {before after : storage.Map U32 (alloc.sync.Arc env.Decl)}
    {old : Bool} {handle : U32}
    (call : storage.Map.remove U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 before handle = ok (old, after)) (key : U32) :
    declarationLookup after key = if key = handle then ok none else declarationLookup before key := by
  have effect := Terms.overlay_remove_get _ _ _ _ Terms.u32_eq_spec (fun _ => rfl) call key
  by_cases same : key = handle <;> simpa only [declarationLookup, same, ↓reduceIte] using effect

/-- The omission loop removes exactly the remaining iterator names. -/
theorem verify_recs_removal_spec : ∀ iter before after,
    inductive.verify_recs_loop1 iter before = ok after → ∀ handle,
      declarationLookup after handle = if handle ∈ iter.slice.val.drop iter.i then ok none else declarationLookup before handle := by
  partial_induct inductive.verify_recs_loop1
  intro rec ih iter before after call handle
  dsimp only at call
  obtain ⟨⟨item, next⟩, step, call⟩ := bind_eq_ok call
  have remaining := slice_next_remaining U32 _ _ _ step
  cases item with
  | none =>
    cases Result.ok_injective call
    simp only [remaining, List.not_mem_nil, ↓reduceIte]
  | some key =>
    try dsimp only at call
    obtain ⟨⟨old, middle⟩, removal, call⟩ := bind_eq_ok call
    dsimp only at remaining
    rw [ih _ _ _ call handle, remove_declaration removal handle, remaining]
    by_cases first : handle = key <;>
      by_cases later : handle ∈ next.slice.val.drop next.i <;> simp [first, later]

/-- Removing names cannot introduce a declaration. -/
theorem RemovedDeclarations.coverage {before after removed} (effect : RemovedDeclarations before after removed)
    {handle declaration} (found : lookupDecl after handle = ok (some declaration)) :
    lookupDecl before handle = ok (some declaration) := by
  rw [effect] at found
  split at found
  · simp at found
  · exact found

/-- Final bindings are exact earlier bindings or actual supplied replacements. -/
theorem PrunedOverrides.coverage {before after declarations generated}
    (effect : PrunedOverrides before after declarations generated) {handle declaration}
    (found : lookupDecl after handle = ok (some declaration)) :
    lookupDecl before handle = ok (some declaration) ∨ declaration ∈ declarations ∧ declaration.name = handle := by
  obtain ⟨middle, removed, replacement, removal, sources⟩ := effect
  exact replacement.coverage (removal.coverage found)

/-- Names outside both the replacement list and generated package retain their exact declarations. -/
theorem PrunedOverrides.retains_away {before after declarations generated handle declaration}
    (effect : PrunedOverrides before after declarations generated)
    (replacements : ∀ d ∈ declarations, d.name ≠ handle)
    (generatedNames : ∀ d ∈ generated, d.name ≠ handle)
    (found : lookupDecl before handle = ok (some declaration)) :
    lookupDecl after handle = ok (some declaration) := by
  obtain ⟨middle, removed, replacement, removal, sources⟩ := effect
  have retained := replacement.retains_unreplaced found replacements
  have absent : handle ∉ removed := by
    intro member
    obtain ⟨d, included, same⟩ := sources handle member
    exact generatedNames d included same
  rw [removal, if_neg absent]
  exact retained

/-- Verification preserves metadata targets when generated and replaced declarations are recursors. -/
theorem PrunedOverrides.retains_target {before after declarations generated handle declaration}
    (effect : PrunedOverrides before after declarations generated)
    (present : ∀ d ∈ generated, lookupDecl before d.name = ok (some d))
    (recursors : RecursorDeclarations generated)
    (replaced : ∀ replacement ∈ declarations, ∃ previous,
      lookupDecl before replacement.name = ok (some previous) ∧ ¬ MetadataTarget previous)
    (found : lookupDecl before handle = ok (some declaration)) (target : MetadataTarget declaration) :
    lookupDecl after handle = ok (some declaration) := by
  apply effect.retains_away _ _ found
  · intro replacement member equal
    obtain ⟨previous, old, nonTarget⟩ := replaced replacement member
    rw [equal] at old
    have same := Option.some.inj (Result.ok_injective (old.symm.trans found))
    exact nonTarget (same ▸ target)
  · intro generatedDecl member equal
    have old := present generatedDecl member
    rw [equal] at old
    have same := Option.some.inj (Result.ok_injective (old.symm.trans found))
    exact recursors.not_target generatedDecl member (same ▸ target)

/-- Reciprocal metadata survives supplied replacements and removal of generated recursors. -/
theorem PrunedOverrides.metadata {before after declarations generated}
    (effect : PrunedOverrides before after declarations generated) (old : MetadataInvariant before)
    (present : ∀ d ∈ generated, lookupDecl before d.name = ok (some d))
    (recursors : RecursorDeclarations generated)
    (replaced : ∀ replacement ∈ declarations, ∃ previous,
      lookupDecl before replacement.name = ok (some previous) ∧ ¬ MetadataTarget previous)
    (checked : ∀ replacement ∈ declarations, MetadataGood before replacement.name replacement) :
    MetadataInvariant after := by
  have growth := fun handle declaration found target =>
    effect.retains_target present recursors replaced (handle := handle) (declaration := declaration) found target
  intro handle declaration found
  rcases effect.coverage found with prior | ⟨member, key⟩
  · exact MetadataLinks.mono_targets growth (old handle declaration prior)
  · subst handle
    exact MetadataLinks.mono_targets growth (checked declaration member)

end Kernel.Proof.Inductive
