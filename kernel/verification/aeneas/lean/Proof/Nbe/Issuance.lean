import Proof.Nbe.Cache

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- Evaluation retains the issued scope table and catalog and introduces local declarations, dependent values and local-id keys only in its active context. -/
structure EvaluatorIssuance (source target : Ghost) (before after : nbe.Store) : Prop where
  context : after.context = before.context
  scopes : after.scopes = before.scopes
  catalog : target.scopes = source.scopes
  locals : ∀ context index declaration, target.locals context index = some declaration →
    source.locals context index = some declaration ∨ context = before.context.val
  values : ∀ (handle : nbe.V) value context,
    (after.vals.val[handle.val]?).map nbe.Slot.val = some value →
    target.handles.val handle = .dependent context →
    (∃ original, (before.vals.val[handle.val]?).map nbe.Slot.val = some original ∧
      source.handles.val handle = .dependent context) ∨ context = before.context.val
  localIds : ∀ context index ty value handle,
    Kernel.Model.FiniteMap.lookup after.local_ids.contents (context, index, ty, value) = some handle →
    Kernel.Model.FiniteMap.lookup before.local_ids.contents (context, index, ty, value) = some handle ∨
      context = before.context

/-- An unchanged store and ghost retain issuance. -/
theorem EvaluatorIssuance.refl (ghost : Ghost) (store : nbe.Store) :
    EvaluatorIssuance ghost ghost store store :=
  ⟨rfl, rfl, rfl, fun _ _ _ present => .inl present,
    fun _ value _ present origin => .inl ⟨value, present, origin⟩,
    fun _ _ _ _ _ present => .inl present⟩

/-- Issuance composes along the actual stores and ghosts. -/
theorem EvaluatorIssuance.trans {first middle last before current after}
    (left : EvaluatorIssuance first middle before current)
    (right : EvaluatorIssuance middle last current after) :
    EvaluatorIssuance first last before after := by
  refine ⟨right.context.trans left.context, right.scopes.trans left.scopes,
    right.catalog.trans left.catalog, ?_, ?_, ?_⟩
  · intro context index declaration present
    rcases right.locals context index declaration present with old | active
    · exact left.locals context index declaration old
    · exact .inr (by simpa only [left.context] using active)
  · intro handle value context present origin
    rcases right.values handle value context present origin with ⟨original, old, origin⟩ | active
    · exact left.values handle original context old origin
    · exact .inr (by simpa only [left.context] using active)
  · intro context index ty value handle present
    rcases right.localIds context index ty value handle present with old | active
    · exact left.localIds context index ty value handle old
    · exact .inr (active.trans left.context)

/-- Writes retaining the issuance-relevant store fields and ghost retain issuance. -/
theorem EvaluatorIssuance.of_eq {G G' : Ghost} {before after : nbe.Store}
    (context : after.context = before.context) (scopes : after.scopes = before.scopes)
    (catalog : G'.scopes = G.scopes) (locals : G'.locals = G.locals)
    (values : (fun v : nbe.V => (after.vals.val[v.val]?).map nbe.Slot.val) =
      (fun v : nbe.V => (before.vals.val[v.val]?).map nbe.Slot.val)) (origins : G'.handles.val = G.handles.val)
    (ids : after.local_ids = before.local_ids) : EvaluatorIssuance G G' before after := by
  refine ⟨context, scopes, catalog, ?_, ?_, ?_⟩
  · intro c i d h
    exact .inl (locals ▸ h)
  · intro v value c present origin
    exact .inl ⟨value, (congrFun values v) ▸ present, origins ▸ origin⟩
  · intro c i ty value v h
    exact .inl (ids ▸ h)

/-- A dependent origin usable in a frame belongs to that frame's context. -/
theorem LocalOrigin.activeContext {o : LocalOrigin} {Δ : Ctx} (allowed : o.Allows Δ)
    {c : Nat} (origin : o = .dependent c) : c = Δ.context := by
  subst o
  exact allowed.symm

/-- Store growth carries issuance for its exact source and target ghosts. -/
structure EngineExtends (G G' : Ghost) (R R' : Rd) : Prop extends StoreExtends R R' where
  issuance : EvaluatorIssuance G G' R.s R'.s

instance {G G' R R'} : CoeOut (EngineExtends G G' R R') (StoreExtends R R') :=
  ⟨EngineExtends.toStoreExtends⟩

/-- An unchanged engine and ghost satisfy issued store growth. -/
theorem EngineExtends.refl {G : Ghost} (R : Rd) : EngineExtends G G R R :=
  ⟨.refl _, .refl _ _⟩

/-- Issued store growth composes with the same intermediate ghost. -/
theorem EngineExtends.trans {G G' G'' R R' R''}
    (first : EngineExtends G G' R R') (last : EngineExtends G' G'' R' R'') :
    EngineExtends G G'' R R'' :=
  ⟨first.toStoreExtends.trans last.toStoreExtends, first.issuance.trans last.issuance⟩

/-- Append-only growth with an issuance certificate retains both facts on one ghost pair. -/
theorem StoreExtends.issued {G G' R R'} (growth : StoreExtends R R')
    (issued : EvaluatorIssuance G G' R.s R'.s := by
      exact EvaluatorIssuance.of_eq rfl rfl rfl rfl rfl rfl rfl) : EngineExtends G G' R R' :=
  ⟨growth, issued⟩

end Kernel.Proof.Nbe
