import Proof.Nbe.MemoPrefixDefs
import Proof.Nbe.MemoStoreReads
import Proof.Nbe.TableBE
import Proof.Terms.Memo

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Nbe

/-- Replacing the types memo with prefix-certified entries preserves every replay bound. -/
theorem MemoPrefixes.setTypes {W R} (h : MemoPrefixes W R)
    (types : std.collections.hash.map.HashMap nbe.V nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global)
    (ready : ∀ v t, Model.FiniteMap.lookup types.contents v = some t → MemoValuePrefix W R v t) :
    MemoPrefixes W ⟨R.names, { R.s with types }, R.environment⟩ := by
  have growth := types_store_extendsBT R types
  exact {
  types := fun v t ht => (ready v t ht).mono growth
  infer := fun key t scope ht => (h.infer key t scope ht).mono growth
  domains := fun v slot hs hn => (h.domains v slot hs hn).mono growth
  whnf := fun v slot r hs hm => (h.whnf v slot r hs hm).mono growth
  red := fun v slot r hs hm hn => (h.red v slot r hs hm hn).mono growth
  checked := fun key t ht => by
    obtain ⟨v, scope, hk, bound⟩ := h.checked key t ht
    exact ⟨v, scope, hk, bound.mono growth⟩
  }

/-- Replacing the infer memo with prefix-certified entries preserves every replay bound. -/
theorem MemoPrefixes.setInfer {W R} (h : MemoPrefixes W R)
    (infer : table.Table (nbe.V × U32))
    (ready : ∀ key t scope, TableHas infer key (t, scope) → MemoTermPrefix W R key t) :
    MemoPrefixes W ⟨R.names, { R.s with infer }, R.environment⟩ := by
  have growth := inferStoreExtendsBT R infer
  exact {
  types := fun v t ht => (h.types v t ht).mono growth
  infer := fun key t scope ht => (ready key t scope ht).mono growth
  domains := fun v slot hs hn => (h.domains v slot hs hn).mono growth
  whnf := fun v slot r hs hm => (h.whnf v slot r hs hm).mono growth
  red := fun v slot r hs hm hn => (h.red v slot r hs hm hn).mono growth
  checked := fun key t ht => by
    obtain ⟨v, scope, hk, bound⟩ := h.checked key t ht
    exact ⟨v, scope, hk, bound.mono growth⟩
  }

/-- Replacing the checked memo with prefix-certified entries preserves every replay bound. -/
theorem MemoPrefixes.setChecked {W R} (h : MemoPrefixes W R)
    (checked : table.Table nbe.V)
    (ready : ∀ key t, TableHas checked key t → ∃ v scope : U32, key.val = v.val * 2^32 + scope.val ∧ MemoValuePrefix W R v t) :
    MemoPrefixes W ⟨R.names, { R.s with checked }, R.environment⟩ := by
  have growth := checked_store_extendsBT R checked
  exact {
  types := fun v t ht => (h.types v t ht).mono growth
  infer := fun key t scope ht => (h.infer key t scope ht).mono growth
  domains := fun v slot hs hn => (h.domains v slot hs hn).mono growth
  whnf := fun v slot r hs hm => (h.whnf v slot r hs hm).mono growth
  red := fun v slot r hs hm hn => (h.red v slot r hs hm hn).mono growth
  checked := fun key t ht => by
    obtain ⟨v, scope, hk, bound⟩ := ready key t ht
    exact ⟨v, scope, hk, bound.mono growth⟩
  }

/-- A generated value-type memo insertion records the key's prefix bound. -/
theorem MemoPrefixes.insertType {W R v t old types} (h : MemoPrefixes W R)
    (bound : MemoValuePrefix W R v t)
    (call : std.collections.hash.map.HashMap.insert nbe.V.Insts.CoreCmpEq nbe.V.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher R.s.types v t = ok (old, types)) :
    MemoPrefixes W ⟨R.names, { R.s with types }, R.environment⟩ := by
  apply h.setTypes types
  intro v' t' hit
  rw [Terms.map_insert_contents value_eq_specBT call] at hit
  by_cases same : v' = v
  · subst v'
    rw [Model.FiniteMap.lookup_put_same] at hit
    cases Option.some.inj hit
    exact bound
  · rw [Model.FiniteMap.lookup_put_other _ _ _ _ same] at hit
    exact h.types v' t' hit

/-- A generated checked-type memo insertion records every prefix of its immutable key. -/
theorem MemoPrefixes.insertChecked {W R v key t checked} {scope : U32} (h : MemoPrefixes W R)
    (packed : key.val = v.val * 2^32 + scope.val)
    (bound : MemoValuePrefix W R v t)
    (call : table.Table.insert nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      R.s.checked key t = ok checked) :
    MemoPrefixes W ⟨R.names, { R.s with checked }, R.environment⟩ := by
  apply h.setChecked checked
  intro key' t' hit
  rcases table_insert_has call hit with ⟨rfl, rfl⟩ | previous
  · exact ⟨v, scope, packed, bound⟩
  · exact h.checked key' t' previous

/-- A generated inference memo insertion records its syntax and captured-environment bound. -/
theorem MemoPrefixes.insertInfer {W R key t scope infer} (h : MemoPrefixes W R)
    (bound : MemoTermPrefix W R key t)
    (call : table.Table.insert (BuiltinCopy (nbe.V × U32))
      (Pair.Insts.CoreDefaultDefault nbe.V.Insts.CoreDefaultDefault core.default.DefaultU32)
      R.s.infer key (t, scope) = ok infer) :
    MemoPrefixes W ⟨R.names, { R.s with infer }, R.environment⟩ := by
  apply h.setInfer infer
  intro key' t' scope' hit
  rcases table_insert_has call hit with ⟨rfl, same⟩ | previous
  · cases same
    exact bound
  · exact h.infer key' t' scope' previous

end Kernel.Proof.Nbe
