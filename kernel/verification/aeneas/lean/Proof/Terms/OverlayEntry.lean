import Proof.Terms.OverlayMap

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Terms
open Classical
set_option maxHeartbeats 1000000

private theorem lookup_update_self {K V : Type} (m : Model.FiniteMap K V) (k : K) (v : V)
    (hk : m.lookup k = some v) (q : K) :
    (Model.updateValue m k v).lookup q = m.lookup q := by
  by_cases hq : q = k
  · subst q
    rw [Model.lookup_updateValue_same _ _ _ _ hk, hk]
  · rw [Model.lookup_updateValue]
    generalize hf : m.entries.find? (fun p => decide (p.1 = q)) = found
    cases found with
    | none => simp [Model.FiniteMap.lookup, hf]
    | some p =>
      have hp := Model.find_key _ _ _ hf
      have hpk : p.1 ≠ k := by simpa [hp] using hq
      simp [Model.FiniteMap.lookup, hf, hpk]

/-- The backward entry borrow preserves occupied bindings and commits vacant insertions at exactly the requested key. -/
theorem map_entry_effect {K V S A H : Type} {eq : core.cmp.Eq K}
    {hash : core.hash.Hash K} {build : core.hash.BuildHasher S H}
    {m : std.collections.hash.map.HashMap K V S A} {key : K} {e back}
    (heq : Model.EqSpec eq)
    (h : std.collections.hash.map.HashMap.entry eq hash build m key = ok (e, back)) :
    match e with
    | .Occupied o => m.contents.lookup key = some o.value ∧
        ∀ q, (back e).contents.lookup q = m.contents.lookup q
    | .Vacant v => v.keyValue = key ∧ m.contents.lookup key = none ∧
        ∀ value, (back (.Vacant {v with value := some value})).contents =
          m.contents.put key value := by
  unfold std.collections.hash.map.HashMap.entry at h
  rw [Model.search_identity _ heq] at h
  simp only [bind_ok] at h
  generalize hf : m.contents.entries.find? (fun p => decide (p.1 = key)) = found at h
  cases found with
  | none =>
    dsimp only at h
    split at h
    · cases Result.ok_injective h
      exact ⟨rfl, by simp [Model.FiniteMap.lookup, hf], fun _ => rfl⟩
    · simp at h
  | some p =>
    rcases p with ⟨stored, value⟩
    dsimp only at h
    cases Result.ok_injective h
    have hp := Model.find_key _ _ _ hf
    change stored = key at hp
    have hl : m.contents.lookup key = some value := by simp [Model.FiniteMap.lookup, hf]
    exact ⟨hl, fun q => lookup_update_self _ _ _ (by simpa [hp] using hl) q⟩


/-- A vacant entry commits its insertion through both generated backward borrows. -/
def VacancyEffect {K V : Type} (hash : core.hash.Hash K) (eqK : core.cmp.Eq K)
    (stable : storage.StableHash K) (clone : core.clone.Clone K)
    (map : storage.Map K V) (key : K) (vacant : storage.VacantEntry K V)
    (back : storage.Entry K V → storage.Map K V) : Prop :=
  ∀ key' prepared keyBack,
    storage.VacantEntry.with_key hash eqK stable clone vacant = ok ((key', prepared), keyBack) →
    key' = key ∧ ∀ value inserted,
      storage.VacantEntry.insert hash eqK stable clone prepared value = ok inserted →
      ∀ q, storage.Map.get hash eqK stable hash eqK stable (core.borrow.Borrow.Blanket K)
        (back (.Vacant (keyBack inserted))) q =
        if q = key then ok (some value) else
          storage.Map.get hash eqK stable hash eqK stable (core.borrow.Borrow.Blanket K) map q

/-- Exact operational effect of a storage entry and its backward borrow. -/
def EntryEffect {K V : Type} (hash : core.hash.Hash K) (eqK : core.cmp.Eq K)
    (stable : storage.StableHash K) (ck : core.clone.Clone K)
    (map : storage.Map K V) (key : K) (entry : storage.Entry K V)
    (back : storage.Entry K V → storage.Map K V) : Prop :=
  match entry with
  | .Occupied value =>
    storage.Map.get hash eqK stable hash eqK stable (core.borrow.Borrow.Blanket K) map key = ok (some value) ∧
    ∀ q, storage.Map.get hash eqK stable hash eqK stable (core.borrow.Borrow.Blanket K)
      (back (.Occupied value)) q =
      storage.Map.get hash eqK stable hash eqK stable (core.borrow.Borrow.Blanket K) map q
  | .Vacant vacant =>
    storage.Map.get hash eqK stable hash eqK stable (core.borrow.Borrow.Blanket K) map key = ok none ∧
    VacancyEffect hash eqK stable ck map key vacant back

/-- Storage entries retain occupied lookups and commit precisely one vacant binding,
including entries borrowed from immutable bases and transactional overlays. -/
theorem overlay_entry_effect {K V : Type} (hash : core.hash.Hash K)
    (eqK : core.cmp.Eq K) (stable : storage.StableHash K)
    (ck : core.clone.Clone K) (cv : core.clone.Clone V)
    (heq : Model.EqSpec eqK) (hk : ∀ k, ck.clone k = ok k) (hv : ∀ v, cv.clone v = ok v)
    {map : storage.Map K V} {key : K} {entry back}
    (call : storage.Map.entry hash eqK stable ck cv map key = ok (entry, back)) :
    EntryEffect hash eqK stable ck map key entry back := by
  have overlay {entry back}
      (call : storage.Map.overlay_entry hash eqK stable ck cv map key = ok (entry, back)) :
      EntryEffect hash eqK stable ck map key entry back := by
    unfold storage.Map.overlay_entry at call
    obtain ⟨found, lookup, call⟩ := bind_eq_ok call
    cases found with
    | none =>
      cases Result.ok_injective call
      refine ⟨lookup, ?_⟩
      intro key' prepared keyBack withKey
      simp only [storage.VacantEntry.with_key, hk, bind_ok] at withKey
      cases Result.ok_injective withKey
      refine ⟨rfl, ?_⟩
      intro value inserted insert q
      unfold storage.VacantEntry.insert at insert
      obtain ⟨updated, installation, insert⟩ := bind_eq_ok insert
      cases Result.ok_injective insert
      exact overlay_insert_get hash eqK stable ck heq installation q
    | some value =>
      simp only [hv, bind_ok] at call
      cases Result.ok_injective call
      exact ⟨lookup, fun _ => rfl⟩
  unfold storage.Map.entry at call
  cases hf : map.flat with
  | some table =>
    simp only [hf, core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte] at call
    exact overlay call
  | none =>
    simp only [hf, core.option.Option.is_none, Option.isNone, ↓reduceIte] at call
    cases hu : map.undo with
    | some undo =>
      simp only [hu, core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte] at call
      exact overlay call
    | none =>
      simp only [hu, core.option.Option.is_none, Option.isNone, ↓reduceIte] at call
      unfold storage.Map.local_entry at call
      obtain ⟨⟨localEntry, localBack⟩, localCall, call⟩ := bind_eq_ok call
      have effect := map_entry_effect heq localCall
      cases localEntry with
      | Occupied occupied =>
        simp only [std.collections.hash.map.OccupiedEntry.get, hv, bind_ok] at call
        cases Result.ok_injective call
        refine ⟨?_, ?_⟩
        · rw [overlay_get_eq hash eqK stable heq, effect.1]
        · intro q
          rw [overlay_get_eq hash eqK stable heq, effect.2 q,
            overlay_get_eq hash eqK stable heq]
          cases map.local.contents.lookup q <;> simp [hf]
      | Vacant vacant =>
        cases Result.ok_injective call
        obtain ⟨keyEq, absent, commit⟩ := effect
        refine ⟨?_, ?_⟩
        · rw [overlay_get_eq hash eqK stable heq, absent]
          simp [hf]
        · intro key' prepared keyBack withKey
          simp only [storage.VacantEntry.with_key, std.collections.hash.map.VacantEntry.key,
            hk, bind_ok] at withKey
          cases Result.ok_injective withKey
          refine ⟨keyEq, ?_⟩
          intro value inserted insert q
          simp only [storage.VacantEntry.insert, std.collections.hash.map.VacantEntry.insert,
            bind_ok] at insert
          cases Result.ok_injective insert
          rw [overlay_get_eq hash eqK stable heq, commit value,
            overlay_get_eq hash eqK stable heq]
          by_cases same : q = key
          · subst q; simp
          · rw [Model.FiniteMap.lookup_put_other _ _ _ _ same, if_neg same]
            cases map.local.contents.lookup q <;> simp [hf]

end Kernel.Proof.Terms
