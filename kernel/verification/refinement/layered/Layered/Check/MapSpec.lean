import Layered.Check.EnvOK
import LeapRefinement.Models.Host

/-!
# Map Insertion

`storage::Map::insert` (`storage.rs:482-496`) writes the key to the local hash map and drops it from
the removed set, leaving the flat base as it is. For keys with lawful equality, a lookup after an
insertion returns the inserted value at the key and the earlier lookup everywhere else.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint

namespace Layered.Check

variable {K Q V : Type} [DecidableEq Q]

/-- Rust equality that agrees with Lean equality. -/
def LawfulEq {T : Type} [DecidableEq T] (E : core.cmp.Eq T) : Prop :=
  ∀ a b, E.partialEqInst.eq a b = Result.ok (decide (a = b))

theorem search_find {B : core.borrow.Borrow K Q} {f : K → Q} (hB : ∀ x, B.borrow x = Result.ok (f x))
    {E : core.cmp.Eq Q} (hE : LawfulEq E) (q : Q) :
    ∀ l : List (K × V), FiniteMap.search B E q l = Result.ok (l.find? (fun p => decide (f p.1 = q)))
  | [] => rfl
  | p :: ps => by
    simp only [FiniteMap.search, hB, hE (f p.1) q, bind_ok, List.find?_cons]
    by_cases h : f p.1 = q
    · simp [h]
    · simp [h, search_find hB hE q ps]

private theorem find_put (f : K → Q) (m : FiniteMap K V) (k : K) (q : Q) (v : V) :
    (m.put k v).entries.find? (fun p => decide (f p.1 = q)) =
      if q = f k then some (k, v) else m.entries.find? (fun p => decide (f p.1 = q)) := by
  simp only [FiniteMap.put, FiniteMap.erase, List.find?_cons]
  by_cases h : q = f k
  · subst h; simp
  · have hkq : ¬ f k = q := fun e => h e.symm
    simp only [hkq, decide_false, h, ↓reduceIte]
    rw [List.find?_filter]
    congr 1
    funext p
    by_cases hp : f p.1 = q
    · have : p.1 ≠ k := fun e => hkq (e ▸ hp)
      simp [hp, this]
    · simp [hp]

private theorem find_erase (f : K → Q) (m : FiniteMap K V) (k : K) (q : Q) (hq : q ≠ f k) :
    (m.erase k).entries.find? (fun p => decide (f p.1 = q)) =
      m.entries.find? (fun p => decide (f p.1 = q)) := by
  simp only [FiniteMap.erase]
  rw [List.find?_filter]
  congr 1
  funext p
  by_cases hp : f p.1 = q
  · have : p.1 ≠ k := fun e => hq (e ▸ hp).symm
    simp [hp, this]
  · simp [hp]

section
variable {S A Hs : Type} (build : core.hash.BuildHasher S Hs)

theorem hashmap_get (E : core.cmp.Eq K) (H : core.hash.Hash K) {B : core.borrow.Borrow K Q} {f : K → Q}
    (hB : ∀ x, B.borrow x = Result.ok (f x)) (H1 : core.hash.Hash Q) {E1 : core.cmp.Eq Q} (hE : LawfulEq E1)
    (m : std.collections.hash.map.HashMap K V S A) (q : Q) :
    std.collections.hash.map.HashMap.get E H build B H1 E1 m q =
      Result.ok ((m.contents.entries.find? (fun p => decide (f p.1 = q))).map Prod.snd) := by
  simp only [std.collections.hash.map.HashMap.get, search_find hB hE, bind_ok]

theorem hashset_contains (E : core.cmp.Eq K) (H : core.hash.Hash K) {B : core.borrow.Borrow K Q}
    {f : K → Q} (hB : ∀ x, B.borrow x = Result.ok (f x)) (H1 : core.hash.Hash Q) {E1 : core.cmp.Eq Q}
    (hE : LawfulEq E1) (st : std.collections.hash.set.HashSet K S A) (q : Q) :
    std.collections.hash.set.HashSet.contains E H build B H1 E1 st q =
      Result.ok ((st.map.contents.entries.find? (fun p => decide (f p.1 = q))).isSome) := by
  simp only [std.collections.hash.set.HashSet.contains, search_find hB hE, bind_ok]

theorem hashmap_insert [DecidableEq K] (E : core.cmp.Eq K) (H : core.hash.Hash K) (hE : LawfulEq E)
    {m m' : std.collections.hash.map.HashMap K V S A} {k : K} {v : V}
    {old : Option V} (h : std.collections.hash.map.HashMap.insert E H build m k v = Result.ok (old, m')) :
    m'.contents = m.contents.put k v := by
  unfold std.collections.hash.map.HashMap.insert at h
  rw [search_find (B := ⟨fun k => Result.ok k⟩) (f := id) (fun _ => rfl) hE] at h
  simp only [bind_ok] at h
  generalize hf : List.find? (fun p => decide (id p.1 = k)) m.contents.entries = fo at h
  have hkey : ∀ p, fo = some p → p.1 = k := fun p hp => by
    subst hf; simpa using List.find?_some hp
  obtain ⟨m1, hm1, h⟩ := bind_eq_ok h
  cases (Prod.mk.inj (Result.ok_injective h)).2
  have hput : ∀ key, KernelModel.withContents m (m.contents.put key v) = Result.ok m' →
      m'.contents = m.contents.put key v := by
    intro key hw
    unfold KernelModel.withContents at hw
    by_cases hc : (m.contents.put key v).entries.length ≤ Usize.max
    · simp only [hc, ↓reduceDIte] at hw; cases Result.ok_injective hw; rfl
    · simp only [hc, ↓reduceDIte] at hw; simp at hw
  cases fo with
  | none => exact hput _ hm1
  | some p =>
    have e := hput _ hm1
    simp only at e
    rw [e, hkey p rfl]

theorem hashset_remove [DecidableEq K] (E : core.cmp.Eq K) (H : core.hash.Hash K) (hE : LawfulEq E) (f : K → Q)
    {st st' : std.collections.hash.set.HashSet K S A} {k : K} {b : Bool}
    (h : std.collections.hash.set.HashSet.remove E H build (core.borrow.Borrow.Blanket K) H E st k = Result.ok (b, st'))
    (q : Q) (hq : q ≠ f k) :
    st'.map.contents.entries.find? (fun p => decide (f p.1 = q)) =
      st.map.contents.entries.find? (fun p => decide (f p.1 = q)) := by
  unfold std.collections.hash.set.HashSet.remove std.collections.hash.map.HashMap.remove at h
  rw [search_find (B := core.borrow.Borrow.Blanket K) (f := id) (fun _ => rfl) hE] at h
  simp only [bind_ok] at h
  split at h
  · simp only [bind_ok] at h
    cases (Prod.mk.inj (Result.ok_injective h)).2; rfl
  · rename_i k' v' hfound
    simp only [bind_ok] at h
    cases (Prod.mk.inj (Result.ok_injective h)).2
    have hk' : k' = k := by simpa using List.find?_some hfound
    subst hk'
    exact find_erase f _ _ q hq

end

/-- The probe loop of a flat map lookup reads only the flat table, not the map it is threaded with. -/
theorem get_base_loop_irrel {K V Q : Type} (H : core.hash.Hash K) (E : core.cmp.Eq Q)
    (B : core.borrow.Borrow K Q) (P : storage.PageRecord (K × V)) (key : Q)
    (val : alloc.sync.Arc (storage.FlatMap K V)) (slots : Slice U64) (hash : U32)
    (bb : storage.Base (K × V)) (sl : storage.packed.HashSlots) :
    ∀ (n : Nat) (s remaining : Usize), remaining.val = n → ∀ m1 m2 : storage.Map K V,
      storage.Map.get_base_loop H E B P m1 key val slots hash s remaining bb sl =
      storage.Map.get_base_loop H E B P m2 key val slots hash s remaining bb sl := by
  sorry

/-- A flat map lookup reads only the map's flat table. -/
theorem get_base_flat {K V Q : Type} (H : core.hash.Hash K) (E : core.cmp.Eq K) (S : storage.StableHash K)
    (H1 : core.hash.Hash Q) (E1 : core.cmp.Eq Q) (S1 : storage.StableHash Q) (B : core.borrow.Borrow K Q)
    (P : storage.PageRecord (K × V)) {m m' : storage.Map K V} (hf : m'.flat = m.flat) (q : Q) :
    storage.Map.get_base H E S H1 E1 S1 B P m' q = storage.Map.get_base H E S H1 E1 S1 B P m q := by
  sorry

section
variable (H : core.hash.Hash K) (E : core.cmp.Eq K) (S : storage.StableHash K) (H1 : core.hash.Hash Q)
  (E1 : core.cmp.Eq Q) (S1 : storage.StableHash Q) {B : core.borrow.Borrow K Q} {f : K → Q}
  (P : storage.PageRecord (K × V))

theorem map_get_congr (hB : ∀ x, B.borrow x = Result.ok (f x)) (hE1 : LawfulEq E1)
    {m m' : storage.Map K V} (q : Q)
    (hl : m'.«local».contents.entries.find? (fun p => decide (f p.1 = q)) =
      m.«local».contents.entries.find? (fun p => decide (f p.1 = q)))
    (hr : m'.removed.map.contents.entries.find? (fun p => decide (f p.1 = q)) =
      m.removed.map.contents.entries.find? (fun p => decide (f p.1 = q)))
    (hf : m'.flat = m.flat) :
    storage.Map.get H E S H1 E1 S1 B P m' q = storage.Map.get H E S H1 E1 S1 B P m q := by
  sorry

private theorem map_get_local (hB : ∀ x, B.borrow x = Result.ok (f x)) (hE1 : LawfulEq E1)
    {m : storage.Map K V} {k : K} {v : V}
    (hl : m.«local».contents.entries.find? (fun p => decide (f p.1 = f k)) = some (k, v)) :
    storage.Map.get H E S H1 E1 S1 B P m (f k) = Result.ok (some v) := by
  unfold storage.Map.get
  rw [hashmap_get _ E H hB H1 hE1, hl, bind_ok]
  rfl

/-- A lookup after `Map::insert` returns the inserted value at its key and the earlier lookup
elsewhere. -/
theorem map_get_insert [DecidableEq K] (C : core.clone.Clone K) (hE : LawfulEq E) (hB : ∀ x, B.borrow x = Result.ok (f x))
    (hE1 : LawfulEq E1) {m m' : storage.Map K V} {k : K} {v : V}
    (h : storage.Map.insert H E S C P m k v = Result.ok m') (q : Q) :
    storage.Map.get H E S H1 E1 S1 B P m' q =
      if q = f k then Result.ok (some v) else storage.Map.get H E S H1 E1 S1 B P m q := by
  sorry

/-- `Map::entry` at a key it lacks, followed by `VacantEntry::with_key` and `VacantEntry::insert`
(`storage.rs:300-360`): the committed map answers the inserted value at the key and the earlier lookup
everywhere else, and the key the entry reports is the key looked up. -/
theorem map_get_entry_vacant [DecidableEq K] (C : core.clone.Clone K) (CV : core.clone.Clone V)
    (hC : ∀ x, C.clone x = Result.ok x) (hE : LawfulEq E) (hB : ∀ x, B.borrow x = Result.ok (f x)) (hE1 : LawfulEq E1)
    {m : storage.Map K V} {k kk : K} {v : V} {ve ve1 ve2 : storage.VacantEntry K V}
    {back : storage.Entry K V → storage.Map K V} {wkb : storage.VacantEntry K V → storage.VacantEntry K V}
    (he : storage.Map.entry H E S C CV P m k = Result.ok (.Vacant ve, back))
    (hwk : storage.VacantEntry.with_key H E S C ve = Result.ok ((kk, ve1), wkb))
    (hins : storage.VacantEntry.insert H E S C P ve1 v = Result.ok ve2) :
    kk = k ∧ ∀ q, storage.Map.get H E S H1 E1 S1 B P (back (.Vacant (wkb ve2))) q =
      if q = f k then Result.ok (some v) else storage.Map.get H E S H1 E1 S1 B P m q := by
  sorry

/-- `Map::entry` at a key it holds: committing the entry back leaves every lookup as it was. -/
theorem map_get_entry_occupied [DecidableEq K] (C : core.clone.Clone K) (CV : core.clone.Clone V)
    (hE : LawfulEq E) (hB : ∀ x, B.borrow x = Result.ok (f x)) (hE1 : LawfulEq E1)
    {m : storage.Map K V} {k : K} {t : V} {back : storage.Entry K V → storage.Map K V}
    (he : storage.Map.entry H E S C CV P m k = Result.ok (.Occupied t, back)) (e : storage.Entry K V) (q : Q) :
    storage.Map.get H E S H1 E1 S1 B P (back e) q = storage.Map.get H E S H1 E1 S1 B P m q := by
  sorry

/-- `Map::entry` reports a vacant entry only at a key the map does not hold. -/
theorem map_get_entry_vacant_none [DecidableEq K] (C : core.clone.Clone K) (CV : core.clone.Clone V) (hE : LawfulEq E)
    {m : storage.Map K V} {k : K} {ve : storage.VacantEntry K V} {back : storage.Entry K V → storage.Map K V}
    (he : storage.Map.entry H E S C CV P m k = Result.ok (.Vacant ve, back)) :
    storage.Map.get H E S H E S (core.borrow.Borrow.Blanket K) P m k = Result.ok none := by
  sorry

/-- `VacantEntry::with_key` on the entry `Map::entry` returns at a key reports that key. -/
theorem map_entry_with_key (C : core.clone.Clone K) (CV : core.clone.Clone V)
    (hC : ∀ x, C.clone x = Result.ok x)
    {m : storage.Map K V} {k kk : K} {ve ve1 : storage.VacantEntry K V}
    {back : storage.Entry K V → storage.Map K V} {wkb : storage.VacantEntry K V → storage.VacantEntry K V}
    (he : storage.Map.entry H E S C CV P m k = Result.ok (.Vacant ve, back))
    (hwk : storage.VacantEntry.with_key H E S C ve = Result.ok ((kk, ve1), wkb)) : kk = k := by
  sorry

/-- `Map::insert_if_absent` (`storage.rs`): when it inserts, the key was absent and a lookup returns the
inserted value at the key and the earlier lookup elsewhere; when it does not, the map is unchanged and
already holds the key. -/
theorem map_get_insert_if_absent [DecidableEq K] (C : core.clone.Clone K) (hE : LawfulEq E)
    (hB : ∀ x, B.borrow x = Result.ok (f x)) (hE1 : LawfulEq E1) {m m' : storage.Map K V} {k : K} {v : V}
    {b : Bool} (h : storage.Map.insert_if_absent H E S C P m k v = Result.ok (b, m')) :
    (b = true → storage.Map.get H E S H E S (core.borrow.Borrow.Blanket K) P m k = Result.ok none ∧
      ∀ q : Q, storage.Map.get H E S H1 E1 S1 B P m' q =
        if q = f k then Result.ok (some v) else storage.Map.get H E S H1 E1 S1 B P m q) ∧
    (b = false → m' = m ∧
      ∃ w, storage.Map.get H E S H E S (core.borrow.Borrow.Blanket K) P m k = Result.ok (some w)) := by
  sorry

/-- `Map::entry` reports an occupied entry with the value the map holds at the key. -/
theorem map_get_entry_occupied_val [DecidableEq K] (C : core.clone.Clone K) (CV : core.clone.Clone V)
    (hCV : ∀ x, CV.clone x = Result.ok x) (hE : LawfulEq E)
    {m : storage.Map K V} {k : K} {t : V} {back : storage.Entry K V → storage.Map K V}
    (he : storage.Map.entry H E S C CV P m k = Result.ok (.Occupied t, back)) :
    storage.Map.get H E S H E S (core.borrow.Borrow.Blanket K) P m k = Result.ok (some t) := by
  sorry

end

#print axioms map_get_insert
#print axioms map_get_entry_occupied_val
#print axioms map_entry_with_key
#print axioms map_get_entry_vacant_none
#print axioms map_get_entry_occupied
#print axioms map_get_entry_vacant

/-- Membership in a hash set. -/
def SetMem {K S A : Type} (st : std.collections.hash.set.HashSet K S A) (k : K) : Prop :=
  k ∈ st.map.contents.entries.map Prod.fst

theorem withContents_ok {K V S A : Type} {m m' : std.collections.hash.map.HashMap K V S A}
    {c : KernelModel.FiniteMap K V} (h : KernelModel.withContents m c = Result.ok m') : m'.contents = c := by
  unfold KernelModel.withContents at h
  split at h
  · cases Result.ok_injective h; rfl
  · simp at h

theorem put_mem {K V : Type} (m : KernelModel.FiniteMap K V) (k q : K) (v : V) :
    q ∈ (m.put k v).entries.map Prod.fst ↔ q = k ∨ q ∈ m.entries.map Prod.fst := by
  simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase, List.map_cons, List.mem_cons,
    List.mem_map, List.mem_filter]
  constructor
  · rintro (rfl | ⟨p, ⟨hp, _⟩, rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨p, hp, rfl⟩
  · rintro (rfl | ⟨p, hp, rfl⟩)
    · exact .inl rfl
    · by_cases hpk : p.1 = k
      · exact .inl hpk
      · exact .inr ⟨p, ⟨hp, by simpa using hpk⟩, rfl⟩

/-- Inserting into a hash set reports whether the key was absent, and adds it. -/
theorem hashset_insert_mem {K S A Hs : Type} [DecidableEq K] (E : core.cmp.Eq K) (H : core.hash.Hash K)
    (build : core.hash.BuildHasher S Hs) (hE : LawfulEq E)
    {seen seen' : std.collections.hash.set.HashSet K S A} {k : K} {b : Bool}
    (h : std.collections.hash.set.HashSet.insert E H build seen k = Result.ok (b, seen')) :
    (b = true → ¬ SetMem seen k) ∧ (b = false → SetMem seen k) ∧
      ∀ q, SetMem seen' q ↔ q = k ∨ SetMem seen q := by
  unfold std.collections.hash.set.HashSet.insert std.collections.hash.map.HashMap.insert at h
  rw [search_find (B := ⟨fun k => Result.ok k⟩) (f := id) (fun _ => rfl) hE] at h
  have hmem : SetMem seen k ↔
      (List.find? (fun p => decide (id p.1 = k)) seen.map.contents.entries).isSome := by
    simp [SetMem, List.find?_isSome]
  generalize hf : List.find? (fun p => decide (id p.1 = k)) seen.map.contents.entries = fo at h hmem
  obtain ⟨⟨old, m1⟩, hm1, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  simp only [bind_ok] at hm1
  obtain ⟨m2, hw, hm1⟩ := bind_eq_ok hm1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hm1)
  have hc := withContents_ok hw
  cases fo with
  | none =>
    refine ⟨fun _ hk => by simpa using hmem.mp hk, fun hb => by simp at hb, fun q => ?_⟩
    simp only [SetMem, hc]
    exact put_mem _ _ _ _
  | some p =>
    have hp : p.1 = k := by simpa using List.find?_some hf
    refine ⟨fun hb => by simp at hb, fun _ => hmem.mpr rfl, fun q => ?_⟩
    simp only [SetMem, hc, hp]
    exact put_mem _ _ _ _

/-- The name map's `contains_key` on a shared text (`record_new_name`, through the `Arc<str>` key
instances) answers whether `nameGet`'s lookup of that text (through the `str` borrow) finds a name. -/
theorem name_map_contains_key {ev : env.Environment} {q : alloc.sync.Arc Str} {b : Bool}
    (h : storage.Map.contains_key (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
      (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
      (core.borrow.Borrow.Blanket (alloc.sync.Arc Str))
      PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref ev.name_map) q = Result.ok b) :
    ∃ o, nameGet ev q = Result.ok o ∧ b = o.isSome := by
  sorry

end Layered.Check
