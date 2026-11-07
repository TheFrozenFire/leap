import Proof.Levels.Invariant

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Levels

/-- The exact hash-map lookup used for cached universe equality. -/
noncomputable def lookupLevelEq
    (cache : std.collections.hash.map.HashMap (U32 × U32) Bool
      rustc_hash.FxBuildHasher alloc.alloc.Global) (key : U32 × U32) : Result (Option Bool) :=
  std.collections.hash.map.HashMap.get
    (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
    (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
    (core.borrow.Borrow.Blanket (U32 × U32))
    (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
    (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32) cache key

private theorem pair_eq (a b : U32 × U32) :
    Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU32 core.cmp.PartialEqU32 a b =
      ok (decide (a = b)) := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  simp [Pair.Insts.CoreCmpPartialEqPair.eq, core.cmp.impls.PartialEqU32.eq]
  split <;> simp_all

private theorem search_pair {α : Type} (xs : List ((U32 × U32) × α))
    (key : U32 × U32) (entry : (U32 × U32) × α)
    (h : Model.FiniteMap.search (core.borrow.Borrow.Blanket (U32 × U32))
      (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32) key xs = ok (some entry)) :
    entry ∈ xs ∧ entry.1 = key := by
  induction xs with
  | nil => simp [Model.FiniteMap.search] at h
  | cons x xs ih =>
    simp only [Model.FiniteMap.search, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow, bind_ok, pair_eq] at h
    split at h
    · next heq =>
      cases Option.some.inj (Result.ok_injective h)
      exact ⟨List.mem_cons_self, by simpa using heq⟩
    · obtain ⟨hmem, heq⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hmem, heq⟩

/-- Successful map lookup exposes the stored equality verdict with the requested key. -/
theorem lookupLevelEq_entry {cache key answer}
    (h : lookupLevelEq cache key = ok (some answer)) :
    (key, answer) ∈ cache.contents.entries := by
  unfold lookupLevelEq std.collections.hash.map.HashMap.get at h
  obtain ⟨found, hf, h⟩ := bind_eq_ok h
  cases found with
  | none => simp at h
  | some entry =>
    obtain ⟨hm, hk⟩ := search_pair cache.contents.entries key entry hf
    have hv : entry.2 = answer := Option.some.inj (Result.ok_injective h)
    simpa only [← hk, ← hv, Prod.mk.eta] using hm

/-- Every true cached answer is valid at every natural valuation of its frozen level readings. -/
theorem cached_level_eq_sound {names source cache key u v}
    (hw : LevelEqCacheWF names source cache)
    (hu : LevelReads names source key.1 u) (hv : LevelReads names source key.2 v)
    (h : lookupLevelEq cache key = ok (some true)) :
    ∀ φ, ConLeche.Level.eval φ u = ConLeche.Level.eval φ v :=
  hw.sound (lookupLevelEq_entry h) hu hv

/-- A false cache entry with a universally zero operand has an explicit semantic countervaluation. -/
theorem cached_level_eq_zero_false {names source cache key u v}
    (hw : LevelEqCacheWF names source cache)
    (hu : LevelReads names source key.1 u) (hv : LevelReads names source key.2 v)
    (hz : ConLeche.Level.eval (fun _ => 1) u = 0 ∨ ConLeche.Level.eval (fun _ => 1) v = 0)
    (h : lookupLevelEq cache key = ok (some false)) :
    ∃ φ, ConLeche.Level.eval φ u ≠ ConLeche.Level.eval φ v := by
  refine ⟨fun _ => 1, ?_⟩
  intro he
  have hzu : ConLeche.Level.eval (fun _ => 1) u = 0 := by rcases hz with hz | hz <;> omega
  have hzv : ConLeche.Level.eval (fun _ => 1) v = 0 := by omega
  have ht := hw.zero_complete (lookupLevelEq_entry h) hu hv hzu hzv
  contradiction

/-- The exact insertion used by the engine's universe-comparison cache. -/
noncomputable def insertLevelEq
    (cache : std.collections.hash.map.HashMap (U32 × U32) Bool
      rustc_hash.FxBuildHasher alloc.alloc.Global) (key : U32 × U32) (answer : Bool) :=
  std.collections.hash.map.HashMap.insert
    (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
    (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher cache key answer

private theorem with_contents {m : std.collections.hash.map.HashMap K V S A}
    {c : Model.FiniteMap K V} {m'} (h : Model.withContents m c = ok m') : m'.contents = c := by
  unfold Model.withContents at h
  split at h
  · cases Result.ok_injective h; rfl
  · split at h
    · cases Result.ok_injective h; rfl
    · simp at h

/-- Cache insertion replaces exactly its requested key and preserves every other entry. -/
theorem insertLevelEq_contents {cache key answer old cache'}
    (h : insertLevelEq cache key answer = ok (old, cache')) :
    cache'.contents = cache.contents.put key answer := by
  unfold insertLevelEq std.collections.hash.map.HashMap.insert at h
  obtain ⟨found, hf, h⟩ := bind_eq_ok h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hc := with_contents hm
  cases found with
  | none => exact hc
  | some entry =>
    have he := (search_pair _ key entry hf).2
    simpa only [he] using hc

/-- Inserting an answer with equality soundness and zero completeness preserves the cache invariant. -/
theorem insertLevelEq_wf {names source cache key answer old cache' u v}
    (hw : LevelEqCacheWF names source cache)
    (hu : LevelReads names source key.1 u) (hv : LevelReads names source key.2 v)
    (he : answer = true → ∀ φ, ConLeche.Level.eval φ u = ConLeche.Level.eval φ v)
    (hz : ConLeche.Level.eval (fun _ => 1) u = 0 →
      ConLeche.Level.eval (fun _ => 1) v = 0 → answer = true)
    (h : insertLevelEq cache key answer = ok (old, cache')) :
    LevelEqCacheWF names source cache' := by
  intro k bit hk
  rw [insertLevelEq_contents h] at hk
  simp only [Model.FiniteMap.put, Model.FiniteMap.erase, List.mem_cons, List.mem_filter] at hk
  rcases hk with hk | ⟨hk, _⟩
  · obtain ⟨rfl, ha⟩ := Prod.mk.inj hk
    subst bit
    exact ⟨u, v, hu, hv, he, hz⟩
  · exact hw k bit hk

end Kernel.Proof.Levels
