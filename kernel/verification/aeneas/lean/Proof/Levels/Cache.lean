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

/-- Successful map lookup exposes a true stored equality entry with the requested key. -/
theorem lookupLevelEq_entry {cache key}
    (h : lookupLevelEq cache key = ok (some true)) :
    (key, true) ∈ cache.contents.entries := by
  unfold lookupLevelEq std.collections.hash.map.HashMap.get at h
  obtain ⟨found, hf, h⟩ := bind_eq_ok h
  cases found with
  | none => simp at h
  | some entry =>
    obtain ⟨hm, hk⟩ := search_pair cache.contents.entries key entry hf
    have hv : entry.2 = true := Option.some.inj (Result.ok_injective h)
    simpa only [← hk, ← hv, Prod.mk.eta] using hm

/-- Every true cached answer is valid at every natural valuation of its frozen level readings. -/
theorem cached_level_eq_sound {names source cache key u v}
    (hw : LevelEqCacheWF names source cache)
    (hu : LevelReads names source key.1 u) (hv : LevelReads names source key.2 v)
    (h : lookupLevelEq cache key = ok (some true)) :
    ∀ φ, ConLeche.Level.eval φ u = ConLeche.Level.eval φ v :=
  hw.sound (lookupLevelEq_entry h) hu hv

end Kernel.Proof.Levels
