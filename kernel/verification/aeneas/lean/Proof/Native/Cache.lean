import Proof.Terms.Memo

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Native

/-- The logical keys in a matcher memo set, independently of hash-table layout. -/
def cacheKeys (s : std.collections.hash.set.HashSet K S A) : List K :=
  s.map.contents.entries.map Prod.fst

private theorem with_contents {m : std.collections.hash.map.HashMap K V S A}
    {c : Kernel.Model.FiniteMap K V} {m'} (h : Kernel.Model.withContents m c = ok m') :
    m'.contents = c := by
  classical
  unfold Kernel.Model.withContents at h
  split at h
  · cases Result.ok_injective h; rfl
  · split at h
    · cases Result.ok_injective h; rfl
    · simp at h

/-- A successful memo insertion identifies fresh keys and preserves every
existing key, without a capacity or allocation-layout premise. -/
theorem cache_insert_keys {eqK : core.cmp.Eq K} {hashK : core.hash.Hash K}
    {build : core.hash.BuildHasher S H} (heq : Kernel.Model.EqSpec eqK)
    {seen : std.collections.hash.set.HashSet K S A} {key fresh seen'}
    (h : std.collections.hash.set.HashSet.insert eqK hashK build seen key = ok (fresh, seen')) :
    (fresh = true ↔ key ∉ cacheKeys seen) ∧
      ∀ p, p ∈ cacheKeys seen' ↔ p = key ∨ p ∈ cacheKeys seen := by
  classical
  unfold std.collections.hash.set.HashSet.insert std.collections.hash.map.HashMap.insert at h
  rw [Kernel.Model.search_identity eqK heq] at h
  simp only [bind_ok, Aeneas.Std.bind_assoc] at h
  let found := seen.map.contents.entries.find? (fun p => decide (p.1 = key))
  have hfound : found = none ↔ key ∉ cacheKeys seen := by
    unfold found
    rw [List.find?_eq_none]
    constructor
    · intro hall hmem
      obtain ⟨x, hx, he⟩ := List.mem_map.mp hmem
      exact hall x hx (by simpa using he)
    · intro hnot x hx he
      apply hnot
      exact List.mem_map.mpr ⟨x, hx, by simpa using he⟩
  have hkey : @std.collections.hash.map.HashMap.insert.match_1 K Unit
      (fun _ => K) found (fun _ => key) (fun p => p.1) = key := by
    cases hf : seen.map.contents.entries.find? (fun p => decide (p.1 = key)) with
    | none => simp only [found, hf]
    | some p =>
      have hk := Kernel.Model.find_key _ _ _ hf
      simpa only [found, hf, std.collections.hash.map.HashMap.insert.match_1] using hk
  unfold found at hkey
  erw [hkey] at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hm' := with_contents hm
  refine ⟨?_, ?_⟩
  · simpa only [Option.isNone_map, Option.isNone_iff_eq_none] using hfound
  · intro p
    simp only [cacheKeys, hm', Kernel.Model.FiniteMap.put, Kernel.Model.FiniteMap.erase,
      List.map_cons, List.mem_cons, List.mem_map, List.mem_filter]
    constructor
    · rintro (he | ⟨⟨k, v⟩, ⟨hmem, _⟩, he⟩)
      · exact Or.inl he
      · exact Or.inr ⟨(k, v), hmem, he⟩
    · rintro (rfl | ⟨⟨k, v⟩, hmem, he⟩)
      · exact Or.inl rfl
      · by_cases hk : k = key
        · exact Or.inl (he.symm.trans hk)
        · exact Or.inr ⟨(k, v), ⟨hmem, by simpa using hk⟩, he⟩

end Kernel.Proof.Native
