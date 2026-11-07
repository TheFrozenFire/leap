import TheAlgorithms.Models
import Lib.Search

namespace TheAlgorithms

open JS.Number Lib

/-- The loop either finds the first match in its suffix or returns its initial result at the end. -/
theorem linearSearchLoop_spec (xs : Array JS.Number) (target result : JS.Number) (i : Nat)
    (hi : i ≤ xs.size) :
    (∃ j, i ≤ j ∧ j < xs.size ∧ linearSearchLoop xs target result i = (ofNat j, j) ∧
      Matches xs target j ∧ ∀ k, i ≤ k → k < j → ¬ Matches xs target k) ∨
    (linearSearchLoop xs target result i = (result, xs.size) ∧
      ∀ k, i ≤ k → ¬ Matches xs target k) := by
  fun_induction linearSearchLoop xs target result i with
  | case1 i h hm =>
    exact Or.inl ⟨i, Nat.le_refl _, h, rfl, ⟨h, hm⟩, fun k hk hki => by omega⟩
  | case2 i h hm ih =>
    have hn : ¬ Matches xs target i := by rintro ⟨_, he⟩; exact hm he
    rcases ih (by omega) with ⟨j, hij, hj, he, hmatch, hfirst⟩ | ⟨he, hnone⟩
    · left
      refine ⟨j, by omega, hj, he, hmatch, fun k hk hkj => ?_⟩
      by_cases hki : k = i
      · subst k; exact hn
      · exact hfirst k (by omega) hkj
    · right
      refine ⟨he, fun k hk => ?_⟩
      by_cases hki : k = i
      · subst k; exact hn
      · exact hnone k (by omega)
  | case3 i h =>
    have he : i = xs.size := by omega
    right
    refine ⟨by simp [he], ?_⟩
    rintro k hk ⟨hb, _⟩
    omega

/-- Linear search returns the first JavaScript-equal element, or exactly -1 when none exists. -/
theorem linearSearch_correct (xs : Array JS.Number) (target : JS.Number) :
    (∃ i, FirstMatch xs target i ∧ linearSearch xs target = ofNat i) ∨
    (linearSearch xs target = ofInt (-1) ∧ ∀ i, ¬ Matches xs target i) := by
  obtain h | h := linearSearchLoop_spec xs target (ofInt (-1)) 0 (Nat.zero_le _)
  · obtain ⟨i, _, _, he, hm, hf⟩ := h
    exact Or.inl ⟨i, ⟨hm, fun j hj => hf j (Nat.zero_le _) hj⟩, by
      simp only [linearSearch, zero_sub_one, he]⟩
  · exact Or.inr ⟨by simp only [linearSearch, zero_sub_one, h.1],
      fun i => h.2 i (Nat.zero_le _)⟩

/-- On JavaScript-sized arrays, -1 is returned exactly when there is no matching element. -/
theorem linearSearch_notFound_iff {xs : Array JS.Number} (hs : xs.size ≤ 2^32 - 1)
    (target : JS.Number) :
    linearSearch xs target = ofInt (-1) ↔ ∀ i, ¬ Matches xs target i := by
  rcases linearSearch_correct xs target with ⟨i, hm, he⟩ | ⟨he, hn⟩
  · have hi := hm.1.choose
    have hne := ofNat_ne_neg_one (i := i) (by omega)
    constructor
    · intro hn; exact False.elim (hne (he.symm.trans hn))
    · intro hn; exact False.elim (hn i hm.1)
  · simp [he, hn]

/-- A successful return identifies exactly the first occurrence, including duplicate inputs. -/
theorem linearSearch_index_iff {xs : Array JS.Number} (hs : xs.size ≤ 2^32 - 1)
    (target : JS.Number) {i : Nat} (hi : i < xs.size) :
    linearSearch xs target = ofNat i ↔ FirstMatch xs target i := by
  rcases linearSearch_correct xs target with ⟨j, hj, he⟩ | ⟨he, hn⟩
  · constructor
    · intro h
      have hjb := hj.1.choose
      have hij : j = i := (ofNat_inj (by omega) (by omega)).mp (he.symm.trans h)
      simpa [hij] using hj
    · intro h
      rw [he, firstMatch_unique hj h]
  · have hne := ofNat_ne_neg_one (i := i) (by omega)
    constructor
    · intro h; exact False.elim (hne (h.symm.trans he))
    · intro h; exact False.elim (hn i h.1)

end TheAlgorithms
