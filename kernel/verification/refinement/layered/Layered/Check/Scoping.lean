import Layered.Check.Independent

/-!
# Scoping of Raw Terms

A raw term is closed when it mentions no free local. Closing a local removes it; binding a list of
locals leaves the locals of a binder's domain outside the binders before it, and the locals of the body
outside all binders.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Terms

namespace Layered.Check

theorem freeBound_eq_zero_iff {t : RawTerm} : t.freeBound = 0 ↔ ∀ i, ¬ FreeIn i t := by
  constructor
  · intro h i hi
    have := freeIn_lt hi
    omega
  · intro h
    induction t with
    | free v => exact absurd rfl (h v)
    | app f a ihf iha | lam f a ihf iha | pi f a ihf iha =>
      simp only [RawTerm.freeBound]
      rw [ihf (fun i hi => h i (.inl hi)), iha (fun i hi => h i (.inr hi))]
      rfl
    | letE t v b iht ihv ihb =>
      simp only [RawTerm.freeBound]
      rw [iht (fun i hi => h i (.inl hi)), ihv (fun i hi => h i (.inr (.inl hi))),
        ihb (fun i hi => h i (.inr (.inr hi)))]
      rfl
    | proj n k s ihs =>
      simp only [RawTerm.freeBound]
      exact ihs (fun i hi => h i hi)
    | _ => rfl

theorem freeIn_close {i v : U32} : ∀ {t : RawTerm} {d : Nat}, FreeIn i (t.close v d) → FreeIn i t ∧ i ≠ v
  | .free w, d, h => by
    simp only [RawTerm.close] at h
    split at h
    · exact absurd h (by simp [FreeIn])
    · rename_i hw
      simp only [FreeIn] at h
      subst h
      exact ⟨rfl, hw⟩
  | .app f a, d, h | .lam f a, d, h | .pi f a, d, h => by
    simp only [RawTerm.close, FreeIn] at h
    rcases h with h | h
    · obtain ⟨h1, h2⟩ := freeIn_close h; exact ⟨.inl h1, h2⟩
    · obtain ⟨h1, h2⟩ := freeIn_close h; exact ⟨.inr h1, h2⟩
  | .letE t x b, d, h => by
    simp only [RawTerm.close, FreeIn] at h
    rcases h with h | h | h
    · obtain ⟨h1, h2⟩ := freeIn_close h; exact ⟨.inl h1, h2⟩
    · obtain ⟨h1, h2⟩ := freeIn_close h; exact ⟨.inr (.inl h1), h2⟩
    · obtain ⟨h1, h2⟩ := freeIn_close h; exact ⟨.inr (.inr h1), h2⟩
  | .proj n k s, d, h => by
    simp only [RawTerm.close, FreeIn] at h
    obtain ⟨h1, h2⟩ := freeIn_close h
    exact ⟨h1, h2⟩
  | .bound _, _, h | .sort _, _, h | .const _ _, _, h | .natLit _, _, h | .strLit _, _, h => by
    simp [RawTerm.close, FreeIn] at h

theorem freeIn_binderRaw {i : U32} {lam : Bool} {T b : RawTerm} (h : FreeIn i (binderRaw lam T b)) :
    FreeIn i T ∨ FreeIn i b := by
  cases lam <;> simpa [binderRaw, FreeIn] using h

/-- A free local of a bound term is in a binder's domain and none of the binders before it, or in the
body and none of the binders. -/
theorem freeIn_bindRaw {i : U32} {lam : Bool} :
    ∀ {xs : List (U32 × RawTerm)} {b : RawTerm}, FreeIn i (bindRaw lam xs b) →
      (∃ (k : Nat) (hk : k < xs.length), FreeIn i (xs[k]'hk).2 ∧ ∀ (j : Nat) (hj : j < k), (xs[j]'(by omega)).1 ≠ i) ∨
      (FreeIn i b ∧ ∀ p ∈ xs, p.1 ≠ i)
  | [], b, h => .inr ⟨h, by simp⟩
  | p :: ps, b, h => by
    simp only [bindRaw, List.foldr_cons] at h
    rcases freeIn_binderRaw h with h | h
    · exact .inl ⟨0, by simp, h, fun j hj => absurd hj (by omega)⟩
    · obtain ⟨h1, h2⟩ := freeIn_close h
      rcases freeIn_bindRaw (xs := ps) h1 with ⟨k, hk, hf, hb⟩ | ⟨hf, hb⟩
      · refine .inl ⟨k + 1, by simp; omega, by simpa using hf, fun j hj => ?_⟩
        cases j with
        | zero => exact fun e => h2 e.symm
        | succ j => simpa using hb j (by omega)
      · refine .inr ⟨hf, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact fun e => h2 e.symm
        · exact hb q hq

#print axioms freeIn_bindRaw
#print axioms freeBound_eq_zero_iff

end Layered.Check
