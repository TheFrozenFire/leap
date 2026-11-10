import Proof.Levels.Invariant

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Levels

/-- The generated positivity test is sound for the natural valuation, including `imax u 0 = 0`. -/
theorem definitely_positive_sound {names source i u}
    (hw : ArenaWF source) (hr : LevelReads names source i u)
    (h : verified_universe.definitely_positive source i = ok true) :
    ∀ φ, 0 < ConLeche.Level.eval φ u := by
  induction hr with
  | zero hi =>
    rw [verified_universe.definitely_positive.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have hn := arena_try_get ho hw
    simp only [U32.cast_Usize_val_eq, hi] at hn
    rw [← hn] at h
    simp at h
  | param hi _ =>
    rw [verified_universe.definitely_positive.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have hn := arena_try_get ho hw
    simp only [U32.cast_Usize_val_eq, hi] at hn
    rw [← hn] at h
    simp at h
  | succ hi _ _ => intro φ; simp [ConLeche.Level.eval]
  | max hi _ _ ih₁ ih₂ =>
    rw [verified_universe.definitely_positive.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have hn := arena_try_get ho hw
    simp only [U32.cast_Usize_val_eq, hi] at hn
    rw [← hn] at h
    dsimp only at h
    split at h <;> try { simp at h }
    split at h <;> try { simp at h }
    obtain ⟨left, hl, h⟩ := bind_eq_ok h
    cases left
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨right, hh, h⟩ := bind_eq_ok h
      have he := Result.ok_injective h
      subst right
      intro φ
      have := ih₂ hh φ
      simp only [ConLeche.Level.eval]
      omega
    · intro φ
      have := ih₁ hl φ
      simp only [ConLeche.Level.eval]
      omega
  | imax hi _ _ _ ih =>
    rw [verified_universe.definitely_positive.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have hn := arena_try_get ho hw
    simp only [U32.cast_Usize_val_eq, hi] at hn
    rw [← hn] at h
    dsimp only at h
    split at h <;> try { simp at h }
    split at h <;> try { simp at h }
    obtain ⟨r, hh, h⟩ := bind_eq_ok h
    have he : r = true := by cases r <;> simp_all
    subst r
    intro φ
    have hp := ih hh φ
    simp only [ConLeche.Level.eval]
    split <;> omega

theorem positive_sound {names self i u}
    (hw : UniversesWF names self) (hr : LevelReads names self.levels i u)
    (h : term.Universes.positive self i = ok true) :
    ∀ φ, 0 < ConLeche.Level.eval φ u :=
  definitely_positive_sound hw.storage hr h

end Kernel.Proof.Levels
