import Proof.Levels.Substitution

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Levels

/-- Canonical name handles make numeric and structural parameter membership equivalent. -/
theorem ParamsRead.mem_iff {names ps ks p ln}
    (hinj : NamesInjective names) (hp : ParamsRead names ps ks) (hn : NameReads names p ln) :
    p ∈ ps ↔ ConLeche.Name.ofLeanName ln ∈ ks := by
  constructor
  · intro h; exact hp.mem h hn
  · intro h
    obtain ⟨q, hq, nq, hnq, heq⟩ := forall₂_mem_right hp h
    have he := hinj q p nq ln hnq hn heq.symm
    exact he ▸ hq

/-- The returning scope test is complete for well-formed level arenas and canonical structural names. -/
theorem allowed_complete {names source i u ps ks answer}
    (hinj : NamesInjective names) (hw : LevelArenaWF names source)
    (hr : LevelReads names source i u) (hp : ParamsRead names ps.val ks)
    (h : verified_level_scope.allowed source i ps = ok answer) :
    answer = true ↔ u.allParamsDefined ks = true := by
  induction hr generalizing answer with
  | zero hi =>
    rw [verified_level_scope.allowed.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have he := arena_try_get ho hw.storage
    simp only [U32.cast_Usize_val_eq, hi] at he
    rw [← he] at h
    simp only [bind_ok] at h
    cases Result.ok_injective h
    simp [ConLeche.Level.allParamsDefined]
  | param hi hn =>
    rw [verified_level_scope.allowed.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have he := arena_try_get ho hw.storage
    simp only [U32.cast_Usize_val_eq, hi] at he
    rw [← he] at h
    simp only [contains_spec, bind_ok] at h
    have heq := Result.ok_injective h
    rw [← heq]
    simpa [ConLeche.Level.allParamsDefined] using hp.mem_iff hinj hn
  | @succ index child u hi _ ih =>
    have hc : child < index := by simpa [Earlier] using hw.earlier index.val _ hi
    rw [verified_level_scope.allowed.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have he := arena_try_get ho hw.storage
    simp only [U32.cast_Usize_val_eq, hi] at he
    rw [← he] at h
    simp only [ite_eq_left hc, Aeneas.Std.bind_assoc, bind_ok] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    have heq := Result.ok_injective h
    subst answer
    exact ih hb
  | @max index left right u v hi _ _ ihu ihv | @imax index left right u v hi _ _ ihu ihv =>
    have hc : left < index ∧ right < index := by simpa [Earlier] using hw.earlier index.val _ hi
    rw [verified_level_scope.allowed.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have he := arena_try_get ho hw.storage
    simp only [U32.cast_Usize_val_eq, hi] at he
    rw [← he] at h
    simp only [bind_ok] at h
    change (if left < index then if right < index then
      (do let b ← verified_level_scope.allowed source left ps
          if b then verified_level_scope.allowed source right ps else ok false)
      else ok false else ok false) = ok answer at h
    rw [ite_eq_left hc.1, ite_eq_left hc.2] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    have hleft := ihu hb
    cases b
    · cases Result.ok_injective h
      simp only [ConLeche.Level.allParamsDefined, Bool.and_eq_true]
      simp_all
    · simp only [↓reduceIte] at h
      have hright := ihv h
      simp only [ConLeche.Level.allParamsDefined, Bool.and_eq_true]
      simp_all

end Kernel.Proof.Levels
