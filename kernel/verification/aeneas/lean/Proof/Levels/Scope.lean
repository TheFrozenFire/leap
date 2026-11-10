import Proof.Levels.Invariant

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Levels

/-- The structural names of a declaration's universe parameter handles. -/
def ParamsRead (names : verified_arena.Arena env.NameKey) (ps : List U32)
    (ns : List ConLeche.Name) : Prop :=
  List.Forall₂ (fun p n => ∃ ln, NameReads names p ln ∧ n = ConLeche.Name.ofLeanName ln) ps ns

private theorem contains_list (xs : List U32) (p : U32) :
    List.anyM (core.cmp.PartialEqU32.eq p) xs = ok (decide (p ∈ xs)) := by
  induction xs with
  | nil => simp [List.anyM, Pure.pure]
  | cons x xs ih =>
    simp [List.anyM, core.cmp.impls.PartialEqU32.eq, Pure.pure]
    split <;> simp_all

@[simp] theorem contains_spec (ps : Slice U32) (p : U32) :
    core.slice.Slice.contains core.cmp.PartialEqU32 ps p = ok (decide (p ∈ ps.val)) :=
  contains_list ps.val p

theorem ParamsRead.mem {names ps ns p ln}
    (h : ParamsRead names ps ns) (hp : p ∈ ps) (hn : NameReads names p ln) :
    ConLeche.Name.ofLeanName ln ∈ ns := by
  induction h with
  | nil => simp at hp
  | @cons p' n ps ns h hs ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · obtain ⟨ln', hn', rfl⟩ := h
      rw [hn.functional hn']
      simp
    · exact List.mem_cons_of_mem _ (ih hp)

/-- Every parameter accepted by the generated scope check belongs to the declaration's structural parameter list. -/
theorem allowed_sound {names source i u ps ns}
    (hw : ArenaWF source) (hr : LevelReads names source i u) (hp : ParamsRead names ps.val ns)
    (h : verified_level_scope.allowed source i ps = ok true) :
    u.allParamsDefined ns = true := by
  induction hr with
  | zero _ => rfl
  | param hi hn =>
    rw [verified_level_scope.allowed.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have he := arena_try_get ho hw
    simp only [U32.cast_Usize_val_eq, hi] at he
    rw [← he] at h
    simp only [contains_spec, bind_ok] at h
    have hmem := of_decide_eq_true (Result.ok_injective h)
    simpa [ConLeche.Level.allParamsDefined] using hp.mem hmem hn
  | succ hi _ ih =>
    rw [verified_level_scope.allowed.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have he := arena_try_get ho hw
    simp only [U32.cast_Usize_val_eq, hi] at he
    rw [← he] at h
    try dsimp at h
    split at h
    · simp only [bind_ok, Aeneas.Std.bind_assoc] at h
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      have heq := Result.ok_injective h
      subst b
      exact ih hb
    · simp at h
  | @max index left right U V hi _ _ ih₁ ih₂ | @imax index left right U V hi _ _ ih₁ ih₂ =>
    rw [verified_level_scope.allowed.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have he := arena_try_get ho hw
    simp only [U32.cast_Usize_val_eq, hi] at he
    rw [← he] at h
    simp only [bind_ok] at h
    change (if left < index then if right < index then
      (do let b ← verified_level_scope.allowed source left ps
          if b then verified_level_scope.allowed source right ps else ok false)
      else ok false else ok false) = ok true at h
    split at h <;> try { simp at h }
    split at h <;> try { simp at h }
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases b
    · simp at h
    · simp only [↓reduceIte] at h
      simp only [ConLeche.Level.allParamsDefined, Bool.and_eq_true]
      exact ⟨ih₁ hb, ih₂ h⟩

/-- Scope validation makes evaluation independent of assignments outside the declared universe parameters. -/
theorem allowed_eval_ext {names source i u ps ns φ ψ}
    (hw : ArenaWF source) (hr : LevelReads names source i u) (hp : ParamsRead names ps.val ns)
    (h : verified_level_scope.allowed source i ps = ok true)
    (hφ : ∀ n ∈ ns, φ n = ψ n) :
    ConLeche.Level.eval φ u = ConLeche.Level.eval ψ u :=
  ConLeche.Level.eval_ext (allowed_sound hw hr hp h) hφ

end Kernel.Proof.Levels
