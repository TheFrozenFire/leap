import Proof.Levels.EntryPoints

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Levels

set_option backward.isDefEq.respectTransparency false

private def zeroPoly : alloc.vec.Vec Mono := alloc.vec.Vec.from [(none, (UScalar.zero : U32))] (by simp; scalar_tac)

private theorem find_zero :
    verified_universe.find_key_loop (alloc.vec.Vec.deref zeroPoly) none (UScalar.zero : Usize) =
      ok (some (UScalar.zero : Usize)) := by
  rw [verified_universe.find_key_loop.eq_def]
  simp [zeroPoly, alloc.vec.Vec.val, alloc.vec.Vec.from, alloc.vec.Vec.deref,
    Slice.len, Slice.index_usize, core.option.Option.Insts.CoreCmpPartialEqOption.eq, uncurry]

private theorem insert_zero :
    verified_universe.insert zeroPoly (none, (UScalar.zero : U32)) = ok (some (), zeroPoly) := by
  simp only [verified_universe.insert, verified_universe.find_key, uncurry]
  rw [find_zero]
  simp only [bind_ok, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize,
    alloc.vec.Vec.getElem?_Nat_eq]
  simp [zeroPoly, alloc.vec.Vec.val, alloc.vec.Vec.from, uncurry]

private theorem add_one : (UScalar.zero : Usize) + (UScalar.one : Usize) = ok (UScalar.one : Usize) := by
  have hs := Usize.add_spec (x := UScalar.zero) (y := UScalar.one) (by scalar_tac)
  cases h : (UScalar.zero : Usize) + (UScalar.one : Usize) with
  | ret z =>
    rw [h, WP.spec_ok] at hs
    have he : z = (UScalar.one : Usize) := by scalar_tac
    exact congrArg ok he
  | vis e k => simp [h, WP.spec_vis] at hs
  | div => simp [h, WP.spec_div] at hs

private theorem merge_zero :
    verified_universe.merge zeroPoly (alloc.vec.Vec.deref zeroPoly) =
      ok (some (), zeroPoly) := by
  unfold verified_universe.merge
  rw [verified_universe.merge_loop.eq_def]
  simp only [zeroPoly, alloc.vec.Vec.val, alloc.vec.Vec.from, alloc.vec.Vec.deref,
    Slice.len, Slice.from_val, UScalar.lt_equiv, Usize.ofNatCore_val_eq,
    Slice.index_usize, Slice.getElem?_Usize_eq]
  simp only [show ((UScalar.zero : Usize)).val = 0 by rfl, List.length_singleton,
    Nat.zero_lt_succ, ↓reduceIte, List.getElem?_cons_zero, bind_ok]
  change (do
    let (o, lhs) ← verified_universe.insert zeroPoly (none, (UScalar.zero : U32))
    match o with
    | some _ => do
      let index ← (UScalar.zero : Usize) + (UScalar.one : Usize)
      verified_universe.merge_loop (alloc.vec.Vec.deref zeroPoly) lhs index
    | none => ok (none, lhs)) = _
  rw [insert_zero]
  simp only [bind_tc_ok, add_one]
  rw [verified_universe.merge_loop.eq_def]
  simp [zeroPoly, alloc.vec.Vec.val, alloc.vec.Vec.from, alloc.vec.Vec.deref, Slice.len]

private theorem classify_zero :
    verified_universe.classify (alloc.vec.Vec.deref zeroPoly) = ok .Zero := by
  unfold verified_universe.classify
  rw [verified_universe.classify_loop.eq_def]
  simp only [zeroPoly, alloc.vec.Vec.val, alloc.vec.Vec.from, alloc.vec.Vec.deref,
    Slice.len, Slice.from_val, UScalar.lt_equiv, Usize.ofNatCore_val_eq,
    Slice.index_usize, Slice.getElem?_Usize_eq]
  simp only [show ((UScalar.zero : Usize)).val = 0 by rfl, List.length_singleton,
    Nat.zero_lt_succ, ↓reduceIte, List.getElem?_cons_zero, bind_ok, uncurry]
  simp only [core.option.Option.is_some, Option.isSome, Bool.false_eq_true,
    ↓reduceIte, lt_self_iff_false, bind_ok, add_one]
  rw [verified_universe.classify_loop.eq_def]
  simp [Slice.len]

/-- A level vanishes at every natural valuation exactly when it vanishes with every parameter set to one. -/
theorem eval_one_zero_iff (u : ConLeche.Level) :
    ConLeche.Level.eval (fun _ => 1) u = 0 ↔ ∀ φ, ConLeche.Level.eval φ u = 0 := by
  constructor
  · intro hz
    induction u with
    | zero => intro φ; rfl
    | param p => simp [ConLeche.Level.eval] at hz
    | succ u ih => simp [ConLeche.Level.eval] at hz
    | max u v ihu ihv =>
      have hzu : ConLeche.Level.eval (fun _ => 1) u = 0 := by
        simp only [ConLeche.Level.eval] at hz; omega
      have hzv : ConLeche.Level.eval (fun _ => 1) v = 0 := by
        simp only [ConLeche.Level.eval] at hz; omega
      intro φ
      simp [ConLeche.Level.eval, ihu hzu φ, ihv hzv φ]
    | imax u v ihu ihv =>
      have hzv : ConLeche.Level.eval (fun _ => 1) v = 0 := by
        simp only [ConLeche.Level.eval] at hz
        split at hz <;> omega
      intro φ
      simp [ConLeche.Level.eval, ihv hzv φ]
  · intro h; exact h _

/-- A universally zero level normalizes to the singleton constant-zero polynomial under every branch assignment. -/
theorem normalize_zero {names source i u} (hw : LevelArenaWF names source)
    (hr : LevelReads names source i u) (hz : ConLeche.Level.eval (fun _ => 1) u = 0)
    {cs out} (h : verified_universe.normalize source i cs = ok out) :
    out = some (.Ok zeroPoly) := by
  induction hr generalizing out with
  | zero hi =>
    rw [verified_universe.normalize.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have he := arena_try_get ho hw.storage
    simp only [U32.cast_Usize_val_eq, hi] at he
    rw [← he] at h
    simpa [zeroPoly, alloc.vec.Vec.from, alloc.slice.Slice.into_vec, Std.Array.to_slice, Std.Array.make] using
      (Result.ok_injective h).symm
  | param hi hn => simp [ConLeche.Level.eval] at hz
  | succ hi hu ih => simp [ConLeche.Level.eval] at hz
  | @max index left right u v hi hu hv ihu ihv =>
    have hc : left < index ∧ right < index := by simpa [Earlier] using hw.earlier index.val _ hi
    have hzu : ConLeche.Level.eval (fun _ => 1) u = 0 := by
      simp only [ConLeche.Level.eval] at hz; omega
    have hzv : ConLeche.Level.eval (fun _ => 1) v = 0 := by
      simp only [ConLeche.Level.eval] at hz; omega
    rw [verified_universe.normalize.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have he := arena_try_get ho hw.storage
    simp only [U32.cast_Usize_val_eq, hi] at he
    rw [← he] at h
    simp only [show ¬ left ≥ index by scalar_tac,
      show ¬ right ≥ index by scalar_tac, ↓reduceIte] at h
    obtain ⟨lhs, hl, h⟩ := bind_eq_ok h
    rw [ihu hzu hl] at h
    obtain ⟨rhs, hh, h⟩ := bind_eq_ok h
    rw [ihv hzv hh] at h
    simp only [bind_ok, merge_zero] at h
    exact (Result.ok_injective h).symm
  | @imax index left right u v hi hu hv ihu ihv =>
    have hc : left < index ∧ right < index := by simpa [Earlier] using hw.earlier index.val _ hi
    have hzv : ConLeche.Level.eval (fun _ => 1) v = 0 := by
      simp only [ConLeche.Level.eval] at hz
      split at hz <;> omega
    rw [verified_universe.normalize.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have he := arena_try_get ho hw.storage
    simp only [U32.cast_Usize_val_eq, hi] at he
    rw [← he] at h
    simp only [show ¬ left ≥ index by scalar_tac,
      show ¬ right ≥ index by scalar_tac, ↓reduceIte] at h
    obtain ⟨rhs, hh, h⟩ := bind_eq_ok h
    rw [ihv hzv hh] at h
    simp only [bind_ok, classify_zero] at h
    simpa [zeroPoly, alloc.vec.Vec.from, alloc.slice.Slice.into_vec, Std.Array.to_slice, Std.Array.make] using
      (Result.ok_injective h).symm

/-- Comparing two universally zero levels cannot return false, in either direction. -/
theorem compare_zero_complete {names source a b u v cs answer}
    (hw : LevelArenaWF names source)
    (hu : LevelReads names source a u) (hv : LevelReads names source b v)
    (hzu : ConLeche.Level.eval (fun _ => 1) u = 0)
    (hzv : ConLeche.Level.eval (fun _ => 1) v = 0)
    (h : verified_universe.compare source a b cs = ok answer) : answer = true := by
  rw [verified_universe.compare.eq_def] at h
  split at h
  · exact (Result.ok_injective h).symm
  · obtain ⟨lhs, hl, h⟩ := bind_eq_ok h
    rw [normalize_zero hw hu hzu hl] at h
    obtain ⟨rhs, hr, h⟩ := bind_eq_ok h
    rw [normalize_zero hw hv hzv hr] at h
    simp only [Aeneas.Std.bind_assoc, bind_ok] at h
    obtain ⟨result, hp, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact (polynomial_le_complete (by simp [zeroPoly]) hp).mpr (fun _ => Nat.le_refl _)

/-- The public equality test is complete whenever both levels are universally zero. -/
theorem equivalent_zero_complete {names source a b u v answer}
    (hw : LevelArenaWF names source)
    (hu : LevelReads names source a u) (hv : LevelReads names source b v)
    (hzu : ConLeche.Level.eval (fun _ => 1) u = 0)
    (hzv : ConLeche.Level.eval (fun _ => 1) v = 0)
    (h : verified_universe.equivalent source a b = ok answer) : answer = true := by
  unfold verified_universe.equivalent at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  have ht := compare_zero_complete hw hu hv hzu hzv hr
  subst r
  exact compare_zero_complete hw hv hu hzv hzu h

/-- Equality with any readable zero decides universal zero under con-leche's natural semantics. -/
theorem level_eq_zero_complete {names self a b u answer}
    (hw : UniversesWF names self)
    (hu : LevelReads names self.levels a u) (hz : LevelReads names self.levels b .zero)
    (h : term.Universes.level_eq self a b = ok answer) :
    answer = true ↔ ∀ φ, ConLeche.Level.eval φ u = 0 := by
  constructor
  · intro ht; subst answer
    exact level_eq_sound hw hu hz h
  · intro hsem
    exact equivalent_zero_complete hw hu hz (hsem _) rfl h

/-- The terms wrapper used by inductive checks has the same complete zero verdict. -/
theorem terms_level_eq_zero_complete {names self a u answer}
    (hw : UniversesWF names self.u)
    (hu : LevelReads names self.u.levels a u)
    (h : universe.Terms.level_eq self a 0#u32 = ok answer) :
    answer = true ↔ ∀ φ, ConLeche.Level.eval φ u = 0 :=
  level_eq_zero_complete hw hu hw.zero_reads h

/-- Every occupied arena level has a complete equality-to-canonical-zero test. -/
theorem arena_level_eq_zero_complete {names self a node answer}
    (hw : UniversesWF names self) (ha : (arenaData self.levels)[a.val]? = some node)
    (h : term.Universes.level_eq self a 0#u32 = ok answer) :
    ∃ u, LevelReads names self.levels a u ∧
      (answer = true ↔ ∀ φ, ConLeche.Level.eval φ u = 0) := by
  obtain ⟨u, hu⟩ := hw.reads a node ha
  exact ⟨u, hu, level_eq_zero_complete hw hu hw.zero_reads h⟩

end Kernel.Proof.Levels
