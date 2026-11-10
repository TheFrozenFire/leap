import Proof.Levels.Store

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Levels

/-- The generated `max` constructor preserves the natural valuation and every existing handle. -/
theorem make_max_spec {names source hints a b u v out}
    (hw : ArenaWF source)
    (hz : LevelReads names source 0#u32 .zero)
    (ha : LevelReads names source a u) (hb : LevelReads names source b v)
    (h : verified_level_store.make_max source hints a b = ok out) :
    ArenaExtends source out.2.1 ∧
      ∀ i, out.1 = some i → EvalReads names out.2.1 i (.max u v) := by
  unfold verified_level_store.make_max at h
  split at h
  · next hzero =>
    subst a
    have hu := ha.functional hz
    subst u
    cases Result.ok_injective h
    refine ⟨.refl _, ?_⟩
    intro i hi
    cases Option.some.inj hi
    exact ⟨v, hb, by simp [ConLeche.Level.eval]⟩
  · split at h
    · next heq =>
      subst b
      have hu := ha.functional hb
      subst v
      cases Result.ok_injective h
      refine ⟨.refl _, ?_⟩
      intro i hi
      cases Option.some.inj hi
      exact ⟨u, ha, by simp [ConLeche.Level.eval]⟩
    · split at h
      · next hzero =>
        subst b
        have hv := hb.functional hz
        subst v
        cases Result.ok_injective h
        refine ⟨.refl _, ?_⟩
        intro i hi
        cases Option.some.inj hi
        exact ⟨u, ha, by simp [ConLeche.Level.eval]⟩
      · have hs := intern_spec hw (.max ha hb) h
        exact ⟨hs.1, fun i hi => .of_reads (hs.2.1 i hi)⟩

/-- The generated `imax` simplifications respect the zero test on the right operand. -/
theorem make_imax_spec {names source hints a b u v out}
    (hw : ArenaWF source)
    (hz : LevelReads names source 0#u32 .zero)
    (ha : LevelReads names source a u) (hb : LevelReads names source b v)
    (h : verified_level_store.make_imax source hints a b = ok out) :
    ArenaExtends source out.2.1 ∧
      ∀ i, out.1 = some i → EvalReads names out.2.1 i (.imax u v) := by
  unfold verified_level_store.make_imax at h
  split at h
  · next hzero =>
    subst b
    have hv := hb.functional hz
    subst v
    cases Result.ok_injective h
    refine ⟨.refl _, ?_⟩
    intro i hi
    cases Option.some.inj hi
    exact ⟨.zero, hz, by simp [ConLeche.Level.eval]⟩
  · split at h
    · next hzero =>
      subst a
      have hu := ha.functional hz
      subst u
      cases Result.ok_injective h
      refine ⟨.refl _, ?_⟩
      intro i hi
      cases Option.some.inj hi
      refine ⟨v, hb, ?_⟩
      intro φ
      simp only [ConLeche.Level.eval]
      split <;> simp_all
    · split at h
      · next heq =>
        subst b
        have hu := ha.functional hb
        subst v
        cases Result.ok_injective h
        refine ⟨.refl _, ?_⟩
        intro i hi
        cases Option.some.inj hi
        refine ⟨u, ha, ?_⟩
        intro φ
        simp only [ConLeche.Level.eval]
        split <;> simp_all
      · obtain ⟨positive, hp, h⟩ := bind_eq_ok h
        cases positive
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          have hs := intern_spec hw (.imax ha hb) h
          exact ⟨hs.1, fun i hi => .of_reads (hs.2.1 i hi)⟩
        · simp only [↓reduceIte] at h
          have hs := make_max_spec hw hz ha hb h
          refine ⟨hs.1, ?_⟩
          intro i hi
          obtain ⟨w, hwRead, he⟩ := hs.2 i hi
          refine ⟨w, hwRead, ?_⟩
          intro φ
          rw [he]
          have := definitely_positive_sound hw hb hp φ
          simp only [ConLeche.Level.eval]
          split <;> omega

/-- A successful general universe constructor has the requested structural reading. -/
theorem level_spec {names self node u i self'}
    (hw : ArenaWF self.levels)
    (hn : NodeReads names self.levels node u)
    (h : term.Universes.level self node = ok (i, self')) :
    ArenaExtends self.levels self'.levels ∧ LevelReads names self'.levels i u := by
  unfold term.Universes.level at h
  obtain ⟨⟨o, source', hints'⟩, hs, h⟩ := bind_eq_ok h
  cases o with
  | none => simp [core.option.Option.expect] at h
  | some j =>
    change (do let x ← Result.ofOption (some j) Error.panic
               ok (x, { levels := source', map := hints' })) = ok (i, self') at h
    simp only [Result.ofOption, bind_ok] at h
    cases Result.ok_injective h
    have hp := intern_spec hw hn hs
    exact ⟨hp.1, hp.2.1 _ rfl⟩

theorem succ_spec {names self a u i self'}
    (hw : ArenaWF self.levels)
    (ha : LevelReads names self.levels a u)
    (h : term.Universes.succ self a = ok (i, self')) :
    ArenaExtends self.levels self'.levels ∧ LevelReads names self'.levels i (.succ u) :=
  level_spec hw (.succ ha) h

/-- Construction preserves the universe store invariant. -/
theorem level_wf {names self node u i self'}
    (hw : UniversesWF names self) (hn : NodeReads names self.levels node u)
    (h : term.Universes.level self node = ok (i, self')) : UniversesWF names self' := by
  unfold term.Universes.level at h
  obtain ⟨⟨o, source', hints'⟩, hs, h⟩ := bind_eq_ok h
  cases o with
  | none => simp [core.option.Option.expect] at h
  | some j =>
    change (do let x ← Result.ofOption (some j) Error.panic
               ok (x, { levels := source', map := hints' })) = ok (i, self') at h
    simp only [Result.ofOption, bind_ok] at h
    cases Result.ok_injective h
    exact intern_wf hw hn hs

theorem make_max_wf {names source hints a b u v out}
    (hw : LevelArenaWF names source)
    (ha : LevelReads names source a u) (hb : LevelReads names source b v)
    (h : verified_level_store.make_max source hints a b = ok out) :
    LevelArenaWF names out.2.1 := by
  unfold verified_level_store.make_max at h
  split at h
  · cases Result.ok_injective h; exact hw
  · split at h
    · cases Result.ok_injective h; exact hw
    · split at h
      · cases Result.ok_injective h; exact hw
      · exact intern_wf hw (.max ha hb) h

theorem make_imax_wf {names source hints a b u v out}
    (hw : LevelArenaWF names source)
    (ha : LevelReads names source a u) (hb : LevelReads names source b v)
    (h : verified_level_store.make_imax source hints a b = ok out) :
    LevelArenaWF names out.2.1 := by
  unfold verified_level_store.make_imax at h
  split at h
  · cases Result.ok_injective h; exact hw
  · split at h
    · cases Result.ok_injective h; exact hw
    · split at h
      · cases Result.ok_injective h; exact hw
      · obtain ⟨p, _, h⟩ := bind_eq_ok h
        cases p
        · exact intern_wf hw (.imax ha hb) h
        · exact make_max_wf hw ha hb h

/-- The public maximum constructor exposes the natural-valuation specification. -/
theorem max_spec {names self a b u v i self'}
    (hw : UniversesWF names self)
    (ha : LevelReads names self.levels a u) (hb : LevelReads names self.levels b v)
    (h : term.Universes.max self a b = ok (i, self')) :
    UniversesWF names self' ∧ ArenaExtends self.levels self'.levels ∧
      EvalReads names self'.levels i (.max u v) := by
  unfold term.Universes.max at h
  obtain ⟨⟨o, source', hints'⟩, hs, h⟩ := bind_eq_ok h
  cases o with
  | none => simp [core.option.Option.expect] at h
  | some j =>
    change (do let x ← Result.ofOption (some j) Error.panic
               ok (x, { levels := source', map := hints' })) = ok (i, self') at h
    simp only [Result.ofOption, bind_ok] at h
    cases Result.ok_injective h
    have hp := make_max_spec hw.storage hw.zero_reads ha hb hs
    exact ⟨make_max_wf hw ha hb hs, hp.1, hp.2 _ rfl⟩

/-- The public impredicative maximum constructor exposes the natural-valuation specification. -/
theorem imax_spec {names self a b u v i self'}
    (hw : UniversesWF names self)
    (ha : LevelReads names self.levels a u) (hb : LevelReads names self.levels b v)
    (h : term.Universes.imax self a b = ok (i, self')) :
    UniversesWF names self' ∧ ArenaExtends self.levels self'.levels ∧
      EvalReads names self'.levels i (.imax u v) := by
  unfold term.Universes.imax at h
  obtain ⟨⟨o, source', hints'⟩, hs, h⟩ := bind_eq_ok h
  cases o with
  | none => simp [core.option.Option.expect] at h
  | some j =>
    change (do let x ← Result.ofOption (some j) Error.panic
               ok (x, { levels := source', map := hints' })) = ok (i, self') at h
    simp only [Result.ofOption, bind_ok] at h
    cases Result.ok_injective h
    have hp := make_imax_spec hw.storage hw.zero_reads ha hb hs
    exact ⟨make_imax_wf hw ha hb hs, hp.1, hp.2 _ rfl⟩

end Kernel.Proof.Levels
