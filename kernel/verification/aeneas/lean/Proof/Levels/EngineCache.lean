import Proof.Levels.Zero
import Proof.Levels.Cache

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Levels

private theorem sorted_pair (a b : U32) :
    (core.cmp.impls.OrdU32.min a b, core.cmp.impls.OrdU32.max a b) = (a, b) ∨
    (core.cmp.impls.OrdU32.min a b, core.cmp.impls.OrdU32.max a b) = (b, a) := by
  by_cases hb : b < a <;> simp [core.cmp.impls.OrdU32.min, core.cmp.impls.OrdU32.max, hb]

/-- Both cache hits and computed insertions preserve the engine's universe-equality invariant and justify every true answer. -/
theorem engine_level_eq_spec {names self a b u v answer self'}
    (ha : UniversesWF names self.s.u)
    (hw : LevelEqCacheWF names self.s.u.levels self.s.level_eqs)
    (hu : LevelReads names self.s.u.levels a u) (hv : LevelReads names self.s.u.levels b v)
    (h : nbe.Engine.level_eq self a b = ok (answer, self')) :
    self'.s.u = self.s.u ∧
      LevelEqCacheWF names self'.s.u.levels self'.s.level_eqs ∧
      (answer = true → ∀ φ, ConLeche.Level.eval φ u = ConLeche.Level.eval φ v) := by
  unfold nbe.Engine.level_eq at h
  split at h
  · next he =>
    subst b
    cases Result.ok_injective h
    exact ⟨rfl, hw, fun _ φ => congrArg (ConLeche.Level.eval φ) (hu.functional hv)⟩
  · simp only [lift, bind_ok] at h
    let key := (core.cmp.impls.OrdU32.min a b, core.cmp.impls.OrdU32.max a b)
    have hk : ∃ x y, LevelReads names self.s.u.levels key.1 x ∧
        LevelReads names self.s.u.levels key.2 y ∧
        (∀ φ, (ConLeche.Level.eval φ x = ConLeche.Level.eval φ y ↔
          ConLeche.Level.eval φ u = ConLeche.Level.eval φ v)) ∧
        (ConLeche.Level.eval (fun _ => 1) x = 0 ∧ ConLeche.Level.eval (fun _ => 1) y = 0 ↔
          ConLeche.Level.eval (fun _ => 1) u = 0 ∧ ConLeche.Level.eval (fun _ => 1) v = 0) := by
      rcases sorted_pair a b with he | he
      · refine ⟨u, v, ?_, ?_, (fun _ => Iff.rfl), Iff.rfl⟩
        · simpa only [show key.1 = a from congrArg Prod.fst he] using hu
        · simpa only [show key.2 = b from congrArg Prod.snd he] using hv
      · refine ⟨v, u, ?_, ?_, (fun _ => eq_comm), and_comm⟩
        · simpa only [show key.1 = b from congrArg Prod.fst he] using hv
        · simpa only [show key.2 = a from congrArg Prod.snd he] using hu
    obtain ⟨x, y, hx, hy, hxy, hzxy⟩ := hk
    obtain ⟨hit, hh, h⟩ := bind_eq_ok h
    change lookupLevelEq self.s.level_eqs key = ok hit at hh
    cases hit with
    | some cached =>
      cases Result.ok_injective h
      refine ⟨rfl, hw, ?_⟩
      intro ht φ
      subst answer
      exact (hxy φ).mp (cached_level_eq_sound hw hx hy hh φ)
    | none =>
      obtain ⟨result, hr, h⟩ := bind_eq_ok h
      obtain ⟨⟨old, cache⟩, hc, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have he : answer = true → ∀ φ, ConLeche.Level.eval φ u = ConLeche.Level.eval φ v := by
        intro ht
        subst answer
        exact level_eq_sound ha hu hv hr
      refine ⟨rfl, ?_, he⟩
      exact insertLevelEq_wf hw hx hy (fun ht φ => (hxy φ).mpr (he ht φ))
        (fun hx0 hy0 =>
          let huv := hzxy.mp ⟨hx0, hy0⟩
          equivalent_zero_complete ha hu hv huv.1 huv.2 hr) hc

/-- The engine's cached zero test decides universal zero and preserves the strengthened cache invariant. -/
theorem engine_level_eq_zero_spec {names self a u answer self'}
    (ha : UniversesWF names self.s.u)
    (hw : LevelEqCacheWF names self.s.u.levels self.s.level_eqs)
    (hu : LevelReads names self.s.u.levels a u)
    (h : nbe.Engine.level_eq self a 0#u32 = ok (answer, self')) :
    self'.s.u = self.s.u ∧
      LevelEqCacheWF names self'.s.u.levels self'.s.level_eqs ∧
      (answer = true ↔ ∀ φ, ConLeche.Level.eval φ u = 0) := by
  obtain ⟨he, hw', hs⟩ := engine_level_eq_spec ha hw hu ha.zero_reads h
  refine ⟨he, hw', ⟨hs, ?_⟩⟩
  intro hz
  unfold nbe.Engine.level_eq at h
  split at h
  · exact (congrArg Prod.fst (Result.ok_injective h)).symm
  · simp only [lift, bind_ok] at h
    obtain ⟨hit, hh, h⟩ := bind_eq_ok h
    let key := (core.cmp.impls.OrdU32.min a 0#u32, core.cmp.impls.OrdU32.max a 0#u32)
    change lookupLevelEq self.s.level_eqs key = ok hit at hh
    cases hit with
    | some cached =>
      cases Result.ok_injective h
      have hk : ∃ x y, LevelReads names self.s.u.levels key.1 x ∧
          LevelReads names self.s.u.levels key.2 y ∧
          ConLeche.Level.eval (fun _ => 1) x = 0 ∧ ConLeche.Level.eval (fun _ => 1) y = 0 := by
        rcases sorted_pair a 0#u32 with he | he
        · refine ⟨u, .zero, ?_, ?_, hz _, rfl⟩
          · simpa only [show key.1 = a from congrArg Prod.fst he] using hu
          · simpa only [show key.2 = 0#u32 from congrArg Prod.snd he] using ha.zero_reads
        · refine ⟨.zero, u, ?_, ?_, rfl, hz _⟩
          · simpa only [show key.1 = 0#u32 from congrArg Prod.fst he] using ha.zero_reads
          · simpa only [show key.2 = a from congrArg Prod.snd he] using hu
      obtain ⟨x, y, hx, hy, hx0, hy0⟩ := hk
      exact hw.zero_complete (lookupLevelEq_entry hh) hx hy hx0 hy0
    | none =>
      obtain ⟨result, hr, h⟩ := bind_eq_ok h
      obtain ⟨⟨old, cache⟩, hc, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact (level_eq_zero_complete ha hu ha.zero_reads hr).mpr hz

/-- A false engine zero verdict has a concrete natural countervaluation. -/
theorem engine_level_eq_zero_false {names self a u self'}
    (ha : UniversesWF names self.s.u)
    (hw : LevelEqCacheWF names self.s.u.levels self.s.level_eqs)
    (hu : LevelReads names self.s.u.levels a u)
    (h : nbe.Engine.level_eq self a 0#u32 = ok (false, self')) :
    ∃ φ, ConLeche.Level.eval φ u ≠ 0 := by
  refine ⟨fun _ => 1, ?_⟩
  intro hz
  have ht := (engine_level_eq_zero_spec ha hw hu h).2.2.mpr ((eval_one_zero_iff u).mp hz)
  contradiction

end Kernel.Proof.Levels
