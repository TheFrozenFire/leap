import Proof.Levels.EntryPoints
import Proof.Levels.Cache

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Levels

private theorem sorted_pair (a b : U32) :
    (core.cmp.impls.OrdU32.min a b, core.cmp.impls.OrdU32.max a b) = (a, b) ∨
    (core.cmp.impls.OrdU32.min a b, core.cmp.impls.OrdU32.max a b) = (b, a) := by
  by_cases hb : b < a <;> simp [core.cmp.impls.OrdU32.min, core.cmp.impls.OrdU32.max, hb]

/-- Both cache hits and computed insertions preserve the engine's universe-equality invariant and justify every true answer. -/
theorem engine_level_eq_spec {names self a b u v answer self'}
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
        ∀ φ, (ConLeche.Level.eval φ x = ConLeche.Level.eval φ y ↔
          ConLeche.Level.eval φ u = ConLeche.Level.eval φ v) := by
      rcases sorted_pair a b with he | he
      · refine ⟨u, v, ?_, ?_, fun _ => Iff.rfl⟩
        · simpa only [show key.1 = a from congrArg Prod.fst he] using hu
        · simpa only [show key.2 = b from congrArg Prod.snd he] using hv
      · refine ⟨v, u, ?_, ?_, fun _ => eq_comm⟩
        · simpa only [show key.1 = b from congrArg Prod.fst he] using hv
        · simpa only [show key.2 = a from congrArg Prod.snd he] using hu
    obtain ⟨x, y, hx, hy, hxy⟩ := hk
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
        exact level_eq_sound hu hv hr
      refine ⟨rfl, ?_, he⟩
      exact insertLevelEq_wf hw hx hy (fun ht φ => (hxy φ).mpr (he ht φ)) hc

end Kernel.Proof.Levels
