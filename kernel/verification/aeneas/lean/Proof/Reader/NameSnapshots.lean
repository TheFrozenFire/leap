import Proof.Reader.NameLifecycle

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

/-- Structural-name injectivity depends only on occupied arena slots. -/
theorem namesInjective_of_arena_eq {before after : verified_arena.Arena env.NameKey}
    (hw : Levels.NamesInjective before) (he : arenaData after = arenaData before) :
    Levels.NamesInjective after := by
  intro p q n m hp hq hn
  exact hw p q n m
    (hp.mono (fun _ _ hi => by simpa [he] using hi))
    (hq.mono (fun _ _ hi => by simpa [he] using hi)) hn

/-- Parser and worker snapshot arenas have exactly the original structural-name contents. -/
theorem snapshot_name_keys {before snapshot after : env.Environment}
    (h : env.Environment.snapshot_for_checking before = ok (snapshot, after)) :
    arenaData snapshot.name_keys = arenaData before.name_keys ∧
      arenaData after.name_keys = arenaData before.name_keys := by
  unfold env.Environment.snapshot_for_checking at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, keys⟩, hk, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, hf, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨(Terms.arena_fork hf).trans (Terms.arena_freeze hk), Terms.arena_freeze hk⟩

/-- Worker views retain injective structural names even though they have no mutable interner. -/
theorem snapshot_names_injective {before snapshot after : env.Environment}
    (hw : NamesCoherent before)
    (h : env.Environment.snapshot_for_checking before = ok (snapshot, after)) :
    Levels.NamesInjective snapshot.name_keys ∧ Levels.NamesInjective after.name_keys := by
  obtain ⟨hs, ha⟩ := snapshot_name_keys h
  exact ⟨namesInjective_of_arena_eq hw.namesInjective hs,
    namesInjective_of_arena_eq hw.namesInjective ha⟩

end
end Kernel.Proof.Reader
