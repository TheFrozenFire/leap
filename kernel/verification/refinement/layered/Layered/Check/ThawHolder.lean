import Layered.Check.BaseTransport
import Layered.Check.HolderTransport
import Layered.Check.NativeVerdicts
import Layered.Check.PooledVerdicts
import LeapRefinement.Image.FreezeThaw

/-!
# The base verdict holder of a thawed input

`thaw` rebuilds the term storage from its frozen form, shares the frozen bases of the level, name and
name-key tables again and builds arenas over them, and installs the recorded verdicts as its base
verdicts (`thaw_parts`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.EndStatement Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

/-- A thaw rebuilds the input's term storage from the frozen one, shares the frozen bases of the level,
name and name-key tables and builds the input's arenas over them, and installs the frozen verdicts. -/
theorem thaw_parts {fr : alloc.sync.Arc snapshot.thaw.Frozen}
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : parse.Input} (h : snapshot.thaw.thaw' fr threads = Result.ok inp) :
    scope_backend.Storage.from_frozen fr.storage = Result.ok inp.t.scope ∧
    (∃ b, storage.Base.share fr.levels = Result.ok b ∧ verified_arena.Arena.from_base b = Result.ok inp.t.u.levels) ∧
    (∃ b, storage.Base.share fr.names = Result.ok b ∧ verified_arena.Arena.from_base b = Result.ok inp.env.names) ∧
    (∃ b, storage.Base.share fr.name_keys = Result.ok b ∧
      verified_arena.Arena.from_base b = Result.ok inp.env.name_keys) ∧
    inp.base_verdicts = fr.verdicts := by
  unfold snapshot.thaw.thaw' at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
  obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
  obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
  obtain ⟨a2, ha2, h⟩ := bind_eq_ok h
  iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨e, he, h⟩ := bind_eq_ok h
  obtain ⟨input1, hv, h⟩ := bind_eq_ok h
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  rw [(refresh_context_progress h).1]
  unfold parse.Input.thaw_views at hv
  obtain ⟨_, -, hv⟩ := bind_eq_ok hv
  cases Result.ok_injective hv
  unfold env.Environment.from_loaded at he
  simp only [lift, alloc.sync.Arc.new, bind_ok] at he
  obtain ⟨_, -, he⟩ := bind_eq_ok he
  cases Result.ok_injective he
  refine ⟨hs, ⟨b, hb, ha⟩, ⟨b1, hb1, ha1⟩, ⟨b2, hb2, ha2⟩, ?_⟩
  simp only [BuiltinClone] at hp
  exact (Result.ok_injective hp).symm

theorem known_of_impl {c : synthetic.Context} {k : nbe.Known} (h : synthetic.Context.impl.known c = Result.ok k) :
    k = c.known := by
  unfold synthetic.Context.impl.known at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  exact (Result.ok_injective h).symm

/-- A frozen table keeps the source arena's reads, renewed or not. -/
theorem BaseKeeps.frozen {T : Type} [ArenaRecord T] {a : verified_arena.Arena T} {b b' : storage.Base T}
    (h : BaseKeeps a b) (hr : b' = b ∨ storage.Base.renew_pages b = Result.ok b') : BaseKeeps a b' := by
  rcases hr with rfl | hr
  · exact h
  · exact h.renew hr

end Layered.Check
