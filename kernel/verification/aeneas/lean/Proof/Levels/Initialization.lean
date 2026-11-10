import Proof.Levels.Constructors

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Levels

/-- Default arenas contain no occupied slots. -/
theorem arena_default_empty {α : Type} {a : verified_arena.Arena α}
    (h : verified_arena.Arena.Insts.CoreDefaultDefault.default α = ok a) : arenaData a = [] := by
  unfold verified_arena.Arena.Insts.CoreDefaultDefault.default at h
  simp only [storage.Base.new, lift, bind_ok] at h
  cases Result.ok_injective h
  simp [arenaData, baseData, alloc.sync.Arc.deref, alloc.sync.Arc.new, alloc.vec.Vec.new]

/-- Constructing zero in an empty universe arena creates its canonical singleton store. -/
theorem level_zero_empty {names : verified_arena.Arena env.NameKey} {self i self'} (hw : ArenaWF self.levels) (hempty : arenaData self.levels = [])
    (h : term.Universes.level self .Zero = ok (i, self')) :
    arenaData self'.levels = [.Zero] := by
  unfold term.Universes.level at h
  obtain ⟨⟨o, source', hints'⟩, hs, h⟩ := bind_eq_ok h
  cases o with
  | none => simp [core.option.Option.expect] at h
  | some j =>
    change (do let x ← Result.ofOption (some j) Error.panic
               ok (x, { levels := source', map := hints' })) = ok (i, self') at h
    simp only [Result.ofOption, bind_ok] at h
    cases Result.ok_injective h
    have hp := intern_spec (names := names) hw .zero hs
    rcases hp.2.2 with hsame | ⟨hnew, _⟩
    · have hread := hp.2.1 i rfl
      obtain ⟨node, hn, _⟩ := levelReads_node hread
      simp [hsame, hempty] at hn
    · simpa [hempty] using hnew

/-- The default universe store satisfies the arena invariant for any name arena. -/
theorem universes_default_wf {names self}
    (h : term.Universes.Insts.CoreDefaultDefault.default = ok self) : UniversesWF names self := by
  unfold term.Universes.Insts.CoreDefaultDefault.default at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  obtain ⟨hints, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨i, self'⟩, hl, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hwa := arena_default_wf ha
  have he := level_zero_empty (names := names) hwa (arena_default_empty ha) hl
  have hws : ArenaWF self.levels := by
    unfold term.Universes.level at hl
    obtain ⟨⟨out, levels, hints⟩, hi, hl⟩ := bind_eq_ok hl
    obtain ⟨_, _, hl⟩ := bind_eq_ok hl
    cases Result.ok_injective hl
    exact intern_arena_wf hwa hi
  refine ⟨by simp [he], ?_, ?_, hws⟩
  · intro i node hi
    rw [he] at hi
    have hidx := (List.getElem_of_getElem? hi).choose
    have hi' : i = 0 := by simpa using hidx
    subst i
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst node
    trivial
  · intro i node hi
    rw [he] at hi
    have hidx := (List.getElem_of_getElem? hi).choose
    have hi' : i.val = 0 := by simpa using hidx
    refine ⟨.zero, .zero ?_⟩
    simp [he, hi']

end Kernel.Proof.Levels
