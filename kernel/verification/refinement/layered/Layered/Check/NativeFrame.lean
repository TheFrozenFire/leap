import Layered.Check.QuotientDeclare

/-!
# Native Authorization on an Extended Term Store

`native::authorized` compares declarations reached from a name with the embedded reference
packages, reading the term store's node and level arenas. A positive answer reads only occupied
cells, so it stays positive on any store whose arenas extend them. `Match::level` replays on an
extended store with the same answer.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

theorem index_ext {α : Type} {a b : verified_arena.Arena α} {i : Usize} {x : α}
    (hwa : InMemoryArenaWF a) (hwb : InMemoryArenaWF b) (hx : ArenaExtends a b)
    (h : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i = ok x) :
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index b i = ok x :=
  arena_index_of_cell hwb (hx _ _ (arena_index_cell hwa h))

/-- `native::Match::level`, named apart so that a replay on the extended store can be stated within
the induction over the original run. -/
noncomputable def levelReplay := native.Match.level

theorem level_frame (t' : term.Terms) (hwL' : InMemoryArenaWF t'.u.levels) :
    ∀ (self : native.Match) (a b : U32) (r : Bool × native.Match),
      native.Match.level self a b = ok r →
      InMemoryArenaWF self.actual.u.levels → ArenaExtends self.actual.u.levels t'.u.levels →
      r.2.actual = self.actual ∧
        levelReplay { self with actual := t' } a b = ok (r.1, { r.2 with actual := t' }) := by
  partial_induct native.Match.level
  intro level ih self a b r h hwL hxL
  unfold levelReplay
  rw [native.Match.level.eq_def]
  dsimp only at h ⊢
  obtain ⟨⟨bb, hs⟩, hins, h⟩ := bind_eq_ok h
  simp only [hins, bind_ok, Aeneas.Std.uncurry_apply_pair] at h ⊢
  cases bb with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases Result.ok_injective h
    exact ⟨rfl, rfl⟩
  | true =>
    simp only [↓reduceIte, lift, bind_ok] at h ⊢
    obtain ⟨u, hu, h⟩ := bind_eq_ok h
    rw [index_ext hwL hwL' hxL hu, bind_ok]
    obtain ⟨u1, hu1, h⟩ := bind_eq_ok h
    rw [hu1, bind_ok]
    have hrec : ∀ (m : native.Match) (x y : U32) (q : Bool × native.Match),
        level m x y = ok q → m.actual = self.actual → q.2.actual = self.actual ∧
          native.Match.level { m with actual := t' } x y = ok (q.1, { q.2 with actual := t' }) := by
      intro m x y q hq hm
      have hwm : InMemoryArenaWF m.actual.u.levels := hm ▸ hwL
      have hxm : ArenaExtends m.actual.u.levels t'.u.levels := hm ▸ hxL
      obtain ⟨hact, hrep⟩ := ih m x y q hq hwm hxm
      exact ⟨hact.trans hm, hrep⟩
    obtain ⟨s, hs', h⟩ := bind_eq_ok h
    cases u <;> cases u1 <;> simp only [bind_ok] at hs' ⊢
    all_goals try (cases Result.ok_injective hs'
                   simp only at h ⊢
                   cases Result.ok_injective h
                   exact ⟨rfl, rfl⟩)
    · -- Param / Param
      obtain ⟨i2, hi2, hs'⟩ := bind_eq_ok hs'
      obtain ⟨⟨o, x⟩, ho, hs'⟩ := bind_eq_ok hs'
      obtain ⟨i3, hi3, hs'⟩ := bind_eq_ok hs'
      obtain ⟨⟨o1, x1⟩, ho1, hs'⟩ := bind_eq_ok hs'
      simp only [hi2, ho, hi3, ho1, bind_ok, Aeneas.Std.uncurry_apply_pair] at hs' ⊢
      cases o <;> cases o1 <;> simp only [bind_ok] at hs' ⊢
      · unfold native.Match.name at hs' ⊢
        obtain ⟨b2, hb2, hs'⟩ := bind_eq_ok hs'
        simp only [hb2, bind_ok] at hs' ⊢
        cases Result.ok_injective hs'
        simp only at h ⊢
        cases Result.ok_injective h
        exact ⟨rfl, rfl⟩
      all_goals
        cases Result.ok_injective hs'
        simp only at h ⊢
        cases Result.ok_injective h
        exact ⟨rfl, rfl⟩
    · -- Succ / Succ
      obtain ⟨⟨b2, self1⟩, hl, hs'⟩ := bind_eq_ok hs'
      obtain ⟨hact, hrep⟩ := hrec _ _ _ _ hl rfl
      dsimp only at hrep
      simp only [hrep, bind_ok, Aeneas.Std.uncurry_apply_pair] at hs' ⊢
      cases Result.ok_injective hs'
      simp only at h ⊢
      cases Result.ok_injective h
      exact ⟨hact, rfl⟩
    all_goals
      -- Max / Max and IMax / IMax
      cases Result.ok_injective hs'
      simp only [Aeneas.Std.uncurry_apply_pair] at h ⊢
      obtain ⟨⟨b2, self1⟩, hl, h⟩ := bind_eq_ok h
      obtain ⟨hact, hrep⟩ := hrec _ _ _ _ hl rfl
      dsimp only at hrep
      simp only [hrep, bind_ok, Aeneas.Std.uncurry_apply_pair] at h ⊢
      cases b2 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases Result.ok_injective h
        exact ⟨hact, rfl⟩
      | true =>
        simp only [↓reduceIte] at h ⊢
        obtain ⟨hact2, hrep2⟩ := hrec _ _ _ _ h hact
        exact ⟨hact2, hrep2⟩

#print axioms level_frame

end Layered.Check
