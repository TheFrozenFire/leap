module

public import LeapRefinement.Terms.Arena

/-!
# Arenas in memory or over a mapped prefix

`arenaCell` reads an arena through the extracted `Arena.try_get`, which serves a materialised value
or decodes a paged prefix of a mapped image. `ArenaWF` is the well-formedness that holds for both
representations: every cell below the arena's length reads, none past it, and a mapped base decodes
its prefix consistently. `cellVals` lists the cells in order; for an in-memory arena it is the
base's values followed by the tail.
-/

@[expose] public section

namespace Leap.Refinement.Terms

open Aeneas Aeneas.Std Kernel Leap.EndStatement

/-- Flat-backed `storage.Base T` well-formedness (`storage.rs`, `storage/page_cache.rs`):
materialized values fit within `b.len`, any flat prefix/sealed bounds are ordered, the flat tail
holds exactly the records from `sealed_len` to `len`, and every paged prefix index decodes cleanly
via `inst.decode` and agrees with `storage.Base.get`. -/
structure FlatBaseOK {T : Type} (inst : storage.PageRecord T) (b : storage.Base T) : Prop where
  valuesLe : b.values.val.length ≤ b.len.val
  flatOK : ∀ fl, b.flat = some fl →
    fl.prefix_len.val ≤ fl.sealed_len.val ∧
    fl.sealed_len.val ≤ b.len.val ∧
    fl.sealed_len.val + fl.tail.val.length = b.len.val ∧
    ∀ pg, fl.pages = some pg →
      pg.cache.len.val = fl.prefix_len.val ∧
      ∀ i : Usize, i.val < fl.prefix_len.val →
        ∃ v, inst.decode pg.cache.image i = .ok v ∧
          storage.Base.get inst b i = .ok (some v)

/-- An arena whose cells below its length read, in memory or from a mapped prefix, and whose
cells past it are empty. -/
structure ArenaWF {α : Type} [ArenaRecord α] (a : verified_arena.Arena α) : Prop where
  cells : ∀ i < arenaLen a, ∃ x, arenaCell a i = some x
  past : ∀ i, arenaLen a ≤ i → arenaCell a i = none
  base : FlatBaseOK ArenaRecord.record a.base

/-- The arena's cells, in order. -/
noncomputable def cellVals {α : Type} [ArenaRecord α] (a : verified_arena.Arena α) : List α :=
  (List.range (arenaLen a)).filterMap (arenaCell a)

theorem ArenaWF.of_inMemory {α : Type} [ArenaRecord α] {a : verified_arena.Arena α}
    (h : InMemoryArenaWF a) : ArenaWF a := by
  sorry

theorem cellVals_of_inMemory {α : Type} [ArenaRecord α] {a : verified_arena.Arena α}
    (h : InMemoryArenaWF a) : cellVals a = a.base.values.val ++ a.tail.val := by
  sorry

theorem arenaCell_eq_cellVals {α : Type} [ArenaRecord α] {a : verified_arena.Arena α}
    (h : ArenaWF a) (i : Nat) : arenaCell a i = (cellVals a)[i]? := by
  sorry

theorem cellVals_length {α : Type} [ArenaRecord α] {a : verified_arena.Arena α}
    (h : ArenaWF a) : (cellVals a).length = arenaLen a := by
  sorry

/-- `verified_arena.Arena.push` on a well-formed arena, in memory or mapped: it stays well formed,
extends the arena by one cell holding `value`, and keeps every other cell. -/
theorem arena_push_wf {α : Type} [ArenaRecord α] {a a' : verified_arena.Arena α} {value : α}
    (hwf : ArenaWF a) (hbound : arenaLen a < Usize.max)
    (h : verified_arena.Arena.push a value = Result.ok a') :
    ArenaWF a' ∧
    ArenaExtends a a' ∧
    arenaLen a' = arenaLen a + 1 ∧
    arenaCell a' (arenaLen a) = some value ∧
    ∀ i, i ≠ arenaLen a → arenaCell a' i = arenaCell a i := by
  sorry

/-- An arena extending another is at least as long. -/
theorem arenaLen_le_of_extends_wf {α : Type} [ArenaRecord α] {a b : verified_arena.Arena α}
    (ha : ArenaWF a) (hb : ArenaWF b) (hx : ArenaExtends a b) : arenaLen a ≤ arenaLen b := by
  sorry

end Leap.Refinement.Terms
