import Layered.Check.DeclStreamSoundness
import Layered.Check.CheckSoundness

/-! # Logical world of a fresh input -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable denoteCoord ExprDenotes fixedSpellings
   litC litN)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- A default arena is well-formed, empty and has no cells. -/
theorem arena_default_wf_empty {α : Type} [Leap.EndStatement.ArenaRecord α] {a : verified_arena.Arena α}
    (h : verified_arena.Arena.Insts.CoreDefaultDefault.default α = Result.ok a) :
    ArenaWF a ∧ Leap.EndStatement.arenaLen a = 0 ∧ (∀ k, Leap.EndStatement.arenaCell a k = none) := by
  unfold verified_arena.Arena.Insts.CoreDefaultDefault.default at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h
  cases Result.ok_injective h
  unfold storage.Base.new at hb
  cases Result.ok_injective hb
  have hwf : InMemoryArenaWF
      { base := { flat := none, values := alloc.vec.Vec.new α, len := 0#usize },
        tail := alloc.vec.Vec.new α, «private» := false, leases := 0#usize } :=
    ⟨rfl, rfl, by simp [Leap.EndStatement.arenaLen, alloc.vec.Vec.new]⟩
  refine ⟨ArenaWF.of_inMemory hwf, rfl, fun k => ?_⟩
  rw [arenaCell_eq_append hwf]
  simp [alloc.vec.Vec.new]

/-- Exact cell characterization of `term.Universes.default`: slot `0` holds `Univ::Zero` and all
other slots are `none`. Route: `universes_default_spec h` gives `LevelArenaWF` (its `zeroAt0` is slot `0`) and
`arenaLen u.levels = 1`; cells at `k ≥ 1` are `none` by `ArenaWF.past` of `.mem`; unfold `inputNewSrcLevels`. -/
theorem universes_default_cells {u : term.Universes}
    (h : term.Universes.Insts.CoreDefaultDefault.default = Result.ok u) :
    ∀ k : Nat, Leap.EndStatement.arenaCell u.levels k = inputNewSrcLevels k := by
  obtain ⟨hw, -, hlen⟩ := universes_default_spec h
  intro k
  by_cases hk : k = 0
  · subst hk
    rw [hw.zeroAt0]
    simp [inputNewSrcLevels]
  · rw [hw.mem.past k (by rw [hlen]; omega)]
    simp [inputNewSrcLevels, hk]

private theorem array_repeat_index_usize {α : Type} {n idx : Usize} {x res : α}
    (h : Array.index_usize (Array.repeat n x) idx = Result.ok res) :
    res = x := by
  have hget : (Array.repeat n x).val[idx.val]? = some res := by
    unfold Array.index_usize at h
    split at h
    · simp at h
    · rename_i v hv
      cases Result.ok_injective h
      exact hv
  have hrep : (Array.repeat n x).val = List.replicate n.val x := by
    simp [Array.repeat]
  rw [hrep, List.getElem?_replicate] at hget
  split at hget
  · exact (Option.some.inj hget).symm
  · cases hget

/-- Every lookup in `synthetic.Context.new`'s initial all-`none` table returns `none`. -/
private theorem synthetic_context_new_call_none {s : Str} {res : Option U32}
    (h : synthetic.Context.new.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call
      (Array.repeat spellingSlotCount (none : Option U32)) s = Result.ok res) :
    res = none := by
  unfold synthetic.Context.new.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    unfold core.option.Option.and_then at h
    exact (Result.ok_injective h).symm
  | some idx =>
    unfold core.option.Option.and_then
      synthetic.Context.new.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32
      synthetic.Context.new.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32.call_once at h
    exact array_repeat_index_usize h

/-- **Concrete `parse.Input.new` base-world theorem:** for any freshly constructed `parse.Input`
(whose `Terms::new` / `Universes::default` pre-seeds slot `0` with `Univ::Zero`), the initial
`staticWorld` satisfies `WorldAgreesC` with `initLogicalWorld inputNewSrcLevels` for every
footprint predicate `K`. -/
theorem input_new_worldAgreesC {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : parse.Input} {kn : nbe.Known} {K : U32 → Prop}
    (hnew : parse.Input.new threads = Result.ok inp)
    (hkn : nbe.Known.new inp.env inp.context = Result.ok kn) :
    WorldAgreesC (staticWorld inp.t inp.env inp.context kn) emptyGen K
      (initLogicalWorld inputNewSrcLevels) := by
  sorry

end Layered.Check
