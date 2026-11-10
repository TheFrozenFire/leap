import Proof.Spec.Read
import Proof.Levels.Base
import Proof.Fixpoint

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Levels

variable {α : Type}

@[simp] theorem arena_len {a : verified_arena.Arena α} {n : Usize}
    (h : verified_arena.Arena.len a = ok n)
    (hw : BaseWF (alloc.sync.Arc.deref a.base)) : n.val = (arenaData a).length := by
  unfold verified_arena.Arena.len at h
  simp only [lift, bind_ok, storage.Base.impl.len] at h
  have hs := UScalar.add_equiv (alloc.sync.Arc.deref a.base).len
    (alloc.vec.Vec.len a.tail)
  rw [h] at hs
  simpa [arenaData, hw.length] using hs.2.1

/-- A successful checked length supplies the combined address-space bound. -/
theorem arena_wf_of_len {a : verified_arena.Arena α} {n : Usize}
    (h : verified_arena.Arena.len a = ok n)
    (hw : BaseWF (alloc.sync.Arc.deref a.base)) : ArenaWF a := by
  refine ⟨hw, ?_⟩
  rw [← arena_len h hw]
  scalar_tac

/-- Default arenas have valid empty storage. -/
theorem arena_default_wf {a : verified_arena.Arena α}
    (h : verified_arena.Arena.Insts.CoreDefaultDefault.default α = ok a) : ArenaWF a := by
  unfold verified_arena.Arena.Insts.CoreDefaultDefault.default at h
  simp only [storage.Base.new, lift, bind_ok] at h
  cases Result.ok_injective h
  refine ⟨?_, ?_⟩
  · exact base_values_wf (alloc.vec.Vec.new α)
  · simp [arenaData, baseData, alloc.sync.Arc.deref, alloc.sync.Arc.new, alloc.vec.Vec.new]

@[simp] theorem arena_get {a : verified_arena.Arena α} {i : Usize} {x : α}
    (h : verified_arena.Arena.get a i = ok x) (hw : ArenaWF a) :
    (arenaData a)[i.val]? = some x := by
  unfold verified_arena.Arena.get at h
  simp only [lift, bind_ok] at h
  rw [base_get_with_tail hw.base _ _ (by simpa [arenaData, alloc.vec.Vec.deref, Slice.from_val] using hw.bounded)] at h
  simp only [bind_ok, alloc.vec.Vec.deref, Slice.from_val, core.option.Option.expect] at h
  cases hi : (arenaData a)[i.val]? <;> simp_all [arenaData, Result.ofOption]

@[simp] theorem arena_try_get {a : verified_arena.Arena α} {i : Usize} {x : Option α}
    (h : verified_arena.Arena.try_get a i = ok x) (hw : ArenaWF a) :
    (arenaData a)[i.val]? = x := by
  unfold verified_arena.Arena.try_get at h
  simp only [lift, bind_ok] at h
  rw [base_get_with_tail hw.base _ _ (by simpa [arenaData, alloc.vec.Vec.deref, Slice.from_val] using hw.bounded)] at h
  simpa only [alloc.vec.Vec.deref, Slice.from_val, arenaData] using Result.ok_injective h

@[simp] theorem arena_push {a b : verified_arena.Arena α} {x : α}
    (h : verified_arena.Arena.push a x = ok b) : arenaData b = arenaData a ++ [x] := by
  unfold verified_arena.Arena.push at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold alloc.vec.Vec.push at hv
  dsimp only at hv
  split at hv
  · cases Result.ok_injective hv
    simp [arenaData, List.append_assoc]
  · simp_all

theorem arena_push_extends {a b : verified_arena.Arena α} {x : α}
    (h : verified_arena.Arena.push a x = ok b) : ArenaExtends a b := by
  apply arenaExtends_of_prefix
  rw [arena_push h]
  exact List.prefix_append _ _

/-- Appending preserves the frozen-base representation. -/
theorem arena_push_base_wf {a b : verified_arena.Arena α} {x : α}
    (h : verified_arena.Arena.push a x = ok b)
    (hw : BaseWF (alloc.sync.Arc.deref a.base)) :
    BaseWF (alloc.sync.Arc.deref b.base) := by
  unfold verified_arena.Arena.push at h
  obtain ⟨v, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact hw

/-- Appending within the address-space bound preserves arena representation. -/
theorem ArenaWF.push {a b : verified_arena.Arena α} {x : α} (hw : ArenaWF a)
    (h : verified_arena.Arena.push a x = ok b)
    (hb : (arenaData a).length < Usize.max) : ArenaWF b := by
  refine ⟨arena_push_base_wf h hw.base, ?_⟩
  rw [arena_push h, List.length_append, List.length_singleton]
  omega

/-- Appending at the last representable index fills the address space without
allowing a wrapped prefix probe to alias an occupied tail entry. -/
theorem ArenaWF.push_full {a b : verified_arena.Arena α} {x : α} (hw : ArenaWF a)
    (h : verified_arena.Arena.push a x = ok b)
    (hb : (arenaData a).length ≤ Usize.max) : ArenaWF b := by
  refine ⟨arena_push_base_wf h hw.base, ?_⟩
  rw [arena_push h, List.length_append, List.length_singleton]
  omega

end Kernel.Proof.Levels
