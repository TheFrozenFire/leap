import Proof.Spec.Read
import Proof.Fixpoint

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Levels

variable {α : Type}

/-- The two arena segments fit together in the platform's address space. -/
def ArenaWF (a : verified_arena.Arena α) : Prop :=
  (arenaData a).length ≤ Usize.max

@[simp] theorem arena_len {a : verified_arena.Arena α} {n : Usize}
    (h : verified_arena.Arena.len a = ok n) : n.val = (arenaData a).length := by
  unfold verified_arena.Arena.len at h
  simp only [lift, bind_ok] at h
  have hs := UScalar.add_equiv (alloc.vec.Vec.len (alloc.sync.Arc.deref a.base))
    (alloc.vec.Vec.len a.tail)
  rw [h] at hs
  simpa [arenaData] using hs.2.1

private theorem vec_index {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize] at h
  split at h <;> simp_all

@[simp] theorem arena_get {a : verified_arena.Arena α} {i : Usize} {x : α}
    (h : verified_arena.Arena.get a i = ok x) : (arenaData a)[i.val]? = some x := by
  unfold verified_arena.Arena.get at h
  simp only [lift, bind_ok] at h
  split at h
  · have := vec_index h
    simp_all [arenaData, List.getElem?_append]
  · obtain ⟨j, hj, h⟩ := bind_eq_ok h
    have hs := UScalar.sub_equiv i (alloc.vec.Vec.len (alloc.sync.Arc.deref a.base))
    rw [hj] at hs
    simp only [Result.match.ok] at hs
    have := vec_index h
    simp_all [arenaData, List.getElem?_append]

@[simp] theorem arena_try_get {a : verified_arena.Arena α} {i : Usize} {x : Option α}
    (h : verified_arena.Arena.try_get a i = ok x) : (arenaData a)[i.val]? = x := by
  unfold verified_arena.Arena.try_get at h
  simp only [lift, bind_ok] at h
  split at h
  · obtain ⟨v, hv, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hv' := vec_index hv
    simp_all [arenaData, List.getElem?_append]
  · obtain ⟨j, hj, h⟩ := bind_eq_ok h
    have hs := UScalar.sub_equiv i (alloc.vec.Vec.len (alloc.sync.Arc.deref a.base))
    rw [hj] at hs
    simp only [Result.match.ok] at hs
    split at h
    · obtain ⟨k, hk, h⟩ := bind_eq_ok h
      obtain ⟨v, hv, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have hk' := UScalar.sub_equiv i (alloc.vec.Vec.len (alloc.sync.Arc.deref a.base))
      rw [hk] at hk'
      simp only [Result.match.ok] at hk'
      have hv' := vec_index hv
      simp_all [arenaData, List.getElem?_append]
    · cases Result.ok_injective h
      simp_all [arenaData, List.getElem?_append]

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

end Kernel.Proof.Levels
