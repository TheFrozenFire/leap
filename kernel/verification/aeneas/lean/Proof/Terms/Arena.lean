import Proof.Levels.Arena
import Kernel.Model.StdSpec
import Kernel.Model.Library

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

theorem arena_fork {α : Type} {a b : verified_arena.Arena α}
    (h : verified_arena.Arena.fork a = ok b) : arenaData b = arenaData a := by
  unfold verified_arena.Arena.fork at h
  simp only [alloc.vec.Vec.is_empty, lift, bind_ok, alloc.sync.Arc.clone] at h
  obtain ⟨_, ha, h⟩ := bind_eq_ok h
  have ht : a.tail.val = [] := by
    simp only [massert, List.isEmpty_iff] at ha
    split at ha <;> simp_all
  cases Result.ok_injective h
  simp [arenaData, ht, alloc.vec.Vec.new]

private theorem arc_mut {α : Type} {a : α} {out back}
    (h : alloc.sync.Arc.get_mut alloc.alloc.Global a = ok (out, back)) :
    back none = a ∧ (out = none ∨ (out = some a ∧ ∀ x, back (some x) = x)) := by
  have hs := (Kernel.Model.arcGetMut alloc.alloc.Global a).property
  have he : (Kernel.Model.arcGetMut alloc.alloc.Global a).val = (out, back) :=
    Result.ok_injective h
  simpa [he] using hs

/-- Freezing preserves all occupied slots, including when sharing prevents the freeze. -/
theorem arena_freeze {α : Type} {a b : verified_arena.Arena α} {answer}
    (h : verified_arena.Arena.freeze a = ok (answer, b)) : arenaData b = arenaData a := by
  unfold verified_arena.Arena.freeze at h
  simp only [alloc.vec.Vec.is_empty, bind_ok] at h
  split at h
  · cases Result.ok_injective h; rfl
  · split at h
    · cases Result.ok_injective h; rfl
    · obtain ⟨⟨out, back⟩, hm, h⟩ := bind_eq_ok h
      obtain ⟨hn, hs⟩ := arc_mut hm
      cases out with
      | none =>
        cases Result.ok_injective h
        simp [arenaData, hn]
      | some value =>
        obtain ⟨hv, hb⟩ := hs.resolve_left (by simp)
        cases Option.some.inj hv
        dsimp! only at h
        split at h
        · next hempty =>
          cases Result.ok_injective h
          have hbase : a.base.val = [] := by simpa using hempty
          simp [arenaData, hb, core.mem.swap, alloc.sync.Arc.deref, hbase]
        · obtain ⟨⟨base, tail⟩, ha, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          unfold alloc.vec.Vec.append at ha
          split at ha
          · cases Result.ok_injective ha
            simp [arenaData, hb, alloc.vec.Vec.new, alloc.sync.Arc.deref]
          · simp_all

/-- Successful truncation preserves exactly the retained prefix; failure leaves logical contents unchanged. -/
theorem arena_truncate {α : Type} {a b : verified_arena.Arena α} {n answer}
    (h : verified_arena.Arena.truncate a n = ok (answer, b)) :
    arenaData b = if answer then (arenaData a).take n.val else arenaData a := by
  unfold verified_arena.Arena.truncate at h
  simp only [lift, bind_ok] at h
  split at h
  · next hge =>
    obtain ⟨k, hk, h⟩ := bind_eq_ok h
    obtain ⟨tail, ht, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hs := UScalar.sub_equiv n (alloc.vec.Vec.len (alloc.sync.Arc.deref a.base))
    rw [hk] at hs
    simp only [Result.match.ok] at hs
    simp only [alloc.vec.Vec.truncate, Result.ok.injEq] at ht
    subst tail
    simp only [↓reduceIte, arenaData, List.take_append]
    have hle : (alloc.sync.Arc.deref a.base).val.length ≤ n.val := by scalar_tac
    rw [List.take_of_length_le hle]
    have hkval : k.val = n.val - (alloc.sync.Arc.deref a.base).val.length := by
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hs
      omega
    simp [hkval]
  · split at h
    · cases Result.ok_injective h; rfl
    · simp only [alloc.vec.Vec.is_empty, bind_ok] at h
      split at h
      · next hempty =>
        obtain ⟨⟨out, back⟩, hm, h⟩ := bind_eq_ok h
        obtain ⟨hn, hs⟩ := arc_mut hm
        cases out with
        | none =>
          cases Result.ok_injective h
          simp [arenaData, hn]
        | some value =>
          obtain ⟨hv, hb⟩ := hs.resolve_left (by simp)
          cases Option.some.inj hv
          obtain ⟨base, ht, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          simp only [alloc.vec.Vec.truncate, Result.ok.injEq] at ht
          subst base
          have htail : a.tail.val = [] := by simpa using hempty
          simp [arenaData, hb, htail, alloc.sync.Arc.deref]
      · cases Result.ok_injective h; rfl

theorem arena_truncate_preserves {α : Type} {a b : verified_arena.Arena α} {n answer i}
    (h : verified_arena.Arena.truncate a n = ok (answer, b)) (hi : i < n.val) :
    (arenaData b)[i]? = (arenaData a)[i]? := by
  rw [arena_truncate h]
  cases answer <;> simp [hi]

/-- Draining a suffix returns the retained prefix and, on success, the removed suffix. -/
theorem arena_drain_from {α : Type} {a b : verified_arena.Arena α} {n removed}
    (h : verified_arena.Arena.drain_from a n = ok (removed, b)) :
    arenaData b = if removed.isSome then (arenaData a).take n.val else arenaData a := by
  unfold verified_arena.Arena.drain_from at h
  simp only [lift, bind_ok] at h
  split at h
  · obtain ⟨k, hk, h⟩ := bind_eq_ok h
    obtain ⟨⟨suffix, tail⟩, ht, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hs := UScalar.sub_equiv n (alloc.vec.Vec.len (alloc.sync.Arc.deref a.base))
    rw [hk] at hs
    simp only [Result.match.ok] at hs
    unfold alloc.vec.Vec.split_off at ht
    split at ht
    · cases Result.ok_injective ht
      simp only [Option.isSome_some, ↓reduceIte, arenaData, List.take_append]
      have hle : (alloc.sync.Arc.deref a.base).val.length ≤ n.val := by scalar_tac
      rw [List.take_of_length_le hle]
      have hkval : k.val = n.val - (alloc.sync.Arc.deref a.base).val.length := by
        simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hs
        omega
      simp [hkval]
    · simp_all
  · split at h
    · cases Result.ok_injective h; rfl
    · simp only [alloc.vec.Vec.is_empty, bind_ok] at h
      split at h
      · next hempty =>
        obtain ⟨⟨out, back⟩, hm, h⟩ := bind_eq_ok h
        obtain ⟨hn, hs⟩ := arc_mut hm
        cases out with
        | none =>
          cases Result.ok_injective h
          simp [arenaData, hn]
        | some value =>
          obtain ⟨hv, hb⟩ := hs.resolve_left (by simp)
          cases Option.some.inj hv
          obtain ⟨⟨suffix, base⟩, ht, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          unfold alloc.vec.Vec.split_off at ht
          split at ht
          · cases Result.ok_injective ht
            have htail : a.tail.val = [] := by simpa using hempty
            simp [arenaData, hb, htail, alloc.sync.Arc.deref]
          · simp_all
      · cases Result.ok_injective h; rfl

/-- Reserving capacity preserves every logical arena slot. -/
theorem arena_reserve {α : Type} {a b : verified_arena.Arena α} {n}
    (h : verified_arena.Arena.reserve a n = ok b) : arenaData b = arenaData a := by
  unfold verified_arena.Arena.reserve at h
  split at h
  · cases Result.ok_injective h; rfl
  · obtain ⟨empty, _, h⟩ := bind_eq_ok h
    cases empty with
    | false => cases Result.ok_injective h; rfl
    | true =>
      obtain ⟨⟨out, back⟩, hm, h⟩ := bind_eq_ok h
      obtain ⟨hn, hs⟩ := arc_mut hm
      cases out with
      | none =>
        cases Result.ok_injective h
        simp only [arenaData, hn]
      | some value =>
        obtain ⟨hv, hb⟩ := hs.resolve_left (by simp)
        cases Option.some.inj hv
        obtain ⟨base, hr, h⟩ := bind_eq_ok h
        unfold alloc.vec.Vec.reserve at hr
        split at hr
        · cases Result.ok_injective hr
          cases Result.ok_injective h
          simp only [arenaData, hb]
        · simp_all

end Kernel.Proof.Terms
