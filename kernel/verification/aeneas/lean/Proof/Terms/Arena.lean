import Proof.Levels.Arena
import Proof.Terms.Base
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
        obtain ⟨⟨base, tail⟩, ha, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have hd := base_append_data ha
        simpa only [arenaData, hb, alloc.sync.Arc.deref] using hd

/-- Successful truncation preserves exactly the retained prefix; failure leaves logical contents unchanged. -/
theorem arena_truncate {α : Type} {a b : verified_arena.Arena α} {n answer}
    (h : verified_arena.Arena.truncate a n = ok (answer, b))
    (hw : BaseWF (alloc.sync.Arc.deref a.base)) :
    arenaData b = if answer then (arenaData a).take n.val else arenaData a := by
  unfold verified_arena.Arena.truncate at h
  simp only [lift, bind_ok, storage.Base.impl.len] at h
  split at h
  · next hge =>
    obtain ⟨k, hk, h⟩ := bind_eq_ok h
    obtain ⟨tail, ht, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hs := UScalar.sub_equiv n (alloc.sync.Arc.deref a.base).len
    rw [hk] at hs
    simp only [Result.match.ok] at hs
    simp only [alloc.vec.Vec.truncate, Result.ok.injEq] at ht
    subst tail
    simp only [↓reduceIte, arenaData, List.take_append]
    have hle : (baseData (alloc.sync.Arc.deref a.base)).length ≤ n.val := by
      rw [← hw.length]; scalar_tac
    rw [List.take_of_length_le hle]
    have hkval : k.val = n.val - (baseData (alloc.sync.Arc.deref a.base)).length := by
      rw [← hw.length]; omega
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
          obtain ⟨can, hc, h⟩ := bind_eq_ok h
          cases can with
          | false =>
            cases Result.ok_injective h
            simp [arenaData, hb]
          | true =>
            obtain ⟨base, ht, h⟩ := bind_eq_ok h
            cases Result.ok_injective h
            have hd := (base_truncate_data hw ht).1
            have htail : a.tail.val = [] := by simpa using hempty
            simpa only [arenaData, hb, htail, alloc.sync.Arc.deref, List.append_nil, ↓reduceIte] using hd
      · cases Result.ok_injective h; rfl

theorem arena_truncate_preserves {α : Type} {a b : verified_arena.Arena α} {n answer i}
    (h : verified_arena.Arena.truncate a n = ok (answer, b))
    (hw : BaseWF (alloc.sync.Arc.deref a.base)) (hi : i < n.val) :
    (arenaData b)[i]? = (arenaData a)[i]? := by
  rw [arena_truncate h hw]
  cases answer <;> simp [hi]

/-- Draining a suffix retains the logical prefix on success and all contents
when private sharing or packed pages prevent the rewind. -/
theorem arena_drain_from {α : Type} {a b : verified_arena.Arena α} {n removed}
    (h : verified_arena.Arena.drain_from a n = ok (removed, b))
    (hw : BaseWF (alloc.sync.Arc.deref a.base)) :
    arenaData b = if removed.isSome then (arenaData a).take n.val else arenaData a := by
  unfold verified_arena.Arena.drain_from at h
  simp only [lift, bind_ok, storage.Base.impl.len] at h
  split at h
  · obtain ⟨k, hk, h⟩ := bind_eq_ok h
    obtain ⟨⟨suffix, tail⟩, ht, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hs := UScalar.sub_equiv n (alloc.sync.Arc.deref a.base).len
    rw [hk] at hs
    simp only [Result.match.ok] at hs
    unfold alloc.vec.Vec.split_off at ht
    split at ht
    · cases Result.ok_injective ht
      simp only [Option.isSome_some, ↓reduceIte, arenaData, List.take_append]
      have hle : (baseData (alloc.sync.Arc.deref a.base)).length ≤ n.val := by
        rw [← hw.length]; scalar_tac
      rw [List.take_of_length_le hle]
      have hkval : k.val = n.val - (baseData (alloc.sync.Arc.deref a.base)).length := by
        rw [← hw.length]; omega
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
          obtain ⟨can, hc, h⟩ := bind_eq_ok h
          cases can with
          | false =>
            cases Result.ok_injective h
            simp [arenaData, hb]
          | true =>
            obtain ⟨⟨suffix, base⟩, ht, h⟩ := bind_eq_ok h
            cases Result.ok_injective h
            have hd := (base_split_off_data hw ht).1
            have htail : a.tail.val = [] := by simpa using hempty
            simpa only [arenaData, hb, htail, alloc.sync.Arc.deref, List.append_nil, Option.isSome_some, ↓reduceIte] using hd
      · cases Result.ok_injective h; rfl

/-- Capacity reservation preserves the complete arena representation. -/
theorem arena_reserve_eq {α : Type} {a b : verified_arena.Arena α} {n}
    (h : verified_arena.Arena.reserve a n = ok b) : b = a := by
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
        simp only [hn]
      | some value =>
        obtain ⟨hv, hb⟩ := hs.resolve_left (by simp)
        cases Option.some.inj hv
        obtain ⟨base, hr, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have hd := base_reserve_eq hr
        subst base
        simp only [hb, alloc.sync.Arc.deref]

/-- Reserving capacity preserves every logical arena slot. -/
theorem arena_reserve {α : Type} {a b : verified_arena.Arena α} {n}
    (h : verified_arena.Arena.reserve a n = ok b) : arenaData b = arenaData a :=
  congrArg arenaData (arena_reserve_eq h)

/-- Forking preserves physical arena validity as well as its logical contents. -/
theorem arena_fork_wf {α : Type} {a b : verified_arena.Arena α}
    (hw : ArenaWF a) (h : verified_arena.Arena.fork a = ok b) : ArenaWF b := by
  have hd := arena_fork h
  refine ⟨?_, by rw [hd]; exact hw.bounded⟩
  unfold verified_arena.Arena.fork at h
  simp only [alloc.vec.Vec.is_empty, lift, bind_ok, alloc.sync.Arc.clone] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact hw.base

/-- Freezing a private suffix preserves the representation invariant. -/
theorem arena_freeze_wf {α : Type} {a b : verified_arena.Arena α} {answer}
    (hw : ArenaWF a) (h : verified_arena.Arena.freeze a = ok (answer, b)) : ArenaWF b := by
  have hd := arena_freeze h
  refine ⟨?_, by rw [hd]; exact hw.bounded⟩
  unfold verified_arena.Arena.freeze at h
  simp only [alloc.vec.Vec.is_empty, bind_ok] at h
  split at h
  · cases Result.ok_injective h; exact hw.base
  · split at h
    · cases Result.ok_injective h; exact hw.base
    · obtain ⟨⟨out, back⟩, hm, h⟩ := bind_eq_ok h
      obtain ⟨hn, hs⟩ := arc_mut hm
      cases out with
      | none =>
        cases Result.ok_injective h
        simpa only [hn] using hw.base
      | some value =>
        obtain ⟨hv, hb⟩ := hs.resolve_left (by simp)
        cases Option.some.inj hv
        obtain ⟨⟨base, tail⟩, ha, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        simpa only [hb, alloc.sync.Arc.deref] using base_append_wf hw.base ha

/-- Truncation preserves physical validity on success and on refused rewinds. -/
theorem arena_truncate_wf {α : Type} {a b : verified_arena.Arena α} {n answer}
    (hw : ArenaWF a) (h : verified_arena.Arena.truncate a n = ok (answer, b)) : ArenaWF b := by
  have hd := arena_truncate h hw.base
  refine ⟨?_, ?_⟩
  · unfold verified_arena.Arena.truncate at h
    simp only [lift, bind_ok, storage.Base.impl.len] at h
    split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact hw.base
    · split at h
      · cases Result.ok_injective h; exact hw.base
      · simp only [alloc.vec.Vec.is_empty, bind_ok] at h
        split at h
        · obtain ⟨⟨out, back⟩, hm, h⟩ := bind_eq_ok h
          obtain ⟨hn, hs⟩ := arc_mut hm
          cases out with
          | none =>
            cases Result.ok_injective h
            simpa only [hn] using hw.base
          | some value =>
            obtain ⟨hv, hb⟩ := hs.resolve_left (by simp)
            cases Option.some.inj hv
            obtain ⟨can, _, h⟩ := bind_eq_ok h
            cases can with
            | false =>
              cases Result.ok_injective h
              simpa only [hb] using hw.base
            | true =>
              obtain ⟨base, ht, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              simpa only [hb, alloc.sync.Arc.deref] using (base_truncate_data hw.base ht).2
        · cases Result.ok_injective h; exact hw.base
  · rw [hd]
    cases answer <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_take]
    · exact hw.bounded
    · exact (Nat.min_le_right _ _).trans hw.bounded

/-- Draining preserves physical validity, including the immutable packed prefix. -/
theorem arena_drain_from_wf {α : Type} {a b : verified_arena.Arena α} {n removed}
    (hw : ArenaWF a) (h : verified_arena.Arena.drain_from a n = ok (removed, b)) : ArenaWF b := by
  have hd := arena_drain_from h hw.base
  refine ⟨?_, ?_⟩
  · unfold verified_arena.Arena.drain_from at h
    simp only [lift, bind_ok, storage.Base.impl.len] at h
    split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact hw.base
    · split at h
      · cases Result.ok_injective h; exact hw.base
      · simp only [alloc.vec.Vec.is_empty, bind_ok] at h
        split at h
        · obtain ⟨⟨out, back⟩, hm, h⟩ := bind_eq_ok h
          obtain ⟨hn, hs⟩ := arc_mut hm
          cases out with
          | none =>
            cases Result.ok_injective h
            simpa only [hn] using hw.base
          | some value =>
            obtain ⟨hv, hb⟩ := hs.resolve_left (by simp)
            cases Option.some.inj hv
            obtain ⟨can, _, h⟩ := bind_eq_ok h
            cases can with
            | false =>
              cases Result.ok_injective h
              simpa only [hb] using hw.base
            | true =>
              obtain ⟨⟨_, base⟩, ht, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              simpa only [hb, alloc.sync.Arc.deref] using (base_split_off_data hw.base ht).2.2
        · cases Result.ok_injective h; exact hw.base
  · rw [hd]
    cases removed <;> simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte, List.length_take]
    · exact hw.bounded
    · exact (Nat.min_le_right _ _).trans hw.bounded

end Kernel.Proof.Terms
