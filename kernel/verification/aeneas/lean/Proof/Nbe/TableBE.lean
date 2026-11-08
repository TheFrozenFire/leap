import Proof.Nbe.Extend

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

variable {T : Type} {C : core.marker.Copy T} {D : core.default.Default T}

/-- Successful table reads of non-sentinel keys return occupied pairs. -/
theorem table_get_loop_has (t : table.Table T) (key : U64) (mask : Usize)
    (hne : key ≠ table.EMPTY) : ∀ i v,
    table.Table.get_loop t key mask i = ok (some v) → TableHas t key v := by
  partial_induct table.Table.get_loop
  intro loop ih i v h
  obtain ⟨⟨k, w⟩, hi, h⟩ := bind_eq_ok h
  obtain ⟨step, hs, h⟩ := bind_eq_ok h
  split at hs
  · rename_i hk
    cases Result.ok_injective hs
    cases Result.ok_injective h
    exact ⟨hk ▸ List.mem_of_getElem? (vec_index hi), hne⟩
  · split at hs
    · cases Result.ok_injective hs
      cases Result.ok_injective h
    · obtain ⟨j, hj, hs⟩ := bind_eq_ok hs
      obtain ⟨j', hj', hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      exact ih _ _ h

/-- Successful table reads of non-sentinel keys are covered by the cache invariant. -/
theorem table_get_has {t : table.Table T} {key v}
    (hne : key ≠ table.EMPTY) (h : table.Table.get C D t key = ok (some v)) :
    TableHas t key v := by
  unfold table.Table.get at h
  split at h
  · cases Result.ok_injective h
  · obtain ⟨mask, hm, h⟩ := bind_eq_ok h
    obtain ⟨home, hh, h⟩ := bind_eq_ok h
    exact table_get_loop_has t key mask hne home v h

/-- The overwrite search stops at a slot holding the requested key. -/
theorem table_insert_loop_key (t : table.Table T) (key : U64) (mask : Usize) :
    ∀ i j, table.Table.insert_loop t key mask i = ok j → ∃ value,
      t.slots.val[j.val]? = some (key, value) := by
  partial_induct table.Table.insert_loop
  intro loop ih i j h
  obtain ⟨⟨k, w⟩, hi, h⟩ := bind_eq_ok h
  change (if (k != key) = true then _ else _) = _ at h
  split at h
  · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    exact ih _ _ h
  · rename_i hk
    cases Result.ok_injective h
    have hk : k = key := by simpa only [bne_iff_ne, not_not] using hk
    exact ⟨w, hk ▸ vec_index hi⟩

/-- Every occupied pair after insertion is the inserted pair or an old pair. -/
theorem table_insert_has {t t' : table.Table T} {key x}
    (h : table.Table.insert C D t key x = ok t') {k y} (hk : TableHas t' k y) :
    (k = key ∧ y = x) ∨ TableHas t k y := by
  unfold table.Table.insert at h
  obtain ⟨⟨p, t1⟩, hp, h⟩ := bind_eq_ok h
  have hsub := (probe_has hp).1
  cases p with
  | Vacant slot =>
    exact (insert_at_has (C := C) (D := D) h hk).elim Or.inl (fun hh => Or.inr (hsub _ _ hh))
  | Found old =>
    obtain ⟨mask, hm, h⟩ := bind_eq_ok h
    obtain ⟨home, hh, h⟩ := bind_eq_ok h
    obtain ⟨j, hj, h⟩ := bind_eq_ok h
    obtain ⟨⟨⟨key1, old1⟩, back⟩, hmut, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have he : key1 = key := by
      obtain ⟨value, hv⟩ := table_insert_loop_key t1 key mask home j hj
      have hr : t1.slots.val[j.val]? = some (key1, old1) := by
        simp only [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at hmut
        obtain ⟨pair, hpair, ht⟩ := bind_eq_ok hmut
        have hp : t1.slots.val[j.val]? = some pair := by
          simp only [alloc.vec.Vec.index_usize] at hpair
          split at hpair <;> simp_all
        have hfst := congrArg (fun p => p.1) (Result.ok_injective ht)
        change pair = (key1, old1) at hfst
        rw [hfst] at hp
        exact hp
      rw [hv] at hr
      exact (Prod.mk.inj (Option.some.inj hr)).1.symm
    rcases vec_index_mut_mem hmut _ _ hk.1 with hnew | hold
    · simp only [Prod.mk.injEq] at hnew
      exact Or.inl ⟨hnew.1.trans he, hnew.2⟩
    · exact Or.inr (hsub _ _ ⟨hold, hk.2⟩)

end Kernel.Proof.Nbe
