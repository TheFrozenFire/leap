import Proof.Nbe.Extend

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- A zero-length table has no occupied slot, so skipping its clear is sound. -/
def TableClearable {α : Type} (t : table.Table α) : Prop :=
  t.len = 0#usize → ∀ k x, ¬ TableHas t k x

/-- The table consistency used by the store reset. Hash maps and vectors are cleared unconditionally. -/
structure StoreClearable (s : nbe.Store) : Prop where
  infer : TableClearable s.infer
  eval : TableClearable s.eval
  equal : ∀ (i : Nat) (hi : i < 2), TableClearable (s.equal.val[i]'(by simpa using hi))
  checked : TableClearable s.checked
  consts : TableClearable s.consts
  constInfer : TableClearable s.const_infer
  vars : TableClearable s.vars
  heads : TableClearable s.heads
  apps : TableClearable s.apps
  extended : TableClearable s.extended
  frameIds : TableClearable s.frame_ids

variable {T : Type} {C : core.marker.Copy T} {D : core.default.Default T}

/-- Rehashing keeps the occupied-slot counter. -/
theorem grow_loop0_len (mask : Usize) : ∀ iter (t : table.Table T) t',
    table.Table.grow_loop0 C D iter t mask = ok t' → t'.len = t.len := by
  partial_induct table.Table.grow_loop0
  intro loop ih iter t t' h
  obtain ⟨⟨o, iter'⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; rfl
  | some p =>
    change (if (p.1 != table.EMPTY) = true then _ else _) = _ at h
    split at h
    · obtain ⟨i, _, h⟩ := bind_eq_ok h
      obtain ⟨j, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨old, back⟩, _, h⟩ := bind_eq_ok h
      have he := ih _ _ _ h
      exact he
    · exact ih _ _ _ h

/-- Growing a table keeps its occupied-slot counter. -/
theorem grow_len {t t' : table.Table T} (h : table.Table.grow C D t = ok t') :
    t'.len = t.len := by
  unfold table.Table.grow at h
  iterate 4 obtain ⟨x, _, h⟩ := bind_eq_ok h
  simp only [core.mem.replace] at h
  iterate 6 obtain ⟨x, _, h⟩ := bind_eq_ok h
  have he := grow_loop0_len (C := C) (D := D) _ _ _ _ h
  exact he

/-- Rehashing a consistent table preserves its zero-counter guarantee. -/
theorem TableClearable.grow {t t' : table.Table T} (ready : TableClearable t)
    (h : table.Table.grow C D t = ok t') : TableClearable t' := by
  intro hz k v hv
  exact ready ((grow_len h).symm.trans hz) k v (grow_has h hv)

/-- Probing keeps the occupied-slot counter, including a possible rehash. -/
theorem probe_len {t t' : table.Table T} {key p}
    (h : table.Table.probe C D t key = ok (p, t')) : t'.len = t.len := by
  unfold table.Table.probe at h
  obtain ⟨u, _, h⟩ := bind_eq_ok h
  obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
  iterate 3 obtain ⟨x, _, h⟩ := bind_eq_ok h
  have he := Result.ok_injective h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  split at ht1
  · exact grow_len ht1
  · cases Result.ok_injective ht1; rfl

/-- A probe preserves table consistency. -/
theorem TableClearable.probe {t t' : table.Table T} {key p} (ready : TableClearable t)
    (h : table.Table.probe C D t key = ok (p, t')) : TableClearable t' := by
  intro hz k v hv
  exact ready ((probe_len h).symm.trans hz) k v ((probe_has h).1 k v hv)

/-- Inserting at a vacant slot returns a positive occupied-slot counter. -/
theorem insert_at_len_pos {t t' : table.Table T} {slot key x}
    (h : table.Table.insert_at C D t slot key x = ok t') : 0 < t'.len.val := by
  unfold table.Table.insert_at at h
  iterate 3 obtain ⟨a, _, h⟩ := bind_eq_ok h
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  change 0 < n.val
  have spec := UScalar.add_equiv t.len 1#usize
  rw [hn] at spec
  have he := spec.2.1
  change n.val = t.len.val + 1 at he
  omega

/-- Insertion at a vacant slot establishes the zero-counter guarantee. -/
theorem TableClearable.insert_at {t t' : table.Table T} {slot key x}
    (h : table.Table.insert_at C D t slot key x = ok t') : TableClearable t' := by
  intro hz
  have hp := insert_at_len_pos h
  rw [hz] at hp
  exact (Nat.not_lt_zero _ hp).elim

/-- Inserting or overwriting an entry preserves physical table consistency. -/
theorem TableClearable.insert {t t' : table.Table T} {key x} (ready : TableClearable t)
    (h : table.Table.insert C D t key x = ok t') : TableClearable t' := by
  unfold table.Table.insert at h
  obtain ⟨⟨p, t1⟩, hp, h⟩ := bind_eq_ok h
  cases p with
  | Vacant slot => exact TableClearable.insert_at (C := C) (D := D) h
  | Found old =>
    iterate 4 obtain ⟨a, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    intro hz
    exact (ready ((probe_len hp).symm.trans hz) key old
      ((probe_has hp).1 key old ((probe_has hp).2 old rfl))).elim

/-- Clearing a consistent table removes every occupied slot. -/
theorem table_clear_empty {α : Type} {copy : core.marker.Copy α} {default : core.default.Default α}
    {t t' : table.Table α} (hr : TableClearable t)
    (h : table.Table.clear copy default t = ok t') : ∀ k x, ¬ TableHas t' k x := by
  unfold table.Table.clear at h
  split at h
  · obtain ⟨⟨slice, back⟩, hs, h⟩ := bind_eq_ok h
    obtain ⟨filled, hf, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    cases Result.ok_injective hs
    have spec := core.slice.Slice.fill.spec (BuiltinClone (U64 × α)) t.slots.slice (table.EMPTY, t.filler) (by simp [BuiltinClone, WP.spec_ok])
    rw [hf, WP.spec_ok] at spec
    intro k x ⟨hm, hn⟩
    have hm : (k, x) ∈ filled.val := hm
    rw [spec.2] at hm
    have heq := List.eq_of_mem_replicate hm
    exact hn (congrArg Prod.fst heq)
  · cases Result.ok_injective h
    apply hr
    scalar_tac

/-- Clearing a consistent table preserves its physical consistency. -/
theorem TableClearable.clear {t t' : table.Table T} (ready : TableClearable t)
    (h : table.Table.clear C D t = ok t') : TableClearable t' :=
  fun _ => table_clear_empty ready h

/-- A default table is empty and physically consistent. -/
theorem TableClearable.default {t : table.Table T}
    (h : table.Table.Insts.CoreDefaultDefault.default C D = ok t) : TableClearable t := by
  unfold table.Table.Insts.CoreDefaultDefault.default at h
  obtain ⟨x, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  simp [TableClearable, TableHas, alloc.vec.Vec.new]

/-- The generated environment interner preserves every table's physical consistency. -/
theorem extend_clearable {self self' : nbe.Engine} {parent value env}
    (ready : StoreClearable self.s) (call : nbe.Engine.extend self parent value = ok (env, self')) :
    StoreClearable self'.s := by
  unfold nbe.Engine.extend at call
  obtain ⟨key, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨p, t⟩, hp, call⟩ := bind_eq_ok call
  cases p with
  | Found old =>
    cases Result.ok_injective call
    exact { ready with extended := ready.extended.probe hp }
  | Vacant slot =>
    iterate 7 obtain ⟨a, _, call⟩ := bind_eq_ok call
    obtain ⟨t', ht, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact { ready with extended := TableClearable.insert_at ht }

end Kernel.Proof.Nbe
