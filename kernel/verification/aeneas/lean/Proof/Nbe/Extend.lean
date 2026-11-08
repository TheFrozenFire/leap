import Proof.Nbe.Bridge

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-! ## Vectors -/

theorem vec_index {α : Type} {s : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) s i = ok x) :
    s.val[i.val]? = some x := by
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize] at h
  split at h <;> simp_all

theorem vec_push {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

/-- Writing through a mutable index leaves every other element and adds only the written one. -/
theorem vec_index_mut_mem {α : Type} {s : alloc.vec.Vec α} {i : Usize} {x : α}
    {back : α → alloc.vec.Vec α}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) s i = ok (x, back))
    (y z : α) (hz : z ∈ (back y).val) : z = y ∨ z ∈ s.val := by
  simp only [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at h
  obtain ⟨w, -, h⟩ := bind_eq_ok h
  have h' := Result.ok_injective h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨-, rfl⟩ := h'
  simp only [alloc.vec.Vec.set_val_eq] at hz
  rcases List.mem_or_eq_of_mem_set hz with hz | hz
  · exact Or.inr hz
  · exact Or.inl hz

/-! ## The open-addressing table -/

/-- A packed key is its first component above its second. -/
theorem pack_val {a b : Std.U32} {k : Std.U64} (h : table.pack a b = ok k) :
    k.val = a.val * 2 ^ 32 + b.val := by
  unfold table.pack at h
  have h32 : (32#i32 : Std.I32).toNat = 32 := rfl
  have h32' : ((32#i32 : Std.I32) : Int) = 32 := rfl
  simp only [lift, core.convert.num.FromU64U32.from, bind_ok, HShiftLeft.hShiftLeft,
    UScalar.shiftLeft_IScalar, UScalar.shiftLeft, h32, h32', UScalarTy.numBits] at h
  simp only [show (32 : Int) ≥ 0 by decide, show 32 < 64 by decide, ite_true, bind_ok] at h
  rw [← Result.ok_injective h]
  have ha := a.hBounds; have hb := b.hBounds
  simp only [UScalarTy.numBits, UScalar.val] at ha hb
  rw [UScalar.val_or]
  simp only [UScalar.val]
  have e1 : ((BitVec.setWidth 64 a.bv).shiftLeft 32).toNat = a.bv.toNat * 2 ^ 32 := by
    rw [BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have e2 : (BitVec.setWidth 64 b.bv).toNat = b.bv.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  rw [e1, e2, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hb]

theorem pack_inj {a b a' b' : Std.U32} (h : a.val * 2 ^ 32 + b.val = a'.val * 2 ^ 32 + b'.val) :
    a = a' ∧ b = b' := by
  have hb := b.hBounds; have hb' := b'.hBounds
  simp only [UScalarTy.numBits] at hb hb'
  have h1 : b.val = b'.val := by omega
  have h2 : a.val = a'.val := by omega
  exact ⟨UScalar.eq_of_val_eq h2, UScalar.eq_of_val_eq h1⟩

variable {T : Type} {C : core.marker.Copy T} {D : core.default.Default T}

/-- Inserting into a vacant slot adds exactly the inserted pair. -/
theorem insert_at_has {t t' : table.Table T} {slot key x}
    (h : table.Table.insert_at C D t slot key x = ok t') {k y} (hk : TableHas t' k y) :
    (k = key ∧ y = x) ∨ TableHas t k y := by
  unfold table.Table.insert_at at h
  obtain ⟨⟨i, _⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨-, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨z, back⟩, hm, h⟩ := bind_eq_ok h
  obtain ⟨n, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rcases vec_index_mut_mem hm _ _ hk.1 with he | he
  · simp only [Prod.mk.injEq] at he
    exact Or.inl he
  · exact Or.inr ⟨he, hk.2⟩

theorem probe_loop_found {t : table.Table T} {key mask} :
    ∀ i v, table.Table.probe_loop t key mask i = ok (table.Probe.Found v) → (key, v) ∈ t.slots.val := by
  partial_induct table.Table.probe_loop
  intro loop ih i v h
  obtain ⟨⟨k, w⟩, hi, h⟩ := bind_eq_ok h
  have hi' := vec_index hi
  change (if k = key then _ else _) = _ at h
  split at h
  · rename_i hk
    have := Result.ok_injective h
    cases this
    rw [← hk]
    exact List.mem_of_getElem? hi'
  · split at h
    · simp at h
    · obtain ⟨j, -, h⟩ := bind_eq_ok h
      obtain ⟨j', -, h⟩ := bind_eq_ok h
      exact ih j' v h

private theorem next_nil {α : Type} {it : alloc.vec.into_iter.IntoIter α} (h : it.val = []) :
    alloc.vec.into_iter.IteratorIntoIter.next it = ok (none, it) := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rfl
  · rename_i heq; rw [h] at heq; cases heq

private theorem next_cons {α : Type} {it : alloc.vec.into_iter.IntoIter α} {q : α} {l : List α}
    (h : it.val = q :: l) :
    ∃ it', it'.val = l ∧ alloc.vec.into_iter.IteratorIntoIter.next it = ok (some q, it') := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rename_i heq; rw [h] at heq; cases heq
  · rename_i hd tl heq
    rw [h] at heq
    simp only [List.cons.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨_, alloc.vec.Vec.from_val _ _, rfl⟩

/-- Every occupied slot of a grown table was occupied by the same pair before. -/
theorem grow_loop0_has (old : List (Std.U64 × T)) :
    ∀ (l : List (Std.U64 × T)) (iter : alloc.vec.into_iter.IntoIter (Std.U64 × T))
      (t t' : table.Table T) mask, iter.val = l →
      (∀ p ∈ l, p ∈ old) → (∀ p ∈ t.slots.val, p.1 ≠ table.EMPTY → p ∈ old) →
      table.Table.grow_loop0 C D iter t mask = ok t' →
      ∀ p ∈ t'.slots.val, p.1 ≠ table.EMPTY → p ∈ old := by
  intro l
  induction l with
  | nil =>
    intro iter t t' mask hl _ ht h
    rw [table.Table.grow_loop0, next_nil hl] at h
    simp only [bind_ok] at h
    cases Result.ok_injective h
    exact ht
  | cons q l ih =>
    intro iter t t' mask hl hit ht h
    obtain ⟨it', hit', hn⟩ := next_cons hl
    rw [table.Table.grow_loop0, hn] at h
    simp only [bind_ok] at h
    change (if (q.1 != table.EMPTY) = true then _ else _) = _ at h
    have hq : q ∈ old := hit q (by simp)
    have hl' : ∀ p ∈ l, p ∈ old := fun p hp => hit p (by simp [hp])
    split at h
    · obtain ⟨i, -, h⟩ := bind_eq_ok h
      obtain ⟨j, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨z, back⟩, hm, h⟩ := bind_eq_ok h
      refine ih it' _ _ mask hit' hl' ?_ h
      intro p hp hpe
      rcases vec_index_mut_mem hm _ _ hp with he | he
      · rw [he]; exact hq
      · exact ht p he hpe
    · exact ih it' _ _ mask hit' hl' ht h

theorem grow_has {t t' : table.Table T} (h : table.Table.grow C D t = ok t') {k y}
    (hk : TableHas t' k y) : TableHas t k y := by
  unfold table.Table.grow at h
  obtain ⟨n, -, h⟩ := bind_eq_ok h
  obtain ⟨m, -, h⟩ := bind_eq_ok h
  obtain ⟨size, -, h⟩ := bind_eq_ok h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  simp only [core.mem.replace] at h
  obtain ⟨i3, -, h⟩ := bind_eq_ok h
  obtain ⟨i4, -, h⟩ := bind_eq_ok h
  obtain ⟨i5, -, h⟩ := bind_eq_ok h
  obtain ⟨i6, -, h⟩ := bind_eq_ok h
  obtain ⟨mask, -, h⟩ := bind_eq_ok h
  obtain ⟨iter, hi, h⟩ := bind_eq_ok h
  simp only [alloc.vec.IntoIteratorVec.into_iter] at hi
  cases Result.ok_injective hi
  have hv' : ∀ p ∈ v.val, p.1 = table.EMPTY := by
    have hs := alloc.vec.from_elem_spec (BuiltinClone _) (table.EMPTY, t.filler) size rfl
    rw [hv] at hs
    simp only [WP.spec_ok] at hs
    intro p hp
    rw [hs.1] at hp
    simp only [List.mem_replicate] at hp
    rw [hp.2]
  refine ⟨grow_loop0_has t.slots.val _ _ _ _ mask rfl (fun p hp => hp) ?_ h _ hk.1 hk.2, hk.2⟩
  intro p hp hpe
  exact absurd (hv' p hp) hpe

/-- A probe finds only stored pairs, and its possible growth keeps exactly the stored pairs. -/
theorem probe_has {t t' : table.Table T} {key p} (h : table.Table.probe C D t key = ok (p, t')) :
    (∀ k y, TableHas t' k y → TableHas t k y) ∧
      ∀ v, p = table.Probe.Found v → TableHas t' key v := by
  unfold table.Table.probe at h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  have hne : key ≠ table.EMPTY := by
    simp only [massert] at hu
    split at hu
    · rename_i hk
      exact bne_iff_ne.mp hk
    · simp at hu
  obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
  obtain ⟨mask, -, h⟩ := bind_eq_ok h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  obtain ⟨p', hp, h⟩ := bind_eq_ok h
  have h' := Result.ok_injective h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨rfl, rfl⟩ := h'
  have hsub : ∀ k y, TableHas t1 k y → TableHas t k y := by
    split at ht1
    · exact fun k y hk => grow_has ht1 hk
    · cases Result.ok_injective ht1; exact fun k y hk => hk
  refine ⟨hsub, fun v hv => ?_⟩
  subst hv
  exact ⟨probe_loop_found _ _ hp, hne⟩

/-! ## Environment extension -/

/-- A successful declaration reader is the environment's declaration lookup. -/
theorem view_decl_get {view : nbe.View} {n : Std.U32} {d : env.Decl}
    (h : nbe.View.decl view n = ok (.Ok d)) : env.Environment.get view.env n = ok (.Ok d) := by
  unfold nbe.View.decl at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  cases r with
  | Ok v =>
    cases Result.ok_injective h
    exact hr
  | Err e =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h

/-- A store id is the length it was issued at. -/
theorem id_val {n : Std.Usize} {i : Std.U32} (h : nbe.id n = ok i) : i.val = n.val := by
  unfold nbe.id at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  have hs := core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec n
  rw [hr, WP.spec_ok] at hs
  cases r with
  | Err => simp at h
  | Ok j =>
    simp only at h
    obtain ⟨s1, _, h⟩ := bind_eq_ok h
    obtain ⟨u, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    by_cases hn : n.val ≤ U32.max
    · obtain ⟨x, hx, hv⟩ := hs.1 hn
      cases hx
      exact hv
    · cases hs.2 (by omega)

/-- Successful id allocation leaves room below both reserved upper ids. -/
theorem id_lt_stuck {n : Std.Usize} {i : Std.U32} (h : nbe.id n = ok i) :
    i.val < U32.max - 1 := by
  unfold nbe.id at h
  obtain ⟨r, _, h⟩ := bind_eq_ok h
  cases r with
  | Err => simp at h
  | Ok j =>
    obtain ⟨stuck, hstuck, h⟩ := bind_eq_ok h
    obtain ⟨u, hu, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hsub := UScalar.sub_equiv core.num.U32.MAX 1#u32
    unfold nbe.STUCK at hstuck
    rw [hstuck] at hsub
    have hst : stuck.val = U32.max - 1 := by
      simpa [core.num.U32.MAX, U32.max, U32.rMax, U32.numBits] using hsub.2.1
    simp only [massert] at hu
    split at hu
    · rename_i hlt
      change i.val < stuck.val at hlt
      rwa [hst] at hlt
    · simp at hu

/-- An environment reading is its node's: the node's substitution reads as the
environment's, and its length counts the environment's cells. -/
theorem EnvRep.node {R : Rd} {env : nbe.EnvId} {σ : CEnv} (h : EnvRep R env σ) :
    ∃ n, R.envAt env = some n ∧ R.SubstReads n.subst σ.subst ∧ n.len.val = σ.cells.length := by
  cases h with
  | root he _ hl hs => exact ⟨_, he, hs, by simp [CEnv.cells, hl]⟩
  | cons he _ hl hs => exact ⟨_, he, hs, by simp [CEnv.cells, hl]⟩
  | frame he _ _ _ hs hl => exact ⟨_, he, hs, hl.symm⟩

/-- The reading of an environment node whose parent reads as `σ`, holding a value that reads as `a`. -/
theorem EnvRep.push {R : Rd} {e parent : nbe.EnvId} {node pnode : Rd.EnvCore} {σ : CEnv} {v : nbe.V}
    {a : CVal} (he : R.envAt e = some node) (hp : R.envAt parent = some pnode)
    (hpar : node.parent = parent) (hval : node.value = v) (hf : node.frame = nbe.NONE)
    (hl : node.len.val = pnode.len.val + 1) (hs : node.subst = pnode.subst)
    (hσ : EnvRep R parent σ) (ha : ReadsVal R v a) : EnvRep R e (σ.push a) := by
  obtain ⟨n, hn, hsub, hlen⟩ := hσ.node
  rw [hp] at hn
  cases hn
  obtain ⟨g, cells⟩ := σ
  refine .cons he hf ?_ (hs ▸ hsub) (hval ▸ ha) (hpar ▸ hσ)
  rw [hl, hlen]

/-- The contract of the generated `extend`. -/
theorem extend_spec (names : verified_arena.Arena env.NameKey) : ExtendSpec names := by
  intro self env a env' self' σ ca hok h henv ha
  unfold nbe.Engine.extend at h
  obtain ⟨key, hkey, h⟩ := bind_eq_ok h
  have hkv := pack_val hkey
  obtain ⟨⟨p, t⟩, hp, h⟩ := bind_eq_ok h
  obtain ⟨hsub, hfound⟩ := probe_has hp
  change (match p with
    | table.Probe.Found e => _
    | table.Probe.Vacant slot => _) = _ at h
  split at h
  · rename_i e
    have h' := Result.ok_injective h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    have hx : StoreExtends (Rd.ofEngine names self)
        (Rd.ofEngine names { self with s := { self.s with extended := t } }) :=
      ⟨Spec.ArenaExtends.refl _, Spec.ArenaExtends.refl _, fun _ _ h => h, fun _ _ h => h,
        fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
        fun _ _ h => h, fun _ _ h => h, .refl _⟩
    refine ⟨hx, fun k e' hk => hok k e' (hsub k e' hk), ?_, rfl, rfl, _, _, rfl,
      fun _ _ h => h, fun i x hi hle => absurd (List.getElem?_eq_some_iff.mp hi).1 (by omega),
      fun k e' hk => Or.inl (hsub k e' hk), Or.inl ⟨key, hkv, hsub key e (hfound e rfl)⟩⟩
    obtain ⟨parent, value, node, pnode, hk, hn, hpn, hpar, hval, hf, hl, hs⟩ :=
      hok key e (hsub key e (hfound e rfl))
    obtain ⟨rfl, rfl⟩ := pack_inj (hkv.symm.trans hk)
    exact (EnvRep.push hn hpn hpar hval hf hl hs henv ha).mono hx
  · rename_i slot
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    simp only [lift] at hi
    cases Result.ok_injective hi
    obtain ⟨p1, hp1, h⟩ := bind_eq_ok h
    have hp1' := vec_index hp1
    rw [U32.cast_Usize_val_eq] at hp1'
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    have hi2' := id_val hi2
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    have hi3' : i3.val = p1.len.val + 1 := by
      have := UScalar.add_equiv p1.len 1#u32
      rw [hi3] at this
      simpa using this.2.1
    obtain ⟨i4, -, h⟩ := bind_eq_ok h
    obtain ⟨i5, -, h⟩ := bind_eq_ok h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    have hv' := vec_push hv
    obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
    have h' := Result.ok_injective h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    have hlen : i2.val = self.s.envs.val.length := by
      rw [hi2']; rfl
    have henvs : ∀ (j : Nat) x, self.s.envs.val[j]? = some x → v.val[j]? = some x := by
      intro j x hj
      rw [hv', List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]
      exact hj
    have hx : StoreExtends (Rd.ofEngine names self)
        (Rd.ofEngine names { self with s := { self.s with envs := v, extended := t1 } }) := by
      refine ⟨Spec.ArenaExtends.refl _, Spec.ArenaExtends.refl _, fun _ _ h => h, ?_,
        fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
        fun _ _ h => h, fun _ _ h => h, .refl _⟩
      intro e x he
      simp only [Rd.envAt] at he ⊢
      obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp he
      rw [henvs _ _ hn]; rfl
    have hnew : (Rd.ofEngine names { self with s := { self.s with envs := v, extended := t1 } }).envAt
        i2 = some ⟨env, a, i3, p1.subst, nbe.NONE⟩ := by
      simp only [Rd.envAt]
      rw [hlen, hv', List.getElem?_concat_length]; rfl
    have hpar : (Rd.ofEngine names { self with s := { self.s with envs := v, extended := t1 } }).envAt
        env = some ⟨p1.parent, p1.value, p1.len, p1.subst, p1.frame⟩ := by
      simp only [Rd.envAt]
      rw [henvs _ _ hp1']; rfl
    refine ⟨hx, ?_, ?_, rfl, rfl, _, _, rfl, henvs, ?_, ?_, Or.inr hlen⟩
    · intro k e hk
      rcases insert_at_has ht1 hk with ⟨rfl, rfl⟩ | hk
      · exact ⟨env, a, _, _, hkv, hnew, hpar, rfl, rfl, rfl, by simp [hi3'], rfl⟩
      · obtain ⟨parent, value, node, pnode, hk, hn, hpn, hpa, hva, hf, hl, hs⟩ :=
          hok k e (hsub k e hk)
        exact ⟨parent, value, node, pnode, hk, hx.envs _ _ hn, hx.envs _ _ hpn, hpa, hva, hf, hl, hs⟩
    · exact EnvRep.push hnew hpar rfl rfl rfl (by simp [hi3']) rfl (henv.mono hx) (ha.mono hx)
    · intro j x hj hle
      rw [hv'] at hj
      have hjl : j = self.s.envs.val.length := by
        have := (List.getElem?_eq_some_iff.mp hj).1
        simp at this; omega
      subst hjl
      rw [List.getElem?_concat_length] at hj
      cases hj
      refine ⟨rfl, by rw [← hlen]; exact id_lt_stuck hi2, by rw [hlen], rfl, rfl, rfl, rfl, fun h0 => ?_⟩
      have := congrArg UScalar.val h0
      simp [hi3'] at this
    · intro k e' hk
      rcases insert_at_has ht1 hk with ⟨rfl, rfl⟩ | hk
      · exact Or.inr ⟨hkv, rfl⟩
      · exact Or.inl (hsub k e' hk)

end Kernel.Proof.Nbe
