import Probe.Contracts

/-!
# Pure Data-Structure, Universe-Store, and `StoreInv` Extension Helpers

Complete 0-sorry specifications for:
- `bind_eq_ok`, `Vec.{index, index_mut, push, from_elem}`, `PartialEqArray.{eq, ne}`
- `table.pack`, `table.words`, `Table.{get, probe, insert_at, grow, insert}`, `Lossy.{get, insert}`
- `EnvIndex.probe` (`Found` soundness without any `EnvIndex` invariant)
- In-memory universe arena (`try_get`, `get`, `push`, `len`),
  `verified_level_store.{fits, same, intern, make_max, make_imax}`,
  `verified_level_scope.allowed`, `verified_universe.definitely_positive`
- `RepR.restrict` (backward restriction for existing handles under `StoreExtends`)
-/

namespace Probe

open Aeneas Aeneas.Std Result
open Metalean
open Metalean.Checker.Value

/-! ### Core monad and container extraction helpers -/

unseal Result in
theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : (do let a ← x; f a) = Result.ok y) : ∃ a, x = Result.ok a ∧ f a = Result.ok y := by
  cases x using Result.cases with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k =>
    change Aeneas.Std.bind (Result.vis i k) f = Result.ok y at h
    exact (vis_not_ok ((bind_vis i k f).symm.trans h)).elim
  | div =>
    change Aeneas.Std.bind Result.div f = Result.ok y at h
    exact (div_not_ok ((bind_div f).symm.trans h)).elim

unseal Result in
theorem admissible_eq_ok {α : Type} (y : α) (P : Prop) :
    @Lean.Order.admissible (Result α) inferInstance (fun r => r = Result.ok y → P) :=
  fun _ hc h hs => h _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem hc hs) rfl

theorem massert_eq_ok {b : Bool} {u : Unit} (h : massert b = Result.ok u) : b = true := by
  cases b
  · simp [massert] at h
  · rfl

theorem list_mem_set {α : Type} {l : List α} {i : Nat} {a x : α}
    (h : x ∈ l.set i a) : x = a ∨ x ∈ l := by
  induction l generalizing i with
  | nil => simp at h
  | cons y ys ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at h
      rcases h with rfl | hm
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem y hm)
    | succ j =>
      simp only [List.set_cons_succ, List.mem_cons] at h
      rcases h with rfl | hm
      · exact Or.inr (List.mem_cons_self ..)
      · rcases ih hm with rfl | hm'
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem y hm')

theorem slice_index_usize_eq_ok {T : Type} {s : Slice T} {i : Usize} {x : T}
    (h : Slice.index_usize s i = Result.ok x) :
    ∃ (hi : i.val < s.val.length), s.val[i.val]'hi = x := by
  unfold Slice.index_usize at h
  have heq_get : s[i]? = s.val[i.val]? := rfl
  rw [heq_get] at h
  cases hget : s.val[i.val]? with
  | none => simp [hget] at h
  | some y =>
    rw [hget] at h
    have hi : i.val < s.val.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
    have hy := Result.ok_injective h
    rw [List.getElem?_eq_getElem hi] at hget
    exact ⟨hi, (Option.some.inj hget).trans hy⟩

theorem vec_index_eq_ok {T : Type} {v : alloc.vec.Vec T} {i : Usize} {x : T}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = Result.ok x) :
    ∃ (hi : i.val < v.val.length), v.val[i.val]'hi = x :=
  slice_index_usize_eq_ok h

theorem vec_index_mut_eq_ok {T : Type} {v : alloc.vec.Vec T} {i : Usize}
    {x : T} {back : T → alloc.vec.Vec T}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = Result.ok (x, back)) :
    ∃ (hi : i.val < v.val.length),
      v.val[i.val]'hi = x ∧
      ∀ y : T, (back y).val = v.val.set i.val y := by
  unfold alloc.vec.Vec.index_mut core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index_mut
    Slice.index_mut_usize at h
  obtain ⟨⟨z, b0⟩, hz, hrest⟩ := bind_eq_ok h
  obtain ⟨w, hw, hb0⟩ := bind_eq_ok hz
  obtain ⟨hi, hget⟩ := slice_index_usize_eq_ok hw
  have hzb := Result.ok_injective hb0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzb
  have hrest' := Result.ok_injective hrest
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrest'
  exact ⟨hi, hget, fun y => Slice.set_val_eq v.slice i y⟩

theorem vec_push_eq_ok {T : Type} {v v' : alloc.vec.Vec T} {x : T}
    (h : alloc.vec.Vec.push v x = Result.ok v') :
    v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · have heq := Result.ok_injective h
    subst heq; simp [List.concat_eq_append]
  · simp at h

theorem mapM_with_length_mem {T : Type} {f : T → Result T} {P : T → Prop} :
    ∀ {l : List T} {l' : { xs : List T // xs.length = l.length }},
    (∀ x ∈ l, ∀ y, f x = Result.ok y → P y) →
    List.mapM_with_length f l = Result.ok l' → ∀ y ∈ l'.val, P y := by
  intro l
  induction l with
  | nil =>
    intro l' _ h
    simp only [List.mapM_with_length] at h
    have hl' := Result.ok_injective h
    rw [← hl']; intro y hy; cases hy
  | cons a xs ih =>
    intro l' hf h
    rw [List.mapM_with_length] at h
    obtain ⟨bs, hbs, h⟩ := bind_eq_ok h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    have hl' := Result.ok_injective (by simpa [pure, Pure.pure] using h)
    rw [← hl']; intro y hy
    rcases List.mem_cons.mp hy with hyeq | hy'
    · rw [hyeq]; exact hf a (List.mem_cons_self ..) b hb
    · exact ih (fun x hx => hf x (List.mem_cons_of_mem a hx)) hbs y hy'

theorem vec_from_elem_eq_ok {T : Type} {inst : core.clone.Clone T} {x : T} {n : Usize}
    {v : alloc.vec.Vec T} {P : T → Prop}
    (hclone : ∀ y, inst.clone x = Result.ok y → P y)
    (h : alloc.vec.from_elem inst x n = Result.ok v) :
    ∀ y ∈ v.val, P y := by
  unfold alloc.vec.from_elem List.clone at h
  obtain ⟨l, hl, hv⟩ := bind_eq_ok h
  have hv' := Result.ok_injective hv; subst hv'
  intro y hy
  exact mapM_with_length_mem (fun a ha y hy => by
    rw [List.eq_of_mem_replicate ha] at hy; exact hclone y hy) hl y (by simpa using hy)

theorem array_u32_eq_ok {a b : Std.Array U32 2#usize} {r : Bool}
    (h : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 a b = Result.ok r) :
    r = true ↔ a = b := by
  unfold core.array.equality.PartialEqArray.eq at h
  have hal : a.val.length = 2 := a.property
  have hbl : b.val.length = 2 := b.property
  rcases ha : a.val with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp [ha] at hal
  rcases hb : b.val with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp [hb] at hbl
  have hl : a.length = b.length := by simp [Std.Array.length, ha, hb]
  rw [ite_eq_left_iff.mpr (fun hn => absurd hl hn), ha, hb] at h
  simp only [List.zip_cons_cons, List.zip_nil_right, List.allM] at h
  obtain ⟨c0, hc0, h⟩ := bind_eq_ok h
  have hc0_eq : c0 = decide (a0 = b0) := by
    obtain ⟨n0, hn0, hc0⟩ := bind_eq_ok hc0
    have hn0' : decide (a0 ≠ b0) = n0 := Result.ok_injective (by
      simpa [liftFun2, core.cmp.impls.PartialEqU32.ne] using hn0)
    have hc0' := Result.ok_injective hc0
    rw [← hc0', ← hn0']
    by_cases h0 : a0 = b0 <;> simp [h0]
  subst hc0_eq
  by_cases h0 : a0 = b0
  · subst h0
    simp only [decide_true] at h
    obtain ⟨c1, hc1, h⟩ := bind_eq_ok h
    have hc1_eq : c1 = decide (a1 = b1) := by
      obtain ⟨n1, hn1, hc1⟩ := bind_eq_ok hc1
      have hn1' : decide (a1 ≠ b1) = n1 := Result.ok_injective (by
        simpa [liftFun2, core.cmp.impls.PartialEqU32.ne] using hn1)
      have hc1' := Result.ok_injective hc1
      rw [← hc1', ← hn1']
      by_cases h1 : a1 = b1 <;> simp [h1]
    subst hc1_eq
    by_cases h1 : a1 = b1
    · subst h1
      simp only [decide_true, pure, Pure.pure] at h
      have hr : r = true := (Result.ok_injective h).symm
      subst hr
      exact ⟨fun _ => Std.Array.ext_iff.mpr (by rw [ha, hb]), fun _ => rfl⟩
    · simp only [decide_eq_false h1, pure, Pure.pure] at h
      have hr : r = false := (Result.ok_injective h).symm
      subst hr
      exact ⟨(fun ht => by cases ht), (fun heq => False.elim (h1 (by have h' := congrArg (fun x : Std.Array U32 2#usize => x.val) heq; rw [ha, hb] at h'; exact (List.cons.inj (List.cons.inj h').2).1)))⟩
  · simp only [decide_eq_false h0, pure, Pure.pure] at h
    have hr : r = false := (Result.ok_injective h).symm
    subst hr
    exact ⟨(fun ht => by cases ht), (fun heq => False.elim (h0 (by have h' := congrArg (fun x : Std.Array U32 2#usize => x.val) heq; rw [ha, hb] at h'; exact (List.cons.inj h').1)))⟩

theorem array_u32_ne_ok {a b : Std.Array U32 2#usize} {r : Bool}
    (h : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU32 a b = Result.ok r) :
    r = true ↔ a ≠ b := by
  unfold core.array.equality.PartialEqArray.ne at h
  obtain ⟨r', hr', hnot⟩ := bind_eq_ok h
  have hiff := array_u32_eq_ok hr'
  have hr := Result.ok_injective hnot
  subst hr
  cases r' <;> simp_all

/-! ### `table.pack` and `table.words` -/

theorem u64_shl_32 (x : U64) :
    (x <<< 32#i32) = Result.ok (UScalar.mk (ty := .U64) (x.bv <<< 32)) := by
  change UScalar.shiftLeft_IScalar x 32#i32 = _
  unfold UScalar.shiftLeft_IScalar UScalar.shiftLeft
  have h0 : (32#i32).val ≥ 0 := by scalar_tac
  have h1 : (32#i32).toNat < (UScalarTy.U64).numBits := by simp [UScalarTy.numBits]
  have h2 : (32#i32).toNat = 32 := by scalar_tac
  simp only [h0, h1, ↓reduceIte]
  rfl

theorem u64_shr_32 (x : U64) :
    (x >>> 32#i32) = Result.ok (UScalar.mk (ty := .U64) (x.bv >>> 32)) := by
  change UScalar.shiftRight_IScalar x 32#i32 = _
  unfold UScalar.shiftRight_IScalar UScalar.shiftRight
  have h0 : (32#i32).val ≥ 0 := by scalar_tac
  have h1 : (32#i32).toNat < (UScalarTy.U64).numBits := by simp [UScalarTy.numBits]
  have h2 : (32#i32).toNat = 32 := by scalar_tac
  simp only [h0, h1, ↓reduceIte]
  rfl

private theorem bv_pack_hi (a b : BitVec 32) :
    BitVec.truncate 32 (((BitVec.zeroExtend 64 a <<< 32) ||| BitVec.zeroExtend 64 b) >>> 32) = a := by
  bv_decide

private theorem bv_pack_lo (a b : BitVec 32) :
    BitVec.truncate 32 ((BitVec.zeroExtend 64 a <<< 32) ||| BitVec.zeroExtend 64 b) = b := by
  bv_decide

theorem uscalar_eq_of_bv {ty : UScalarTy} {x y : UScalar ty} (h : x.bv = y.bv) : x = y := by
  cases x; cases y; congr

theorem table_words_pack (a b : U32) {k : U64} (h : Kernel.table.pack a b = Result.ok k) :
    Kernel.table.words k = Result.ok (Std.Array.make 2#usize [a, b]) := by
  unfold Kernel.table.pack at h
  simp only [core.convert.num.FromU64U32.from, lift, u64_shl_32, bind_ok] at h
  have hk := Result.ok_injective h; subst hk
  unfold Kernel.table.words
  simp only [lift, u64_shr_32, bind_ok]
  congr 1
  apply Std.Array.ext_iff.mpr
  change [UScalar.cast .U32 _, UScalar.cast .U32 _] = [a, b]
  congr 1
  · apply uscalar_eq_of_bv
    exact bv_pack_hi a.bv b.bv
  · congr 1
    apply uscalar_eq_of_bv
    exact bv_pack_lo a.bv b.bv

theorem table_pack_inj {a b c d : U32} {k : U64}
    (h₁ : Kernel.table.pack a b = Result.ok k)
    (h₂ : Kernel.table.pack c d = Result.ok k) : a = c ∧ b = d := by
  have w₁ := table_words_pack a b h₁
  have w₂ := table_words_pack c d h₂
  rw [w₁] at w₂
  have hval : [a, b] = [c, d] := congrArg Std.Array.val (Result.ok_injective w₂)
  cases hval
  exact ⟨rfl, rfl⟩

theorem table_words_fromU64 (l : U32) :
    Kernel.table.words (core.convert.num.FromU64U32.from l) =
      Result.ok (Std.Array.make 2#usize [0#u32, l]) := by
  have hpack : Kernel.table.pack 0#u32 l = Result.ok (core.convert.num.FromU64U32.from l) := by
    unfold Kernel.table.pack
    simp only [core.convert.num.FromU64U32.from, lift, u64_shl_32, bind_ok]
    congr 1
    apply uscalar_eq_of_bv
    have h0 : (UScalar.cast .U64 0#u32).bv = 0#64 := by decide
    change ((UScalar.cast .U64 0#u32).bv <<< 32 ||| (UScalar.cast .U64 l).bv) = (UScalar.cast .U64 l).bv
    rw [h0]; bv_decide
  exact table_words_pack 0#u32 l hpack

/-! ### `table.Table` invariants (`get`, `probe`, `insert_at`, `grow`, `insert`) -/

theorem table_get_loop_spec {T : Type} {P : Std.Array U32 2#usize → T → Prop}
    {t : Kernel.table.Table T} (hinv : TableInv t P)
    {key : U64} {mask idx : Usize} {kw : Std.Array U32 2#usize} {v : T}
    (h : Kernel.table.Table.get_loop t key mask idx kw = Result.ok (some v)) :
    P kw v := by
  have hmain : ∀ t key mask idx kw, TableInv t P →
      Kernel.table.Table.get_loop t key mask idx kw = Result.ok (some v) → P kw v := by
    refine @Kernel.table.Table.get_loop.fixpoint_induct T
      (fun fn => ∀ t key mask idx kw, TableInv t P → fn t key mask idx kw = Result.ok (some v) → P kw v)
      ?_ ?_
    · exact admissible_pi_prop fun t => admissible_pi_prop fun key => admissible_pi_prop fun mask =>
        admissible_pi_prop fun idx => admissible_pi_prop fun kw => admissible_imp_const fun _ =>
        admissible_apply_arg t (admissible_apply_arg key (admissible_apply_arg mask
          (admissible_apply_arg idx (admissible_apply_arg kw
            (admissible_eq_ok (some v) (P kw v))))))
    · intro fn ih t key mask idx kw hinv h
      obtain ⟨slot, hidx, h⟩ := bind_eq_ok h
      obtain ⟨hi, hslot⟩ := vec_index_eq_ok hidx
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      have hb_iff := array_u32_eq_ok hb
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      split at hs
      · have hsr := Result.ok_injective hs; subst hsr; simp at h
      · rename_i hbf
        obtain ⟨b1, hb1, hs⟩ := bind_eq_ok hs
        have hb1_iff := array_u32_eq_ok hb1
        split at hs
        · rename_i hb1t
          have hsr := Result.ok_injective hs; subst hsr
          have hv : slot.value = v := Option.some.inj (Result.ok_injective h)
          have hne : slot.key ≠ Kernel.table.EMPTY := fun heq => hbf (hb_iff.mpr heq)
          have hkeq : slot.key = kw := hb1_iff.mp hb1t
          rw [← hkeq, ← hv]
          exact hinv slot (hslot ▸ List.getElem_mem hi) hne
        · obtain ⟨i1, _, hs⟩ := bind_eq_ok hs
          simp only [lift, bind_ok] at hs
          have hsr := Result.ok_injective hs; subst hsr
          exact ih t key mask _ kw hinv h
  exact hmain t key mask idx kw hinv h

theorem table_get_spec {T : Type} {P : Std.Array U32 2#usize → T → Prop}
    {cInst dInst} {t : Kernel.table.Table T} (hinv : TableInv t P)
    {key : U64} {v : T}
    (h : Kernel.table.Table.get cInst dInst t key = Result.ok (some v)) :
    ∀ kw, Kernel.table.words key = Result.ok kw → P kw v := by
  intro kw hkw
  unfold Kernel.table.Table.get at h
  split at h
  · simp at h
  · obtain ⟨mask, _, h⟩ := bind_eq_ok h
    obtain ⟨home, _, h⟩ := bind_eq_ok h
    obtain ⟨kw', hkw', h⟩ := bind_eq_ok h
    rw [hkw] at hkw'
    have heq := Result.ok_injective hkw'; subst heq
    exact table_get_loop_spec hinv h

theorem table_insert_at_spec {T : Type} {P : Std.Array U32 2#usize → T → Prop}
    {cInst dInst} {t t' : Kernel.table.Table T} (hinv : TableInv t P)
    {slot : Usize} {key : U64} {val : T}
    (hval : ∀ kw, Kernel.table.words key = Result.ok kw → P kw val)
    (h : Kernel.table.Table.insert_at cInst dInst t slot key val = Result.ok t') :
    TableInv t' P := by
  unfold Kernel.table.Table.insert_at at h
  obtain ⟨kw, hkw, h⟩ := bind_eq_ok h
  obtain ⟨⟨old, back⟩, him, h⟩ := bind_eq_ok h
  obtain ⟨hi, _, hback⟩ := vec_index_mut_eq_ok him
  obtain ⟨len', _, h⟩ := bind_eq_ok h
  have ht' := Result.ok_injective h; subst ht'
  intro s hs hne
  change s ∈ (back { key := kw, value := val }).val at hs
  rw [hback] at hs
  rcases list_mem_set hs with rfl | hmem
  · exact hval kw hkw
  · exact hinv s hmem hne

theorem table_grow_loop0_spec {T : Type} {P : Std.Array U32 2#usize → T → Prop}
    {cInst dInst} {iter : alloc.vec.into_iter.IntoIter (Kernel.table.Slot T)}
    {t t' : Kernel.table.Table T} {mask : Usize}
    (hinv : TableInv t P)
    (hiter : ∀ s ∈ iter.val, s.key ≠ Kernel.table.EMPTY → P s.key s.value)
    (h : Kernel.table.Table.grow_loop0 cInst dInst iter t mask = Result.ok t') :
    TableInv t' P := by
  have hmain : ∀ iter t t', TableInv t P →
      (∀ s ∈ iter.val, s.key ≠ Kernel.table.EMPTY → P s.key s.value) →
      Kernel.table.Table.grow_loop0 cInst dInst iter t mask = Result.ok t' → TableInv t' P := by
    refine @Kernel.table.Table.grow_loop0.fixpoint_induct T cInst dInst mask
      (fun fn => ∀ iter t t', TableInv t P →
        (∀ s ∈ iter.val, s.key ≠ Kernel.table.EMPTY → P s.key s.value) →
        fn iter t = Result.ok t' → TableInv t' P)
      ?_ ?_
    · exact admissible_pi_prop fun iter => admissible_pi_prop fun t => admissible_pi_prop fun t' =>
        admissible_imp_const fun _ => admissible_imp_const fun _ =>
        admissible_apply_arg iter (admissible_apply_arg t
          (admissible_eq_ok t' (TableInv t' P)))
    · intro fn ih iter t t' hinv hiter h
      obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
      unfold alloc.vec.into_iter.IteratorIntoIter.next at hnext
      split at hnext
      · have heq := Result.ok_injective hnext
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have := Result.ok_injective h; subst this; exact hinv
      · rename_i sl rest hval
        have heq := Result.ok_injective hnext
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hrest : ∀ s ∈ rest, s.key ≠ Kernel.table.EMPTY → P s.key s.value :=
          fun s hs => hiter s (by rw [hval]; exact List.mem_cons_of_mem sl hs)
        obtain ⟨b, hb, h⟩ := bind_eq_ok h
        have hb_iff := array_u32_ne_ok hb
        split at h
        · rename_i hbt
          have hne : sl.key ≠ Kernel.table.EMPTY := hb_iff.mp hbt
          have hslP : P sl.key sl.value := hiter sl (by rw [hval]; exact List.mem_cons_self ..) hne
          obtain ⟨i0, _, h⟩ := bind_eq_ok h
          obtain ⟨i1, _, h⟩ := bind_eq_ok h
          obtain ⟨i2, _, h⟩ := bind_eq_ok h
          obtain ⟨i3, _, h⟩ := bind_eq_ok h
          obtain ⟨i4, _, h⟩ := bind_eq_ok h
          obtain ⟨⟨_, back⟩, him, h⟩ := bind_eq_ok h
          obtain ⟨_, _, hback⟩ := vec_index_mut_eq_ok him
          have hinv' : TableInv { t with slots := back sl } P := by
            intro s hs hnes
            change s ∈ (back sl).val at hs
            rw [hback] at hs
            rcases list_mem_set hs with rfl | hmem
            · exact hslP
            · exact hinv s hmem hnes
          exact ih _ { t with slots := back sl } t' hinv' (by simpa using hrest) h
        · exact ih _ t t' hinv (by simpa using hrest) h
  exact hmain iter t t' hinv hiter h

theorem table_grow_spec {T : Type} {P : Std.Array U32 2#usize → T → Prop}
    {cInst dInst} {t t' : Kernel.table.Table T} (hinv : TableInv t P)
    (h : Kernel.table.Table.grow cInst dInst t = Result.ok t') :
    TableInv t' P := by
  unfold Kernel.table.Table.grow at h
  obtain ⟨i1, _, h⟩ := bind_eq_ok h
  obtain ⟨i2, _, h⟩ := bind_eq_ok h
  simp only [lift, bind_ok] at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  have hv_empty : ∀ s ∈ v.val, s.key = Kernel.table.EMPTY := by
    refine vec_from_elem_eq_ok (fun y hy => ?_) hv
    obtain ⟨a, ha, hy⟩ := bind_eq_ok hy
    obtain ⟨_, _, hy⟩ := bind_eq_ok hy
    have heq := Result.ok_injective hy; subst heq
    unfold core.array.CloneArray.clone at ha
    have hcl : ∀ x y : U32, core.clone.CloneU32.clone x = Result.ok y → y = x := by
      intro x y hx; simp [core.clone.impls.CloneU32.clone] at hx; exact hx.symm
    obtain ⟨l, hl, ha'⟩ := bind_eq_ok ha
    have ha'' := Result.ok_injective ha'; subst ha''
    apply Std.Array.ext_iff.mpr
    have : ∀ (xs : List U32) (ys : { l' : List U32 // l'.length = xs.length }),
        List.mapM_with_length core.clone.CloneU32.clone xs = Result.ok ys → ys.val = xs := by
      intro xs; induction xs with
      | nil =>
        intro ys h0; simp only [List.mapM_with_length] at h0
        rw [← Result.ok_injective h0]
      | cons a0 xs0 ih0 =>
        intro ys h0; rw [List.mapM_with_length] at h0
        obtain ⟨bs0, hbs0, h0⟩ := bind_eq_ok h0
        obtain ⟨b0, hb0, h0⟩ := bind_eq_ok h0
        have hl0 := Result.ok_injective (by simpa [pure, Pure.pure] using h0)
        rw [← hl0]
        change b0 :: bs0.val = a0 :: xs0
        rw [hcl a0 b0 hb0, ih0 bs0 hbs0]
    simpa using this _ l (by simpa [List.clone] using hl)
  obtain ⟨i3, _, h⟩ := bind_eq_ok h
  obtain ⟨i4, _, h⟩ := bind_eq_ok h
  obtain ⟨i5, _, h⟩ := bind_eq_ok h
  obtain ⟨i6, _, h⟩ := bind_eq_ok h
  obtain ⟨mask, _, h⟩ := bind_eq_ok h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  have hiter_eq : iter = t.slots := by
    unfold alloc.vec.IntoIteratorVec.into_iter at hiter
    exact (Result.ok_injective hiter).symm
  subst hiter_eq
  have hinv0 : TableInv { t with slots := v, limit := i6, shift := i4 } P :=
    fun s hs hne => absurd (hv_empty s hs) hne
  exact table_grow_loop0_spec hinv0 hinv h

theorem table_probe_loop_spec {T : Type} {P : Std.Array U32 2#usize → T → Prop}
    {t : Kernel.table.Table T} (hinv : TableInv t P)
    {mask idx : Usize} {kw : Std.Array U32 2#usize} {v : T}
    (h : Kernel.table.Table.probe_loop t mask idx kw = Result.ok (.Found v)) :
    P kw v := by
  have hmain : ∀ idx, Kernel.table.Table.probe_loop t mask idx kw = Result.ok (.Found v) → P kw v := by
    refine @Kernel.table.Table.probe_loop.fixpoint_induct T t mask kw
      (fun fn => ∀ idx, fn idx = Result.ok (.Found v) → P kw v) ?_ ?_
    · exact admissible_pi_prop fun idx =>
        admissible_apply_arg idx
          (admissible_eq_ok (Kernel.table.Probe.Found v) (P kw v))
    · intro fn ih idx h
      obtain ⟨slot, hidx, h⟩ := bind_eq_ok h
      obtain ⟨hi, hslot⟩ := vec_index_eq_ok hidx
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      have hb_iff := array_u32_eq_ok hb
      split at h
      · have := Result.ok_injective h; cases this
      · rename_i hbf
        obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
        have hb1_iff := array_u32_eq_ok hb1
        split at h
        · rename_i hb1t
          have := Result.ok_injective h; cases this
          have hne : slot.key ≠ Kernel.table.EMPTY := fun heq => hbf (hb_iff.mpr heq)
          have hkeq : slot.key = kw := hb1_iff.mp hb1t
          rw [← hkeq]
          exact hinv slot (hslot ▸ List.getElem_mem hi) hne
        · obtain ⟨i1, _, h⟩ := bind_eq_ok h
          simp only [lift, bind_ok] at h
          exact ih _ h
  exact hmain idx h

theorem table_probe_spec {T : Type} {P : Std.Array U32 2#usize → T → Prop}
    {cInst dInst} {t t' : Kernel.table.Table T} (hinv : TableInv t P)
    {key : U64} {res : Kernel.table.Probe T}
    (h : Kernel.table.Table.probe cInst dInst t key = Result.ok (res, t')) :
    TableInv t' P ∧ (∀ v, res = .Found v → ∀ kw, Kernel.table.words key = Result.ok kw → P kw v) := by
  unfold Kernel.table.Table.probe at h
  obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
  have hinv1 : TableInv t1 P := by
    split at ht1
    · exact table_grow_spec hinv ht1
    · have := Result.ok_injective ht1; subst this; exact hinv
  obtain ⟨mask, _, h⟩ := bind_eq_ok h
  obtain ⟨home, _, h⟩ := bind_eq_ok h
  obtain ⟨kw, hkw, h⟩ := bind_eq_ok h
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  have heq := Result.ok_injective h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  refine ⟨hinv1, fun v hv kw' hkw' => ?_⟩
  subst hv
  rw [hkw] at hkw'
  have := Result.ok_injective hkw'; subst this
  exact table_probe_loop_spec hinv1 hp

theorem table_insert_loop_spec {T : Type} {P : Std.Array U32 2#usize → T → Prop}
    {cInst dInst} {t t' : Kernel.table.Table T} (hinv : TableInv t P)
    {key : U64} {val : T} {mask idx : Usize} {kw : Std.Array U32 2#usize}
    (hkw : Kernel.table.words key = Result.ok kw)
    (hval : P kw val)
    (h : Kernel.table.Table.insert_loop cInst dInst t key val mask idx kw = Result.ok t') :
    TableInv t' P := by
  have hmain : ∀ idx t', Kernel.table.Table.insert_loop cInst dInst t key val mask idx kw = Result.ok t' →
      TableInv t' P := by
    refine @Kernel.table.Table.insert_loop.fixpoint_induct T cInst dInst t key val mask kw
      (fun fn => ∀ idx t', fn idx = Result.ok t' → TableInv t' P) ?_ ?_
    · exact admissible_pi_prop fun idx => admissible_pi_prop fun t' =>
        admissible_apply_arg idx
          (admissible_eq_ok t' (TableInv t' P))
    · intro fn ih idx t' h
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      split at h
      · exact table_insert_at_spec hinv (fun kw' hkw' => by
          rw [hkw] at hkw'; have := Result.ok_injective hkw'; subst this; exact hval) h
      · obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
        have hb1_iff := array_u32_eq_ok hb1
        split at h
        · rename_i hb1t
          obtain ⟨⟨s1, back⟩, him, h⟩ := bind_eq_ok h
          obtain ⟨hi, hs1, hback⟩ := vec_index_mut_eq_ok him
          obtain ⟨_, hs0⟩ := vec_index_eq_ok hs
          have heq_s : s1 = s := hs1.symm.trans hs0
          have ht' := Result.ok_injective h; subst ht'
          intro sl hsl hne
          change sl ∈ (back { s1 with value := val }).val at hsl
          rw [hback] at hsl
          rcases list_mem_set hsl with rfl | hmem
          · have hkeq : s1.key = kw := by rw [heq_s]; exact hb1_iff.mp hb1t
            simpa [hkeq] using hval
          · exact hinv sl hmem hne
        · obtain ⟨i1, _, h⟩ := bind_eq_ok h
          simp only [lift, bind_ok] at h
          exact ih _ t' h
  exact hmain idx t' h

theorem table_insert_spec {T : Type} {P : Std.Array U32 2#usize → T → Prop}
    {cInst dInst} {t t' : Kernel.table.Table T} (hinv : TableInv t P)
    {key : U64} {val : T}
    (hval : ∀ kw, Kernel.table.words key = Result.ok kw → P kw val)
    (h : Kernel.table.Table.insert cInst dInst t key val = Result.ok t') :
    TableInv t' P := by
  unfold Kernel.table.Table.insert at h
  obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
  have hinv1 : TableInv t1 P := by
    split at ht1
    · exact table_grow_spec hinv ht1
    · have := Result.ok_injective ht1; subst this; exact hinv
  obtain ⟨mask, _, h⟩ := bind_eq_ok h
  obtain ⟨home, _, h⟩ := bind_eq_ok h
  obtain ⟨kw, hkw, h⟩ := bind_eq_ok h
  exact table_insert_loop_spec hinv1 hkw (hval kw hkw) h

/-! ### `table.Lossy` invariants -/

theorem lossy_get_spec {T : Type} {BITS : U32} {P : U64 → T → Prop}
    {cInst dInst} {t : Kernel.table.Lossy T BITS} (hinv : LossyInv t P)
    {key : U64} {v : T}
    (h : Kernel.table.Lossy.get cInst dInst t key = Result.ok (some v)) :
    P key v := by
  unfold Kernel.table.Lossy.get at h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  split at h
  · simp at h
  · obtain ⟨i, _, h⟩ := bind_eq_ok h
    obtain ⟨slot, hidx, h⟩ := bind_eq_ok h
    obtain ⟨hi, hslot⟩ := vec_index_eq_ok hidx
    split at h
    · rename_i hep
      split at h
      · rename_i hk
        have hv : slot.value = v := Option.some.inj (Result.ok_injective h)
        rw [← hk, ← hv]
        exact hinv slot (hslot ▸ List.getElem_mem hi) hep
      · simp at h
    · simp at h

theorem lossy_insert_spec {T : Type} {BITS : U32} {P : U64 → T → Prop}
    {cInst dInst} {t t' : Kernel.table.Lossy T BITS}
    (hinv : LossyInv t P) (hepoch : t.epoch ≠ 0#u32)
    {key : U64} {val : T} (hval : P key val)
    (h : Kernel.table.Lossy.insert cInst dInst t key val = Result.ok t') :
    LossyInv t' P ∧ t'.epoch = t.epoch := by
  unfold Kernel.table.Lossy.insert at h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
    have ht1_inv : LossyInv t1 P ∧ t1.epoch = t.epoch := by
      unfold Kernel.table.Lossy.alloc at ht1
      obtain ⟨_, _, ht1⟩ := bind_eq_ok ht1
      obtain ⟨_, _, ht1⟩ := bind_eq_ok ht1
      obtain ⟨v, hv, ht1⟩ := bind_eq_ok ht1
      have ht1' := Result.ok_injective ht1; subst ht1'
      refine ⟨fun s hs hep => ?_, rfl⟩
      have hzero : s.epoch = 0#u32 := by
        refine vec_from_elem_eq_ok (P := fun y : Kernel.table.LossySlot T => y.epoch = 0#u32) (fun y hy => ?_) hv s hs
        obtain ⟨_, _, hy⟩ := bind_eq_ok hy
        obtain ⟨e0, he0, hy⟩ := bind_eq_ok hy
        obtain ⟨_, _, hy⟩ := bind_eq_ok hy
        have := Result.ok_injective hy; subst this
        simp [core.clone.impls.CloneU32.clone, lift] at he0; exact he0.symm
      exact absurd (hzero.symm.trans hep).symm hepoch
    obtain ⟨i, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, back⟩, him, h⟩ := bind_eq_ok h
    obtain ⟨_, _, hback⟩ := vec_index_mut_eq_ok him
    have ht' := Result.ok_injective h; subst ht'
    refine ⟨fun s hs hep => ?_, ht1_inv.2⟩
    change s ∈ (back { key, epoch := t1.epoch, value := val }).val at hs
    rw [hback] at hs
    rcases list_mem_set hs with rfl | hmem
    · exact hval
    · exact ht1_inv.1 s hmem hep
  · obtain ⟨i, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, back⟩, him, h⟩ := bind_eq_ok h
    obtain ⟨_, _, hback⟩ := vec_index_mut_eq_ok him
    have ht' := Result.ok_injective h; subst ht'
    refine ⟨fun s hs hep => ?_, rfl⟩
    change s ∈ (back { key, epoch := t.epoch, value := val }).val at hs
    rw [hback] at hs
    rcases list_mem_set hs with rfl | hmem
    · exact hval
    · exact hinv s hmem hep

/-! ### `EnvIndex.probe` (`Found` soundness — zero `EnvIndex` invariant needed!) -/

theorem envIndex_probe_loop_found {T0 : Type}
    {fnInst : core.ops.function.Fn T0 Kernel.nbe.EnvId Bool}
    {ei ei' : Kernel.nbe.env_index.EnvIndex} {hash tag : U32}
    {matches_ : T0} {mask i : Usize} {e : Kernel.nbe.EnvId}
    (h : Kernel.nbe.env_index.EnvIndex.probe_loop fnInst ei hash matches_ mask tag i =
      Result.ok (.Found e, ei')) :
    fnInst.call matches_ e = Result.ok true := by
  have hmain : ∀ ei hash matches_ mask tag i ei',
      Kernel.nbe.env_index.EnvIndex.probe_loop fnInst ei hash matches_ mask tag i =
        Result.ok (.Found e, ei') →
      fnInst.call matches_ e = Result.ok true := by
    refine @Kernel.nbe.env_index.EnvIndex.probe_loop.fixpoint_induct T0 fnInst
      (fun fn => ∀ ei hash matches_ mask tag i ei',
        fn ei hash matches_ mask tag i = Result.ok (.Found e, ei') →
        fnInst.call matches_ e = Result.ok true) ?_ ?_
    · exact admissible_pi_prop fun ei => admissible_pi_prop fun hash =>
        admissible_pi_prop fun matches_ => admissible_pi_prop fun mask =>
        admissible_pi_prop fun tag => admissible_pi_prop fun i =>
        admissible_pi_prop fun ei' =>
        admissible_apply_arg ei (admissible_apply_arg hash (admissible_apply_arg matches_
          (admissible_apply_arg mask (admissible_apply_arg tag (admissible_apply_arg i
            (admissible_eq_ok (Kernel.table.Probe.Found e, ei') (fnInst.call matches_ e = Result.ok true)))))))
    · intro fn ih ei hash matches_ mask tag i ei' h
      obtain ⟨word, _, h⟩ := bind_eq_ok h
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      split at hs
      · have hsr := Result.ok_injective hs; subst hsr
        have heq := Result.ok_injective h; cases (Prod.mk.inj heq).1
      · simp only [lift, bind_ok] at hs
        obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
        split at hs1
        · obtain ⟨b, hb, hs1⟩ := bind_eq_ok hs1
          split at hs1
          · rename_i hbt
            have hs1r := Result.ok_injective hs1; subst hs1r
            have hsr := Result.ok_injective hs; subst hsr
            have heq := Result.ok_injective h
            have he : (word &&& ei.id_mask) = e := Kernel.table.Probe.Found.inj (Prod.mk.inj heq).1
            rw [← he]; exact hb.trans (congrArg Result.ok hbt)
          · have hs1r := Result.ok_injective hs1; subst hs1r
            obtain ⟨i4, _, hs⟩ := bind_eq_ok hs
            have hsr := Result.ok_injective (by simpa [lift] using hs); subst hsr
            exact ih ei hash matches_ mask tag _ ei' h
        · have hs1r := Result.ok_injective hs1; subst hs1r
          obtain ⟨i4, _, hs⟩ := bind_eq_ok hs
          have hsr := Result.ok_injective (by simpa [lift] using hs); subst hsr
          exact ih ei hash matches_ mask tag _ ei' h
  exact hmain ei hash matches_ mask tag i ei' h

theorem envIndex_probe_found {T0 T1 : Type}
    {fn0 : core.ops.function.Fn T0 Kernel.nbe.EnvId Bool}
    {fn1 : core.ops.function.Fn T1 Kernel.nbe.EnvId U32}
    {ei ei' : Kernel.nbe.env_index.EnvIndex} {hash : U32}
    {matches_ : T0} {hash_of : T1} {e : Kernel.nbe.EnvId}
    (h : Kernel.nbe.env_index.EnvIndex.probe fn0 fn1 ei hash matches_ hash_of =
      Result.ok (.Found e, ei')) :
    fn0.call matches_ e = Result.ok true := by
  unfold Kernel.nbe.env_index.EnvIndex.probe at h
  obtain ⟨ei1, _, h⟩ := bind_eq_ok h
  obtain ⟨mask, _, h⟩ := bind_eq_ok h
  simp only [lift, bind_ok] at h
  exact envIndex_probe_loop_found h

/-! ### In-memory universe arena & `verified_level_store` / `verified_level_scope` specs -/

theorem uLevels_inMem_try_get {a : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    (hmem : a.base.len = 0#usize ∧ a.base.values.val = [] ∧ a.base.flat = none)
    (i : Usize) :
    Kernel.verified_arena.Arena.try_get a i = Result.ok a.tail.val[i.val]? := by
  unfold Kernel.verified_arena.Arena.try_get Kernel.storage.Base.get_with_tail
  simp only [alloc.sync.Arc.deref, lift, bind_ok, alloc.vec.Vec.deref, hmem.1]
  have hsub : core.num.Usize.wrapping_sub i 0#usize = i := by
    apply UScalar.eq_of_val_eq
    rw [core.num.Usize.wrapping_sub_val_eq]
    have h0 : (0#usize).val = 0 := rfl
    rw [h0, Nat.sub_zero, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by
      have hb := i.hBounds
      simp only [UScalar.size_UScalarTyUsize, Usize.size, UScalarTy.numBits, Usize.numBits] at hb ⊢
      exact hb)
  have hget0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Kernel.level_ast.Univ)
      (Slice.from a.base.values.val a.base.values.property) i = Result.ok none := by
    simp [core.slice.Slice.get, core.slice.index.Usize.get, hmem.2.1]
  have hget1 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Kernel.level_ast.Univ)
      (Slice.from a.tail.val a.tail.property) i = Result.ok a.tail.val[i.val]? := by
    simp [core.slice.Slice.get, core.slice.index.Usize.get]
  rw [hget0, bind_ok, hsub, hget1, bind_ok]
  cases htail : a.tail.val[i.val]? with
  | some _ => rfl
  | none => simp [Kernel.storage.Base.get_packed, hmem.2.2, core.option.Option.as_ref]

theorem uLevels_inMem_arenaCell {a : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    (hmem : a.base.len = 0#usize ∧ a.base.values.val = [] ∧ a.base.flat = none)
    (i : Nat) :
    arenaCell a i = a.tail.val[i]? := by
  by_cases hi : i ≤ Usize.max
  · have hlt : i < 2 ^ UScalarTy.Usize.numBits := by
      simp only [Usize.max, UScalarTy.numBits, Usize.numBits] at hi ⊢
      have := Nat.two_pow_pos System.Platform.numBits; omega
    have htry := uLevels_inMem_try_get hmem (Usize.ofNatCore i hlt)
    exact arenaCell_eq_of_try_get a (Usize.ofNatCore i hlt) htry
  · have hge : a.tail.val.length ≤ i := by
      have := a.tail.property; omega
    rw [List.getElem?_eq_none hge]
    unfold arenaCell
    rw [dite_eq_right_of_eq_false (eq_false hi)]

theorem arena_get_cell {α : Type} {a : Kernel.verified_arena.Arena α} {i : Usize} {x : α}
    (h : Kernel.verified_arena.Arena.get a i = Result.ok x) :
    arenaCell a i.val = some x := by
  unfold Kernel.verified_arena.Arena.get at h
  simp only [alloc.sync.Arc.deref, lift, bind_ok] at h
  obtain ⟨o, ho, hexp⟩ := bind_eq_ok h
  have htry : Kernel.verified_arena.Arena.try_get a i = Result.ok o := by
    unfold Kernel.verified_arena.Arena.try_get
    simp only [alloc.sync.Arc.deref, lift, bind_ok]; exact ho
  cases o with
  | none => simp [core.option.Option.expect] at hexp
  | some y =>
    simp [core.option.Option.expect] at hexp
    subst hexp
    exact arenaCell_eq_of_try_get a i htry

theorem uLevels_inMem_len {a : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    (hmem : a.base.len = 0#usize ∧ a.base.values.val = [] ∧ a.base.flat = none)
    {len : Usize} (h : Kernel.verified_arena.Arena.len a = Result.ok len) :
    len.val = a.tail.val.length := by
  unfold Kernel.verified_arena.Arena.len Kernel.storage.Base.impl.len at h
  simp only [alloc.sync.Arc.deref, lift, bind_ok, hmem.1] at h
  change UScalar.add 0#usize (alloc.vec.Vec.len a.tail) = Result.ok len at h
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at h
  split at h
  · have hlen' := Result.ok_injective h
    rw [← hlen']; simp [alloc.vec.Vec.len]
  · simp at h

theorem uLevels_inMem_push {a a' : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    (hmem : a.base.len = 0#usize ∧ a.base.values.val = [] ∧ a.base.flat = none)
    {node : Kernel.level_ast.Univ}
    (h : Kernel.verified_arena.Arena.push a node = Result.ok a') :
    (a'.base.len = 0#usize ∧ a'.base.values.val = [] ∧ a'.base.flat = none) ∧
    ArenaExt a a' ∧
    a'.tail.val = a.tail.val ++ [node] ∧
    arenaCell a' a.tail.val.length = some node := by
  unfold Kernel.verified_arena.Arena.push at h
  obtain ⟨v, hv, ha'⟩ := bind_eq_ok h
  have hpush := vec_push_eq_ok hv
  have heq := Result.ok_injective ha'; subst heq
  have hmem' : a.base.len = 0#usize ∧ a.base.values.val = [] ∧ a.base.flat = none := hmem
  refine ⟨hmem', ?_, hpush, ?_⟩
  · intro i x hx
    have hmem_new : ({ a with tail := v } : Kernel.verified_arena.Arena Kernel.level_ast.Univ).base.len = 0#usize ∧
        ({ a with tail := v } : Kernel.verified_arena.Arena Kernel.level_ast.Univ).base.values.val = [] ∧
        ({ a with tail := v } : Kernel.verified_arena.Arena Kernel.level_ast.Univ).base.flat = none := hmem
    rw [uLevels_inMem_arenaCell hmem] at hx
    rw [uLevels_inMem_arenaCell hmem_new]
    change (v.val)[i]? = some x
    rw [hpush]
    have hi : i < a.tail.val.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hx; cases hx
    rw [List.getElem?_append_left hi]; exact hx
  · have hmem_new : ({ a with tail := v } : Kernel.verified_arena.Arena Kernel.level_ast.Univ).base.len = 0#usize ∧
        ({ a with tail := v } : Kernel.verified_arena.Arena Kernel.level_ast.Univ).base.values.val = [] ∧
        ({ a with tail := v } : Kernel.verified_arena.Arena Kernel.level_ast.Univ).base.flat = none := hmem
    rw [uLevels_inMem_arenaCell hmem_new]
    change (v.val)[a.tail.val.length]? = some node
    rw [hpush]; simp

theorem level_fits_spec {node : Kernel.level_ast.Univ} {len : Usize}
    (h : Kernel.verified_level_store.fits node len = Result.ok true) :
    match node with
    | .Succ a => a.val < len.val
    | .Max a b | .IMax a b => a.val < len.val ∧ b.val < len.val
    | _ => True := by
  unfold Kernel.verified_level_store.fits at h
  cases node with
  | Zero | Param _ => trivial
  | Succ a =>
    simp only [lift, bind_ok] at h
    have hlt := of_decide_eq_true (Result.ok_injective h)
    simpa [UScalar.lt_equiv, U32.cast_Usize_val_eq] using hlt
  | Max a b | IMax a b =>
    simp only [lift, bind_ok] at h
    change (if UScalar.cast .Usize a < len then Result.ok (decide (UScalar.cast .Usize b < len))
      else Result.ok false) = Result.ok true at h
    split at h
    · rename_i ha
      have hb := of_decide_eq_true (Result.ok_injective h)
      exact ⟨by simpa [UScalar.lt_equiv, U32.cast_Usize_val_eq] using ha,
             by simpa [UScalar.lt_equiv, U32.cast_Usize_val_eq] using hb⟩
    · simp at h

theorem level_same_spec {a b : Kernel.level_ast.Univ}
    (h : Kernel.verified_level_store.same a b = Result.ok true) : a = b := by
  unfold Kernel.verified_level_store.same at h
  cases a <;> cases b <;>
    simp [lift, core.cmp.impls.PartialEqU32.eq] at h <;> try rfl
  · exact congrArg Kernel.level_ast.Univ.Param h
  · exact congrArg Kernel.level_ast.Univ.Succ h
  · split at h
    · rename_i ha; exact congrArg₂ Kernel.level_ast.Univ.Max ha (of_decide_eq_true (Result.ok_injective h))
    · simp at h
  · split at h
    · rename_i ha; exact congrArg₂ Kernel.level_ast.Univ.IMax ha (of_decide_eq_true (Result.ok_injective h))
    · simp at h

theorem verified_level_store_intern_spec
    {a a' : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    {hints hints' : Kernel.verified_interner.Interner Kernel.level_ast.Univ U32}
    {node : Kernel.level_ast.Univ} {idx : U32}
    (hmem : a.base.len = 0#usize ∧ a.base.values.val = [] ∧ a.base.flat = none)
    (hacyc : ∀ (i : Nat) (hi : i < a.tail.val.length),
      match a.tail.val[i]'hi with
      | .Succ x => x.val < i
      | .Max x y | .IMax x y => x.val < i ∧ y.val < i
      | _ => True)
    (h : Kernel.verified_level_store.intern a hints node = Result.ok (some idx, a', hints')) :
    (a'.base.len = 0#usize ∧ a'.base.values.val = [] ∧ a'.base.flat = none) ∧
    (∀ (i : Nat) (hi : i < a'.tail.val.length),
      match a'.tail.val[i]'hi with
      | .Succ x => x.val < i
      | .Max x y | .IMax x y => x.val < i ∧ y.val < i
      | _ => True) ∧
    ArenaExt a a' ∧
    idx.val < a'.tail.val.length ∧
    arenaCell a' idx.val = some node := by
  unfold Kernel.verified_level_store.intern at h
  obtain ⟨len, hlen, h⟩ := bind_eq_ok h
  have hlen_val := uLevels_inMem_len hmem hlen
  obtain ⟨bfit, hbfit, h⟩ := bind_eq_ok h
  split at h
  · rename_i hbt; subst hbt
    have hfits := level_fits_spec hbfit
    obtain ⟨o, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases s with
    | inr p =>
      have hp := Result.ok_injective h; subst hp
      cases o with
      | none => simp at hs
      | some index =>
        simp only [lift, bind_ok] at hs
        obtain ⟨o1, ho1, hs⟩ := bind_eq_ok hs
        obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
        cases s1 with
        | inl _ => simp at hs
        | inr p1 =>
          have hsr := Result.ok_injective hs
          have hp1 : p1 = (some idx, a', hints') := Sum.inr.inj hsr
          subst hp1
          cases o1 with
          | none => simp at hs1
          | some old =>
            obtain ⟨b1, hb1, hs1⟩ := bind_eq_ok hs1
            split at hs1
            · rename_i hb1t
              have hs1r := Result.ok_injective hs1
              obtain ⟨hidx, rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj hs1r)
              have hidx_eq : index = idx := Option.some.inj hidx
              subst hidx_eq
              have hold := level_same_spec (hb1.trans (congrArg Result.ok hb1t)); subst hold
              have hcell := arenaCell_eq_of_try_get a _ ho1
              rw [U32.cast_Usize_val_eq] at hcell
              have hlt : index.val < a.tail.val.length := by
                rw [uLevels_inMem_arenaCell hmem] at hcell
                by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hcell; cases hcell
              exact ⟨hmem, hacyc, fun _ _ hx => hx, hlt, hcell⟩
            · simp at hs1
    | inl _ =>
      dsimp only at h
      split at h
      · have heq := Result.ok_injective h; cases (Prod.mk.inj heq).1
      · simp only [lift, bind_ok] at h
        split at h
        · have heq := Result.ok_injective h; cases (Prod.mk.inj heq).1
        · rename_i hle_u32
          obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          have heq := Result.ok_injective h
          obtain ⟨hidx, rfl, rfl⟩ := Prod.mk.inj heq
          have hidx_eq : idx = UScalar.cast .U32 len := (Option.some.inj hidx).symm
          have hidx_val : idx.val = a.tail.val.length := by
            rw [hidx_eq, ← hlen_val]
            have hle : len.val ≤ U32.max := by
              have hnot : ¬ (len > UScalar.cast .Usize core.num.U32.MAX) := hle_u32
              have : core.num.U32.MAX.val = U32.max := by simp [core.num.U32.MAX, U32.rMax, U32.max, U32.numBits]
              scalar_tac
            rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
            exact Nat.mod_eq_of_lt (by simp [U32.max, U32.numBits] at hle; omega)
          obtain ⟨hmem', hext, hpush, hcell⟩ := uLevels_inMem_push hmem ha1
          refine ⟨hmem', ?_, hext, by rw [hpush, hidx_val]; simp, by rw [hidx_val]; exact hcell⟩
          intro i hi
          rw [hpush] at hi
          by_cases hlt : i < a.tail.val.length
          · simp only [hpush, List.getElem_append_left hlt]; exact hacyc i hlt
          · have hi_eq : i = a.tail.val.length := by simp at hi; omega
            subst hi_eq
            simp only [hpush, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
            cases node <;> first | trivial | simpa [← hlen_val] using hfits
  · have := Result.ok_injective h; cases (Prod.mk.inj this).1

theorem definitely_positive_sound {a : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} {b : U32} {r : RawLevel ps.length}
    (h : Kernel.verified_universe.definitely_positive a b = Result.ok true)
    (hr : RawUnivDenotes (arenaCell a) ps hnodup b r) :
    ∀ env, (r.eval env) > 0 := by
  have hmain : ∀ b, Kernel.verified_universe.definitely_positive a b = Result.ok true →
      ∀ r, RawUnivDenotes (arenaCell a) ps hnodup b r → ∀ env, r.eval env > 0 := by
    refine @Kernel.verified_universe.definitely_positive.fixpoint_induct a
      (fun fn => ∀ b, fn b = Result.ok true → ∀ r, RawUnivDenotes (arenaCell a) ps hnodup b r →
        ∀ env, r.eval env > 0) ?_ ?_
    · exact admissible_pi_prop fun b =>
        admissible_apply_arg b
          (admissible_eq_ok true (∀ r, RawUnivDenotes (arenaCell a) ps hnodup b r → ∀ env, r.eval env > 0))
    · intro fn ih b h r hr env
      obtain ⟨i, hi_eq, h⟩ := bind_eq_ok h
      have hi' : i = UScalar.cast .Usize b := (Result.ok_injective hi_eq).symm
      subst hi'
      obtain ⟨o, ho, h⟩ := bind_eq_ok h
      cases o with
      | none => simp at h
      | some node =>
        have hcell := arenaCell_eq_of_try_get a _ ho
        rw [U32.cast_Usize_val_eq] at hcell
        cases node with
        | Zero | Param _ => simp at h
        | Succ child =>
          split at h
          · simp at h
          · cases hr with
            | succ hl _ => simp [RawLevel.eval]
            | zero hl | param hl _ | max hl _ _ | imax hl _ _ => rw [hcell] at hl; cases hl
        | Max x y =>
          dsimp only at h
          split at h
          · cases Result.ok_injective h
          · split at h
            · cases Result.ok_injective h
            · obtain ⟨left, hleft, h⟩ := bind_eq_ok h
              obtain ⟨right, hright, h⟩ := bind_eq_ok h
              cases hr with
              | max hl hrx hry =>
                rw [hcell] at hl; cases hl
                split at h
                · rename_i hlt; subst hlt
                  have := ih x hleft _ hrx env; simp [RawLevel.eval]; omega
                · rename_i hlf
                  have hrt := Result.ok_injective h; subst hrt
                  simp [hlf] at hright
                  have := ih y hright _ hry env; simp [RawLevel.eval]; omega
              | zero hl | param hl _ | succ hl _ | imax hl _ _ => rw [hcell] at hl; cases hl
        | IMax x y =>
          dsimp only at h
          split at h
          · cases Result.ok_injective h
          · split at h
            · cases Result.ok_injective h
            · obtain ⟨res, hres, h⟩ := bind_eq_ok h
              cases hr with
              | @imax _ _ _ _ ry hl _ hry =>
                rw [hcell] at hl; cases hl
                have hrt : res = true := by
                  split at h <;> exact Result.ok_injective h
                subst hrt
                have hy := ih y hres _ hry env
                rw [RawLevel.eval_imax, Nat.imax_eq_max (Nat.pos_iff_ne_zero.mp hy)]
                exact Nat.lt_of_lt_of_le hy (Nat.le_max_right _ _)
              | zero hl | param hl _ | succ hl _ | max hl _ _ => rw [hcell] at hl; cases hl
  exact hmain b h r hr

private theorem level_zero_max {ℓ : Nat} (u : Level ℓ) : Level.max .zero u = u := by
  induction u using Quotient.ind with
  | _ r => exact Quotient.sound (RawLevel.Equiv.of_eval fun env => by simp [RawLevel.eval])

private theorem level_max_zero {ℓ : Nat} (u : Level ℓ) : Level.max u .zero = u := by
  induction u using Quotient.ind with
  | _ r => exact Quotient.sound (RawLevel.Equiv.of_eval fun env => by simp [RawLevel.eval])

private theorem level_max_self {ℓ : Nat} (u : Level ℓ) : Level.max u u = u := by
  induction u using Quotient.ind with
  | _ r => exact Quotient.sound (RawLevel.Equiv.of_eval fun env => by simp [RawLevel.eval])

private theorem level_imax_zero {ℓ : Nat} (u : Level ℓ) : Level.imax u .zero = .zero := by
  induction u using Quotient.ind with
  | _ r => exact Quotient.sound (RawLevel.Equiv.of_eval fun env => by simp [RawLevel.eval, Nat.imax])

private theorem level_zero_imax {ℓ : Nat} (u : Level ℓ) : Level.imax .zero u = u := by
  induction u using Quotient.ind with
  | _ r => exact Quotient.sound (RawLevel.Equiv.of_eval fun env => by simp only [RawLevel.eval, Nat.imax, Nat.zero_max]; split <;> omega)

theorem verified_level_store_make_max_spec
    {a a' : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    {hints hints' : Kernel.verified_interner.Interner Kernel.level_ast.Univ U32}
    {x y idx : U32} {ps : List U32} {hnodup : ps.Nodup}
    (hmem : a.base.len = 0#usize ∧ a.base.values.val = [] ∧ a.base.flat = none)
    (hacyc : ∀ (i : Nat) (hi : i < a.tail.val.length),
      match a.tail.val[i]'hi with
      | .Succ x => x.val < i
      | .Max x y | .IMax x y => x.val < i ∧ y.val < i
      | _ => True)
    (hzero : arenaCell a 0 = some .Zero)
    (hx_lt : x.val < a.tail.val.length) (hy_lt : y.val < a.tail.val.length)
    (h : Kernel.verified_level_store.make_max a hints x y = Result.ok (some idx, a', hints')) :
    (a'.base.len = 0#usize ∧ a'.base.values.val = [] ∧ a'.base.flat = none) ∧
    (∀ (i : Nat) (hi : i < a'.tail.val.length),
      match a'.tail.val[i]'hi with
      | .Succ x => x.val < i
      | .Max x y | .IMax x y => x.val < i ∧ y.val < i
      | _ => True) ∧
    ArenaExt a a' ∧ idx.val < a'.tail.val.length ∧
    (∀ ux uy, UnivDenotes (arenaCell a) ps hnodup x ux →
      UnivDenotes (arenaCell a) ps hnodup y uy →
      UnivDenotes (arenaCell a') ps hnodup idx (Level.max ux uy)) := by
  unfold Kernel.verified_level_store.make_max at h
  split at h
  · rename_i hx0; subst hx0
    have heq := Result.ok_injective h; obtain ⟨hidx, rfl, rfl⟩ := Prod.mk.inj heq
    have hidx_eq : y = idx := Option.some.inj hidx; subst hidx_eq
    refine ⟨hmem, hacyc, fun _ _ h => h, hy_lt, fun ux uy hx hy => ?_⟩
    have hux : ux = .zero := UnivDenotes.functional hx ⟨.zero, .zero hzero, rfl⟩
    subst hux; simpa [level_zero_max] using hy
  · split at h
    · rename_i hxy; subst hxy
      have heq := Result.ok_injective h; obtain ⟨hidx, rfl, rfl⟩ := Prod.mk.inj heq
      have hidx_eq : x = idx := Option.some.inj hidx; subst hidx_eq
      refine ⟨hmem, hacyc, fun _ _ h => h, hx_lt, fun ux uy hx hy => ?_⟩
      have hux := UnivDenotes.functional hx hy; subst hux; simpa [level_max_self] using hx
    · split at h
      · rename_i hy0; subst hy0
        have heq := Result.ok_injective h; obtain ⟨hidx, rfl, rfl⟩ := Prod.mk.inj heq
        have hidx_eq : x = idx := Option.some.inj hidx; subst hidx_eq
        refine ⟨hmem, hacyc, fun _ _ h => h, hx_lt, fun ux uy hx hy => ?_⟩
        have huy : uy = .zero := UnivDenotes.functional hy ⟨.zero, .zero hzero, rfl⟩
        subst huy; simpa [level_max_zero] using hx
      · obtain ⟨hmem', hacyc', hext, hlt, hcell⟩ := verified_level_store_intern_spec hmem hacyc h
        refine ⟨hmem', hacyc', hext, hlt, fun ux uy hx hy => ?_⟩
        obtain ⟨rx, hrx, rfl⟩ := hx; obtain ⟨ry, hry, rfl⟩ := hy
        exact ⟨.max rx ry, .max hcell (hrx.mono_ext hext) (hry.mono_ext hext), rfl⟩

theorem verified_level_store_make_imax_spec
    {a a' : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    {hints hints' : Kernel.verified_interner.Interner Kernel.level_ast.Univ U32}
    {x y idx : U32} {ps : List U32} {hnodup : ps.Nodup}
    (hmem : a.base.len = 0#usize ∧ a.base.values.val = [] ∧ a.base.flat = none)
    (hacyc : ∀ (i : Nat) (hi : i < a.tail.val.length),
      match a.tail.val[i]'hi with
      | .Succ x => x.val < i
      | .Max x y | .IMax x y => x.val < i ∧ y.val < i
      | _ => True)
    (hzero : arenaCell a 0 = some .Zero)
    (hx_lt : x.val < a.tail.val.length) (hy_lt : y.val < a.tail.val.length)
    (h : Kernel.verified_level_store.make_imax a hints x y = Result.ok (some idx, a', hints')) :
    (a'.base.len = 0#usize ∧ a'.base.values.val = [] ∧ a'.base.flat = none) ∧
    (∀ (i : Nat) (hi : i < a'.tail.val.length),
      match a'.tail.val[i]'hi with
      | .Succ x => x.val < i
      | .Max x y | .IMax x y => x.val < i ∧ y.val < i
      | _ => True) ∧
    ArenaExt a a' ∧ idx.val < a'.tail.val.length ∧
    (∀ ux uy, UnivDenotes (arenaCell a) ps hnodup x ux →
      UnivDenotes (arenaCell a) ps hnodup y uy →
      UnivDenotes (arenaCell a') ps hnodup idx (Level.imax ux uy)) := by
  unfold Kernel.verified_level_store.make_imax at h
  split at h
  · rename_i hy0; subst hy0
    have heq := Result.ok_injective h; obtain ⟨hidx, rfl, rfl⟩ := Prod.mk.inj heq
    have hidx_eq : 0#u32 = idx := Option.some.inj hidx; subst hidx_eq
    have hlt0 : (0#u32).val < a.tail.val.length := by
      have hz := hzero; rw [uLevels_inMem_arenaCell hmem] at hz
      by_contra hge
      have hge0 : ¬ 0 < a.tail.val.length := by simpa using hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge0)] at hz; cases hz
    refine ⟨hmem, hacyc, fun _ _ h => h, hlt0, fun ux uy hx hy => ?_⟩
    have huy : uy = .zero := UnivDenotes.functional hy ⟨.zero, .zero hzero, rfl⟩
    subst huy; rw [level_imax_zero]; exact ⟨.zero, .zero hzero, rfl⟩
  · split at h
    · rename_i hx0; subst hx0
      have heq := Result.ok_injective h; obtain ⟨hidx, rfl, rfl⟩ := Prod.mk.inj heq
      have hidx_eq : y = idx := Option.some.inj hidx; subst hidx_eq
      refine ⟨hmem, hacyc, fun _ _ h => h, hy_lt, fun ux uy hx hy => ?_⟩
      have hux : ux = .zero := UnivDenotes.functional hx ⟨.zero, .zero hzero, rfl⟩
      subst hux; simpa [level_zero_imax] using hy
    · split at h
      · rename_i hxy; subst hxy
        have heq := Result.ok_injective h; obtain ⟨hidx, rfl, rfl⟩ := Prod.mk.inj heq
        have hidx_eq : x = idx := Option.some.inj hidx; subst hidx_eq
        refine ⟨hmem, hacyc, fun _ _ h => h, hx_lt, fun ux uy hx hy => ?_⟩
        have hux := UnivDenotes.functional hx hy; subst hux
        have himax_self : Level.imax ux ux = ux := by
          obtain ⟨rx, _, rfl⟩ := hx
          exact Quotient.sound (RawLevel.Equiv.of_eval fun env => by simp only [RawLevel.eval, Nat.imax, Nat.max_self]; split <;> omega)
        rw [himax_self]; exact hx
      · obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
        split at h
        · rename_i hb1t; subst hb1t
          obtain ⟨hmem', hacyc', hext, hlt, hmax⟩ := verified_level_store_make_max_spec hmem hacyc hzero hx_lt hy_lt h
          refine ⟨hmem', hacyc', hext, hlt, fun ux uy hux huy => ?_⟩
          obtain ⟨rx, hrx, rfl⟩ := hux; obtain ⟨ry, hry, rfl⟩ := huy
          have hpos := definitely_positive_sound hb1 hry
          have heq_im : Level.imax ⟦rx⟧ ⟦ry⟧ = Level.max ⟦rx⟧ ⟦ry⟧ :=
            Quotient.sound (RawLevel.Equiv.of_eval fun env => by
              rw [RawLevel.eval_imax, RawLevel.eval_max, Nat.imax_eq_max (Nat.pos_iff_ne_zero.mp (hpos env))])
          rw [heq_im]; exact hmax ⟦rx⟧ ⟦ry⟧ ⟨rx, hrx, rfl⟩ ⟨ry, hry, rfl⟩
        · obtain ⟨hmem', hacyc', hext, hlt, hcell⟩ := verified_level_store_intern_spec hmem hacyc h
          refine ⟨hmem', hacyc', hext, hlt, fun ux uy hx hy => ?_⟩
          obtain ⟨rx, hrx, rfl⟩ := hx; obtain ⟨ry, hry, rfl⟩ := hy
          exact ⟨.imax rx ry, .imax hcell (hrx.mono_ext hext) (hry.mono_ext hext), rfl⟩

/-! ### Backward `RepR.restrict` for existing store handles -/

theorem rawUnivDenotes_restrict {a b : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    (hext : ArenaExt a b)
    (hmem : a.base.len = 0#usize ∧ a.base.values.val = [] ∧ a.base.flat = none)
    (hacyc : ∀ (i : Nat) (hi : i < a.tail.val.length),
      match a.tail.val[i]'hi with
      | .Succ x => x.val < i
      | .Max x y | .IMax x y => x.val < i ∧ y.val < i
      | _ => True)
    {ps : List U32} {hnodup : ps.Nodup} {l : U32} {r : RawLevel ps.length}
    (hl : l.val < a.tail.val.length)
    (h : RawUnivDenotes (arenaCell b) ps hnodup l r) :
    RawUnivDenotes (arenaCell a) ps hnodup l r := by
  induction h with
  | @zero l' hcell =>
    have ha : arenaCell a l'.val = some (a.tail.val[l'.val]'hl) := by
      rw [uLevels_inMem_arenaCell hmem, List.getElem?_eq_getElem hl]
    have hb := hext _ _ ha
    rw [hcell] at hb
    exact .zero (by rw [ha, (Option.some.inj hb).symm])
  | @param l' p i hcell hi =>
    have ha : arenaCell a l'.val = some (a.tail.val[l'.val]'hl) := by
      rw [uLevels_inMem_arenaCell hmem, List.getElem?_eq_getElem hl]
    have hb := hext _ _ ha
    rw [hcell] at hb
    exact .param (by rw [ha, (Option.some.inj hb).symm]) hi
  | @succ l' x rx hcell _ ih =>
    have ha : arenaCell a l'.val = some (a.tail.val[l'.val]'hl) := by
      rw [uLevels_inMem_arenaCell hmem, List.getElem?_eq_getElem hl]
    have hb := hext _ _ ha
    rw [hcell] at hb
    have hnode : a.tail.val[l'.val]'hl = .Succ x := (Option.some.inj hb).symm
    have hlt := hacyc l'.val hl
    rw [hnode] at hlt
    exact .succ (by rw [ha, hnode]) (ih (Nat.lt_trans hlt hl))
  | @max l' x y rx ry hcell _ _ ihx ihy =>
    have ha : arenaCell a l'.val = some (a.tail.val[l'.val]'hl) := by
      rw [uLevels_inMem_arenaCell hmem, List.getElem?_eq_getElem hl]
    have hb := hext _ _ ha
    rw [hcell] at hb
    have hnode : a.tail.val[l'.val]'hl = .Max x y := (Option.some.inj hb).symm
    have hlt := hacyc l'.val hl
    rw [hnode] at hlt
    exact .max (by rw [ha, hnode]) (ihx (Nat.lt_trans hlt.1 hl)) (ihy (Nat.lt_trans hlt.2 hl))
  | @imax l' x y rx ry hcell _ _ ihx ihy =>
    have ha : arenaCell a l'.val = some (a.tail.val[l'.val]'hl) := by
      rw [uLevels_inMem_arenaCell hmem, List.getElem?_eq_getElem hl]
    have hb := hext _ _ ha
    rw [hcell] at hb
    have hnode : a.tail.val[l'.val]'hl = .IMax x y := (Option.some.inj hb).symm
    have hlt := hacyc l'.val hl
    rw [hnode] at hlt
    exact .imax (by rw [ha, hnode]) (ihx (Nat.lt_trans hlt.1 hl)) (ihy (Nat.lt_trans hlt.2 hl))

theorem univDenotes_restrict {a b : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    (hext : ArenaExt a b)
    (hmem : a.base.len = 0#usize ∧ a.base.values.val = [] ∧ a.base.flat = none)
    (hacyc : ∀ (i : Nat) (hi : i < a.tail.val.length),
      match a.tail.val[i]'hi with
      | .Succ x => x.val < i
      | .Max x y | .IMax x y => x.val < i ∧ y.val < i
      | _ => True)
    {ps : List U32} {hnodup : ps.Nodup} {l : U32} {u : Level ps.length}
    (hl : l.val < a.tail.val.length)
    (h : UnivDenotes (arenaCell b) ps hnodup l u) :
    UnivDenotes (arenaCell a) ps hnodup l u := by
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨r, rawUnivDenotes_restrict hext hmem hacyc hl hr, rfl⟩


private theorem bv_grow_mask (m : BitVec 32) (hm : m &&& (m + 1#32) = 0#32) :
    (m ||| 16777215#32) &&& ((m ||| 16777215#32) + 1#32) = 0#32 := by bv_decide

private theorem bv_grow_nz (w m : BitVec 32) (hne : w &&& m ≠ 0#32) :
    w &&& (m ||| 16777215#32) ≠ 0#32 := by bv_decide

private theorem bv_insert_id (id h m : BitVec 32)
    (hm : m &&& (m + 1#32) = 0#32) (hle : id.toNat ≤ m.toNat) :
    (id ||| (h &&& ~~~m)) &&& m = id := by
  have hle' : id ≤ m := BitVec.le_def.mpr hle
  bv_decide

private theorem bv_widen_mask (id m kb : BitVec 32)
    (hm : m &&& (m + 1#32) = 0#32)
    (hmask : id.toNat ≤ (4294967295#32 >>> kb).toNat) (hgt : m.toNat < id.toNat) :
    let nm := 4294967295#32 >>> kb
    nm &&& (nm + 1#32) = 0#32 ∧ ∀ w : BitVec 32, (w &&& ~~~(nm ^^^ m)) &&& nm = w &&& m := by
  intro nm
  have hsub : m ≤ nm := BitVec.le_def.mpr (Nat.le_trans (Nat.le_of_lt hgt) hmask)
  exact ⟨by bv_decide, fun w => by bv_decide⟩

private theorem bv_leading_zeros_mask (id : BitVec 32) (hne : id ≠ 0#32) :
    let k := BitVec.leadingZeros id
    k < 32 ∧ id.toNat ≤ (4294967295#32 >>> (BitVec.ofNat 32 k)).toNat := by
  intro k
  have hpos : 0 < id.toNat := by
    by_contra h0; exact hne (BitVec.eq_of_toNat_eq (by simp; omega))
  have hlog_lt : Nat.log 2 id.toNat < 32 :=
    (Nat.log_lt_iff_lt_pow (by omega : 1 < 2) (by omega)).mpr id.isLt
  have hk_eq : k = 32 - Nat.log 2 id.toNat - 1 := by simp [k, BitVec.leadingZeros, hne]
  have hk : k < 32 := by omega
  refine ⟨hk, ?_⟩
  have hlt : id.toNat < 2 ^ (32 - k) := by
    have h1 : 32 - k = Nat.log 2 id.toNat + 1 := by omega
    rw [h1]; exact Nat.lt_pow_succ_log_self (by omega : 1 < 2) id.toNat
  have hrhs : (4294967295#32 >>> (BitVec.ofNat 32 k)).toNat = 2 ^ (32 - k) - 1 := by
    change (4294967295#32 >>> (BitVec.ofNat 32 k).toNat).toNat = 2 ^ (32 - k) - 1
    rw [BitVec.toNat_ushiftRight]
    have hmod : (BitVec.ofNat 32 k).toNat = k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)]
    rw [hmod]
    have h42 : (4294967295#32 : BitVec 32).toNat = 2 ^ 32 - 1 := rfl
    rw [h42]
    have h32 : 2 ^ 32 = 2 ^ (32 - k) * 2 ^ k := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hk)]
    have hp1 : 0 < 2 ^ k := Nat.two_pow_pos _
    have hp2 : 0 < 2 ^ (32 - k) := Nat.two_pow_pos _
    have hle_mul : 2 ^ k ≤ 2 ^ (32 - k) * 2 ^ k := Nat.le_mul_of_pos_left _ hp2
    rw [h32]
    have hsplit : 2 ^ (32 - k) * 2 ^ k - 1 = (2 ^ (32 - k) - 1) * 2 ^ k + (2 ^ k - 1) := by
      rw [Nat.sub_mul, Nat.one_mul]; omega
    rw [hsplit, Nat.shiftRight_eq_div_pow, Nat.mul_comm (2 ^ (32 - k) - 1),
      Nat.mul_add_div hp1, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  omega

theorem envIndex_probe_loop_inv {T0 : Type}
    {fn0 : core.ops.function.Fn T0 Kernel.nbe.EnvId Bool}
    {ei ei' : Kernel.nbe.env_index.EnvIndex} {hash tag : U32}
    {matches_ : T0} {mask i : Usize} {res : Kernel.table.Probe Kernel.nbe.EnvId}
    (hinv : EnvIndexInv ei)
    (h : Kernel.nbe.env_index.EnvIndex.probe_loop fn0 ei hash matches_ mask tag i =
      Result.ok (res, ei')) :
    ei' = ei ∧ (∀ e, res = .Found e → e.val ≠ 0) := by
  have hmain : ∀ ei hash matches_ mask tag i res ei',
      EnvIndexInv ei →
      Kernel.nbe.env_index.EnvIndex.probe_loop fn0 ei hash matches_ mask tag i = Result.ok (res, ei') →
      ei' = ei ∧ (∀ e, res = .Found e → e.val ≠ 0) := by
    refine @Kernel.nbe.env_index.EnvIndex.probe_loop.fixpoint_induct T0 fn0
      (fun fn => ∀ ei hash matches_ mask tag i res ei', EnvIndexInv ei →
        fn ei hash matches_ mask tag i = Result.ok (res, ei') → ei' = ei ∧ (∀ e, res = .Found e → e.val ≠ 0)) ?_ ?_
    · exact admissible_pi_prop fun ei => admissible_pi_prop fun hash => admissible_pi_prop fun matches_ =>
        admissible_pi_prop fun mask => admissible_pi_prop fun tag => admissible_pi_prop fun i =>
        admissible_pi_prop fun res => admissible_pi_prop fun ei' => admissible_imp_const fun _ =>
        admissible_apply_arg ei (admissible_apply_arg hash (admissible_apply_arg matches_
          (admissible_apply_arg mask (admissible_apply_arg tag (admissible_apply_arg i
            (admissible_eq_ok (res, ei') _))))))
    · intro fn ih ei hash matches_ mask tag i res ei' hinv h
      obtain ⟨word, hword, h⟩ := bind_eq_ok h
      obtain ⟨hi_lt, hword_eq⟩ := vec_index_eq_ok hword
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      split at hs
      · have heq := Result.ok_injective hs; subst heq
        have heq2 := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
        exact ⟨rfl, fun _ hc => by cases hc⟩
      · rename_i hne
        simp only [lift, bind_ok] at hs
        obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
        cases s1 with
        | inr pr =>
          have hseq := Result.ok_injective hs; subst hseq
          have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          split at hs1
          · obtain ⟨b, _, hs1⟩ := bind_eq_ok hs1
            split at hs1
            · have hp := Sum.inr.inj (Result.ok_injective hs1); subst hp
              refine ⟨rfl, fun e he => ?_⟩
              cases he
              have hmem : word ∈ ei.slots.val := hword_eq ▸ List.getElem_mem hi_lt
              have hnz := hinv.2 word hmem hne
              intro h0; exact hnz (UScalar.eq_of_val_eq h0)
            · have hbad := Result.ok_injective hs1; cases hbad
          · have hbad := Result.ok_injective hs1; cases hbad
        | inl _ =>
          dsimp only at hs
          obtain ⟨i4, _, hs⟩ := bind_eq_ok hs
          have hseq := Result.ok_injective hs; subst hseq
          dsimp only at h
          exact ih ei hash matches_ mask tag (i4 &&& mask) res ei' hinv h
  exact hmain ei hash matches_ mask tag i res ei' hinv h

theorem envIndex_grow_loop0_inv {T0 : Type}
    {fn0 : core.ops.function.Fn T0 Kernel.nbe.EnvId U32}
    {iter : alloc.vec.into_iter.IntoIter U32}
    {ei ei' : Kernel.nbe.env_index.EnvIndex} {hash_of : T0} {mask : Usize}
    (hinv : EnvIndexInv ei)
    (hiter : ∀ w ∈ iter.val, w ≠ 0#u32 → (w &&& ei.id_mask) ≠ 0#u32)
    (h : Kernel.nbe.env_index.EnvIndex.grow_loop0 fn0 iter ei hash_of mask = Result.ok ei') :
    EnvIndexInv ei' := by
  have hmain : ∀ iter ei ei',
      EnvIndexInv ei →
      (∀ w ∈ iter.val, w ≠ 0#u32 → (w &&& ei.id_mask) ≠ 0#u32) →
      Kernel.nbe.env_index.EnvIndex.grow_loop0 fn0 iter ei hash_of mask = Result.ok ei' →
      EnvIndexInv ei' := by
    refine @Kernel.nbe.env_index.EnvIndex.grow_loop0.fixpoint_induct T0 fn0 hash_of mask
      (fun fn => ∀ iter ei ei', EnvIndexInv ei →
        (∀ w ∈ iter.val, w ≠ 0#u32 → (w &&& ei.id_mask) ≠ 0#u32) →
        fn iter ei = Result.ok ei' → EnvIndexInv ei') ?_ ?_
    · exact admissible_pi_prop fun iter => admissible_pi_prop fun ei => admissible_pi_prop fun ei' =>
        admissible_imp_const fun _ => admissible_imp_const fun _ =>
        admissible_apply_arg iter (admissible_apply_arg ei (admissible_eq_ok ei' _))
    · intro fn ih iter ei ei' hinv hiter h
      obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
      unfold alloc.vec.into_iter.IteratorIntoIter.next at hnext
      split at hnext
      · have heq := Result.ok_injective hnext; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        dsimp only at h
        have heq2 := Result.ok_injective h; subst heq2; exact hinv
      · rename_i hd tl heq_it
        have heq := Result.ok_injective hnext; obtain ⟨rfl, hiter1⟩ := Prod.mk.inj heq
        have hval_it : iter1.val = tl := by rw [← hiter1]; simp
        have htl : ∀ w ∈ iter1.val, w ≠ 0#u32 → (w &&& ei.id_mask) ≠ 0#u32 := by
          rw [hval_it]; exact fun w hw => hiter w (by rw [heq_it]; exact List.mem_cons_of_mem _ hw)
        have h' : (if (hd != 0#u32) = true then do
            let i ← lift (hd &&& ei.id_mask)
            let i1 ← fn0.call hash_of i
            let i2 ← lift (UScalar.cast .Usize i1)
            let i3 ← lift (i2 &&& mask)
            let i4 ← Kernel.nbe.env_index.EnvIndex.grow_loop0_loop0 ei mask i3
            let (_, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) ei.slots i4
            let v := index_mut_back hd
            fn iter1 { ei with slots := v }
          else fn iter1 ei) = Result.ok ei' := h
        clear h; revert h'; intro h
        split at h
        · simp only [lift, bind_ok] at h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨i4, _, h⟩ := bind_eq_ok h
          obtain ⟨⟨_, back⟩, him, h⟩ := bind_eq_ok h
          obtain ⟨_, _, hback⟩ := vec_index_mut_eq_ok him
          have hinv1 : EnvIndexInv { ei with slots := back hd } := ⟨hinv.1, fun w hw hw_ne => by
            rw [hback hd] at hw
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
            by_cases hji : j = i4.val
            · subst hji; rw [List.getElem_set_self] at hw_ne ⊢
              exact hiter hd (by rw [heq_it]; exact List.mem_cons_self ..) hw_ne
            · rw [List.getElem_set_ne (Ne.symm hji)] at hw_ne ⊢
              exact hinv.2 _ (List.getElem_mem _) hw_ne⟩
          exact ih iter1 _ ei' hinv1 htl h
        · exact ih iter1 _ ei' hinv htl h
  exact hmain iter ei ei' hinv hiter h

theorem envIndex_probe_inv {T0 T1 : Type}
    {fn0 : core.ops.function.Fn T0 Kernel.nbe.EnvId Bool}
    {fn1 : core.ops.function.Fn T1 Kernel.nbe.EnvId U32}
    {ei ei' : Kernel.nbe.env_index.EnvIndex} {hash : U32}
    {matches_ : T0} {hash_of : T1} {res : Kernel.table.Probe Kernel.nbe.EnvId}
    (hinv : EnvIndexInv ei)
    (h : Kernel.nbe.env_index.EnvIndex.probe fn0 fn1 ei hash matches_ hash_of =
      Result.ok (res, ei')) :
    EnvIndexInv ei' ∧ (∀ e, res = .Found e → e.val ≠ 0) := by
  unfold Kernel.nbe.env_index.EnvIndex.probe at h
  obtain ⟨ei1, hei1, h⟩ := bind_eq_ok h
  have hinv1 : EnvIndexInv ei1 := by
    split at hei1
    · unfold Kernel.nbe.env_index.EnvIndex.grow at hei1
      obtain ⟨i1, _, hei1⟩ := bind_eq_ok hei1
      simp only [lift, bind_ok] at hei1
      obtain ⟨v, hv, hei1⟩ := bind_eq_ok hei1
      obtain ⟨_, _, hei1⟩ := bind_eq_ok hei1
      obtain ⟨_, _, hei1⟩ := bind_eq_ok hei1
      obtain ⟨_, _, hei1⟩ := bind_eq_ok hei1
      obtain ⟨iter, hiter, hei1⟩ := bind_eq_ok hei1
      have hv_zero : ∀ w ∈ v.val, w = 0#u32 :=
        vec_from_elem_eq_ok (fun y hy => (Result.ok_injective hy).symm) hv
      have hiter_eq : iter.val = ei.slots.val := by
        unfold alloc.vec.IntoIteratorVec.into_iter at hiter
        have := Result.ok_injective hiter; rw [← this]
      have hmask_new : (ei.id_mask ||| 16777215#u32).bv &&& ((ei.id_mask ||| 16777215#u32).bv + BitVec.ofNat _ 1) = 0#_ :=
        bv_grow_mask ei.id_mask.bv hinv.1
      refine envIndex_grow_loop0_inv ⟨hmask_new, fun w hw hne => (hne (hv_zero w hw)).elim⟩ ?_ hei1
      intro w hw hne
      have h1 := hinv.2 w (hiter_eq ▸ hw) hne
      intro h0
      have h1' : w.bv &&& ei.id_mask.bv ≠ 0#32 := fun hb => h1 (uscalar_eq_of_bv hb)
      have h0' : w.bv &&& (ei.id_mask.bv ||| 16777215#32) = 0#32 := congrArg UScalar.bv h0
      exact bv_grow_nz w.bv ei.id_mask.bv h1' h0'
    · have := Result.ok_injective hei1; subst this; exact hinv
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  simp only [lift, bind_ok] at h
  obtain ⟨rfl, hnz⟩ := envIndex_probe_loop_inv hinv1 h
  exact ⟨hinv1, hnz⟩

theorem envIndex_widen_loop_inv {P : U32 → Prop} {keep : U32}
    {iter res : core.slice.iter.IterMut U32}
    {back : core.slice.iter.IterMut U32 → core.slice.iter.IterMut U32}
    (hback : ∀ it : core.slice.iter.IterMut U32,
      (∀ j, j ≥ iter.i → ∀ w, it.slice.val[j]? = some w → P w) →
      ∀ w ∈ (back it).slice.val, P w)
    (hiter : ∀ j, j ≥ iter.i → ∀ w, iter.slice.val[j]? = some w → P (w &&& keep))
    (h : Kernel.nbe.env_index.EnvIndex.widen_loop iter back keep = Result.ok res) :
    ∀ w ∈ res.slice.val, P w := by
  have hmain : ∀ iter back res,
      (∀ it : core.slice.iter.IterMut U32,
        (∀ j, j ≥ iter.i → ∀ w, it.slice.val[j]? = some w → P w) →
        ∀ w ∈ (back it).slice.val, P w) →
      (∀ j, j ≥ iter.i → ∀ w, iter.slice.val[j]? = some w → P (w &&& keep)) →
      Kernel.nbe.env_index.EnvIndex.widen_loop iter back keep = Result.ok res →
      ∀ w ∈ res.slice.val, P w := by
    refine @Kernel.nbe.env_index.EnvIndex.widen_loop.fixpoint_induct keep
      (fun fn => ∀ iter back res,
        (∀ it : core.slice.iter.IterMut U32,
          (∀ j, j ≥ iter.i → ∀ w, it.slice.val[j]? = some w → P w) →
          ∀ w ∈ (back it).slice.val, P w) →
        (∀ j, j ≥ iter.i → ∀ w, iter.slice.val[j]? = some w → P (w &&& keep)) →
        fn iter back = Result.ok res → ∀ w ∈ res.slice.val, P w) ?_ ?_
    · exact admissible_pi_prop fun iter => admissible_pi_prop fun back => admissible_pi_prop fun res =>
        admissible_imp_const fun _ => admissible_imp_const fun _ =>
        admissible_apply_arg iter (admissible_apply_arg back (admissible_eq_ok res _))
    · intro fn ih iter back res hback hiter h
      obtain ⟨⟨o, iter1, nback⟩, hnext, h⟩ := bind_eq_ok h
      unfold core.slice.iter.IteratorIterMut.next at hnext
      split at hnext
      · rename_i hlt
        have heq := Result.ok_injective hnext
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
        simp only [lift, bind_ok] at h
        have hw0 : iter.slice.val[iter.i]? = some iter.slice[iter.i] := by
          have hlt' : iter.i < iter.slice.val.length := hlt
          rw [List.getElem?_eq_getElem hlt']; rfl
        have hp_w1 : P (iter.slice[iter.i] &&& keep) := hiter iter.i (Nat.le_refl _) _ hw0
        refine ih { iter with i := iter.i + 1 } _ res (fun it hit => hback _ (fun j hj w hw => ?_))
          (fun j hj w hw => hiter j (by dsimp only at hj; omega) w hw) h
        dsimp only [Slice.setAtNat] at hw
        simp only [Slice.from_val] at hw
        by_cases hji : j = iter.i
        · subst hji
          by_cases hlt_it : iter.i < it.slice.val.length
          · rw [List.getElem?_set_self hlt_it] at hw; cases hw; exact hp_w1
          · rw [List.getElem?_eq_none (by simp [Nat.le_of_not_lt hlt_it])] at hw; cases hw
        · rw [List.getElem?_set_ne (Ne.symm hji)] at hw
          exact hit j (by dsimp only; omega) w hw
      · rename_i hge
        have heq := Result.ok_injective hnext
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
        have heq2 := Result.ok_injective h; subst heq2
        refine hback iter (fun j hj w hw => ?_)
        have hlen : iter.slice.val.length ≤ j := by
          have : iter.slice.val.length ≤ iter.i := Nat.le_of_not_lt hge; omega
        rw [List.getElem?_eq_none hlen] at hw; cases hw
  exact hmain iter back res hback hiter h

theorem envIndex_insert_at_inv
    {ei ei' : Kernel.nbe.env_index.EnvIndex} {i : Usize} {hash : U32} {id : Kernel.nbe.EnvId}
    (hinv : EnvIndexInv ei) (hid_nz : id.val ≠ 0)
    (h : Kernel.nbe.env_index.EnvIndex.insert_at ei i hash id = Result.ok ei') :
    EnvIndexInv ei' := by
  have hdo : ∀ (ei1 : Kernel.nbe.env_index.EnvIndex),
      EnvIndexInv ei1 → id.val ≤ ei1.id_mask.val →
      (do
        let i1 ← lift (~~~ei1.id_mask)
        let i2 ← lift (hash &&& i1)
        let (_, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) ei1.slots i
        let i3 ← lift (id ||| i2)
        let i4 ← ei1.len + 1#usize
        let v := index_mut_back i3
        Result.ok { ei1 with slots := v, len := i4 }) = Result.ok ei' →
      EnvIndexInv ei' := by
    intro ei1 hinv1 hle h1
    simp only [lift, bind_ok] at h1
    obtain ⟨⟨_, back⟩, him, h1⟩ := bind_eq_ok h1
    obtain ⟨_, _, hback⟩ := vec_index_mut_eq_ok him
    obtain ⟨i4, _, h1⟩ := bind_eq_ok h1
    have heq := Result.ok_injective h1; subst heq
    refine ⟨hinv1.1, fun w hw hw_ne => ?_⟩
    rw [hback (id ||| (hash &&& ~~~ei1.id_mask))] at hw
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    by_cases hji : j = i.val
    · subst hji; rw [List.getElem_set_self] at hw_ne ⊢
      intro h0
      have hbv : ((id.bv ||| (hash.bv &&& ~~~ei1.id_mask.bv)) &&& ei1.id_mask.bv) = id.bv :=
        bv_insert_id id.bv hash.bv ei1.id_mask.bv hinv1.1 hle
      have h0' : ((id.bv ||| (hash.bv &&& ~~~ei1.id_mask.bv)) &&& ei1.id_mask.bv) = 0#32 :=
        congrArg UScalar.bv h0
      rw [hbv] at h0'
      exact hid_nz (congrArg BitVec.toNat h0')
    · rw [List.getElem_set_ne (Ne.symm hji)] at hw_ne ⊢
      exact hinv1.2 _ (List.getElem_mem _) hw_ne
  unfold Kernel.nbe.env_index.EnvIndex.insert_at at h
  split at h
  · rename_i hgt
    obtain ⟨ei1, hei1, h⟩ := bind_eq_ok h
    unfold Kernel.nbe.env_index.EnvIndex.widen at hei1
    simp only [lift, bind_ok] at hei1
    obtain ⟨mask, hmask, hei1⟩ := bind_eq_ok hei1
    obtain ⟨⟨it, iback⟩, hit, hei1⟩ := bind_eq_ok hei1
    obtain ⟨back_it, hloop, hei1⟩ := bind_eq_ok hei1
    have hei1_eq := Result.ok_injective hei1; subst hei1_eq
    have hid_bv_nz : id.bv ≠ 0#32 := fun hb => hid_nz (congrArg BitVec.toNat hb)
    obtain ⟨hk_lt, hmask_le⟩ := bv_leading_zeros_mask id.bv hid_bv_nz
    have hclz_eq : (core.num.U32.leading_zeros id).val = BitVec.leadingZeros id.bv := by
      change (BitVec.ofNat 32 (BitVec.leadingZeros id.bv)).toNat = BitVec.leadingZeros id.bv
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hmask_bv : (mask.bv : BitVec 32) = 4294967295#32 >>> (BitVec.ofNat 32 (BitVec.leadingZeros id.bv)) := by
      change UScalar.shiftRight core.num.U32.MAX (core.num.U32.leading_zeros id).val = Result.ok mask at hmask
      unfold UScalar.shiftRight at hmask
      have hlt32 : (core.num.U32.leading_zeros id).val < 32 := by omega
      split at hmask
      · have heq := Result.ok_injective hmask; rw [← heq]
        have hmax : core.num.U32.MAX.bv = 4294967295#32 := by
          apply BitVec.eq_of_toNat_eq; simp [core.num.U32.MAX, U32.rMax]
        apply BitVec.eq_of_toNat_eq
        change (core.num.U32.MAX.bv >>> (core.num.U32.leading_zeros id).val).toNat =
          (4294967295#32 >>> (BitVec.ofNat 32 (BitVec.leadingZeros id.bv)).toNat).toNat
        rw [hmax, hclz_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      · have h32 : UScalarTy.U32.numBits = 32 := rfl; omega
    obtain ⟨hnm_contig, hnm_keep⟩ := bv_widen_mask id.bv ei.id_mask.bv (BitVec.ofNat 32 (BitVec.leadingZeros id.bv)) hinv.1 hmask_le hgt
    have hit_eq : it = ⟨ei.slots.slice, 0⟩ ∧ ∀ x, (iback x).val = x.slice.val := by
      unfold MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter core.slice.Slice.iter_mut at hit
      simp only [bind_ok] at hit
      have heq := Result.ok_injective hit; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨rfl, fun _ => rfl⟩
    have hslots_inv : ∀ w ∈ (iback back_it).val, w ≠ 0#u32 → (w &&& mask) ≠ 0#u32 := by
      rw [hit_eq.2]
      refine envIndex_widen_loop_inv (P := fun w => w ≠ 0#u32 → (w &&& mask) ≠ 0#u32)
        (fun it' hit' w hw => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
          exact hit' j (by rw [hit_eq.1]; exact Nat.zero_le _) _ (List.getElem?_eq_getElem hj))
        (fun j _ w hw hne => by
          have hw_mem : w ∈ ei.slots.val := by
            rw [hit_eq.1] at hw; exact List.mem_of_getElem? hw
          have hw_nz : w ≠ 0#u32 := fun h0 => by
            subst h0; exact hne (by apply uscalar_eq_of_bv; change (0#32 &&& _) = 0#32; bv_decide)
          have hold := hinv.2 w hw_mem hw_nz
          intro h0
          have h0' := congrArg UScalar.bv h0
          let wb : BitVec 32 := w.bv
          let mb : BitVec 32 := mask.bv
          let ib : BitVec 32 := ei.id_mask.bv
          have h0'' : (wb &&& ~~~(mb ^^^ ib)) &&& mb = 0#32 := h0'
          have hmb : mb = 4294967295#32 >>> (BitVec.ofNat 32 (BitVec.leadingZeros id.bv)) := hmask_bv
          rw [hmb, hnm_keep wb] at h0''
          exact hold (uscalar_eq_of_bv h0''))
        hloop
    have hmask_contig : mask.bv &&& (mask.bv + BitVec.ofNat _ 1) = 0#_ := by
      let mb : BitVec 32 := mask.bv
      show mb &&& (mb + 1#32) = 0#32
      have hmb : mb = 4294967295#32 >>> (BitVec.ofNat 32 (BitVec.leadingZeros id.bv)) := hmask_bv
      rw [hmb]; exact hnm_contig
    exact hdo _ ⟨hmask_contig, hslots_inv⟩ (by change id.bv.toNat ≤ mask.bv.toNat; rw [hmask_bv]; exact hmask_le) h
  · rename_i hle
    exact hdo ei hinv (Nat.le_of_not_lt hle) h
end Probe
