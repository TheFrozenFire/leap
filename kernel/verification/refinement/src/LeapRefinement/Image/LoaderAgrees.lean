module

public import Kernel
public import LeapRefinement.Image.Directory

/-!
# The extracted loader agrees with the directory reading

`Kernel.flat.read_directory`, the envelope and directory checks of `flat.rs::Image::load` as
extracted, returns on every byte slice, and what it returns is what `loadDirectory` gives on the same
bytes: the same layout on acceptance, the corresponding error on rejection.
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result

/-- The bytes of a slice. -/
def bytesOf (all : Slice U8) : ByteArray := ⟨(all.val.map fun x => UInt8.ofNat x.val).toArray⟩

theorem bytesOf_size (all : Slice U8) : (bytesOf all).size = all.val.length := by
  simp [bytesOf, ByteArray.size, Slice.length]

theorem bytesOf_get (all : Slice U8) {i : Nat} (h : i < all.val.length) :
    ((bytesOf all).get! i).toNat = all.val[i].val := by
  have hi : i < all.val.length := h
  simp [bytesOf, ByteArray.get!, hi]

/-- The bytes of a slice's range, read through its byte view. -/
theorem bytesAt_bytesOf (all : Slice U8) (pos len : Nat) :
    bytesAt (bytesOf all) pos len =
      if pos + len ≤ all.val.length then
        some ((all.val.slice pos (pos + len)).map fun x => UInt8.ofNat x.val)
      else none := by
  unfold bytesAt
  rw [bytesOf_size]
  split
  · rename_i h
    congr 1
    apply List.ext_getElem
    · simp [List.slice]; omega
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      have hi : pos + i < all.val.length := by simp at h1; omega
      rw [← UInt8.toNat_inj, bytesOf_get all hi]
      simp [List.slice, UInt8.toNat_ofNat, Nat.mod_eq_of_lt (all.val[pos + i].hBounds)]
  · rfl

/-- A little-endian word of a slice, read through its byte view. -/
theorem leNat_bytesOf (all : Slice U8) (pos : Nat) :
    leNat (bytesOf all) pos 8 =
      if h : pos + 8 ≤ all.val.length then
        some (all.val[pos].val + 256 * (all.val[pos + 1].val + 256 * (all.val[pos + 2].val +
          256 * (all.val[pos + 3].val + 256 * (all.val[pos + 4].val + 256 * (all.val[pos + 5].val +
          256 * (all.val[pos + 6].val + 256 * all.val[pos + 7].val)))))))
      else none := by
  unfold leNat
  rw [bytesOf_size]
  split
  · rename_i h
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.foldr_cons,
      List.foldr_nil]
    rw [bytesOf_get all (by omega), bytesOf_get all (by omega), bytesOf_get all (by omega),
      bytesOf_get all (by omega), bytesOf_get all (by omega), bytesOf_get all (by omega),
      bytesOf_get all (by omega), bytesOf_get all (by omega)]
    simp only [Nat.add_zero, Nat.mul_zero]
  · rename_i h
    simp [h]

/-- `flat::take`: the `len` bytes at the cursor and the advanced cursor, or a short read. -/
theorem take_eq (all : Slice U8) (pos len : Usize) :
    ∃ r pos', Kernel.flat.take all pos len = ok (r, pos') ∧
      if pos.val + len.val ≤ all.val.length then
        ∃ s, r = .Ok s ∧ s.val = all.val.slice pos.val (pos.val + len.val) ∧
          pos'.val = pos.val + len.val
      else r = .Err .Eof := by
  have hadd := Usize.checked_add_bv_spec pos len
  have hlen := Slice.len_val all
  have hmax := Slice.length_ineq all
  unfold Kernel.flat.take
  split at hadd
  · rename_i z hz
    obtain ⟨-, hzv, -⟩ := hadd
    simp only [hz, lift, bind_ok, core.option.Option.ok_or_some]
    by_cases hb : z > Slice.len all
    · have : ¬ pos.val + len.val ≤ all.val.length := by scalar_tac
      simp only [hb, ↓reduceIte, this]
      exact ⟨_, _, rfl, rfl⟩
    · have hle : pos.val + len.val ≤ all.val.length := by scalar_tac
      simp only [hb, ↓reduceIte, hle, core.slice.index.Slice.index,
        core.slice.index.SliceIndexRangeUsizeSlice, core.slice.index.SliceIndexRangeUsizeSlice.index]
      have hc : pos ≤ z ∧ z ≤ all.val.length := by scalar_tac
      simp only [hc, and_self, ↓reduceIte, bind_ok]
      exact ⟨_, _, rfl, _, rfl, by simp [hzv], hzv⟩
  · rename_i hz
    simp only [hz, lift, bind_ok, core.option.Option.ok_or_none]
    have : ¬ pos.val + len.val ≤ all.val.length := by scalar_tac
    simp only [this, ↓reduceIte]
    exact ⟨_, _, rfl, rfl⟩

/-- Eight bytes or-ed at their little-endian shifts are their sum at those weights. -/
theorem le8_bv (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (b0.setWidth 64 ||| (b1.setWidth 64).shiftLeft 8 ||| (b2.setWidth 64).shiftLeft 16 |||
      (b3.setWidth 64).shiftLeft 24 ||| (b4.setWidth 64).shiftLeft 32 |||
      (b5.setWidth 64).shiftLeft 40 ||| (b6.setWidth 64).shiftLeft 48 |||
      (b7.setWidth 64).shiftLeft 56) =
    b0.setWidth 64 + b1.setWidth 64 * 0x100 + b2.setWidth 64 * 0x10000 +
      b3.setWidth 64 * 0x1000000 + b4.setWidth 64 * 0x100000000 +
      b5.setWidth 64 * 0x10000000000 + b6.setWidth 64 * 0x1000000000000 +
      b7.setWidth 64 * 0x100000000000000 := by
  bv_decide

/-- The weighted sum of eight bytes does not wrap. -/
theorem le8_sum_toNat (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (b0.setWidth 64 + b1.setWidth 64 * 0x100 + b2.setWidth 64 * 0x10000 +
      b3.setWidth 64 * 0x1000000 + b4.setWidth 64 * 0x100000000 +
      b5.setWidth 64 * 0x10000000000 + b6.setWidth 64 * 0x1000000000000 +
      b7.setWidth 64 * 0x100000000000000).toNat =
    b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * (b4.toNat + 256 * (b5.toNat +
      256 * (b6.toNat + 256 * b7.toNat)))))) := by
  bv_omega

/-- The value `flat::word` assembles from eight bytes. -/
theorem le8_val (x0 x1 x2 x3 x4 x5 x6 x7 : U8) :
    ((((((((UScalar.cast .U64 x0 |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 x1) 8#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 x2) 16#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 x3) 24#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 x4) 32#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 x5) 40#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 x6) 48#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 x7) 56#i32)).val =
    x0.val + 256 * (x1.val + 256 * (x2.val + 256 * (x3.val + 256 * (x4.val + 256 * (x5.val +
      256 * (x6.val + 256 * x7.val)))))) := by
  have c : ∀ x : U8, (UScalar.cast .U64 x).bv = x.bv.setWidth 64 := fun x => rfl
  have k8 : ((8#i32 : I32).bv.toNat % UScalarTy.U64.numBits) = 8 := by decide
  have k16 : ((16#i32 : I32).bv.toNat % UScalarTy.U64.numBits) = 16 := by decide
  have k24 : ((24#i32 : I32).bv.toNat % UScalarTy.U64.numBits) = 24 := by decide
  have k32 : ((32#i32 : I32).bv.toNat % UScalarTy.U64.numBits) = 32 := by decide
  have k40 : ((40#i32 : I32).bv.toNat % UScalarTy.U64.numBits) = 40 := by decide
  have k48 : ((48#i32 : I32).bv.toNat % UScalarTy.U64.numBits) = 48 := by decide
  have k56 : ((56#i32 : I32).bv.toNat % UScalarTy.U64.numBits) = 56 := by decide
  simp only [UScalar.val, UScalar.bv_or, UScalar.wrapping_shl_IScalar_bv_eq, c, k8, k16, k24, k32, k40,
    k48, k56, le8_bv]
  have := x0.bv.isLt; have := x1.bv.isLt; have := x2.bv.isLt; have := x3.bv.isLt
  have := x4.bv.isLt; have := x5.bv.isLt; have := x6.bv.isLt; have := x7.bv.isLt
  rw [UScalarTy.U64_numBits_eq] at *
  rw [le8_bv, le8_sum_toNat]

/-- `flat::word`: the little-endian word at the cursor and the advanced cursor, or a short read. -/
theorem word_eq (all : Slice U8) (pos : Usize) :
    ∃ r pos', Kernel.flat.word all pos = ok (r, pos') ∧
      match leNat (bytesOf all) pos.val 8 with
      | some w => ∃ v : U64, r = .Ok v ∧ v.val = w ∧ pos'.val = pos.val + 8
      | none => r = .Err .Eof := by
  obtain ⟨r, pos', ht, hr⟩ := take_eq all pos 8#usize
  unfold Kernel.flat.word
  rw [ht, leNat_bytesOf]
  have h8 : (8#usize : Usize).val = 8 := rfl
  rw [h8] at hr
  split at hr
  · rename_i hle
    obtain ⟨s, rfl, hs, hp⟩ := hr
    rw [dif_pos hle]
    have hlen : s.val.length = 8 := by rw [hs]; simp [List.slice]; omega
    have get : ∀ k (hk : k < 8), s.val[k]? = some (all.val[pos.val + k]'(by omega)) := by
      intro k hk
      rw [hs]
      simp [List.slice, List.getElem?_take, List.getElem?_drop, hk]
    have g0 := get 0 (by omega); have g1 := get 1 (by omega); have g2 := get 2 (by omega)
    have g3 := get 3 (by omega); have g4 := get 4 (by omega); have g5 := get 5 (by omega)
    have g6 := get 6 (by omega); have g7 := get 7 (by omega)
    have u0 : (0#usize : Usize).val = 0 := rfl
    have u1 : (1#usize : Usize).val = 1 := rfl
    have u2 : (2#usize : Usize).val = 2 := rfl
    have u3 : (3#usize : Usize).val = 3 := rfl
    have u4 : (4#usize : Usize).val = 4 := rfl
    have u5 : (5#usize : Usize).val = 5 := rfl
    have u6 : (6#usize : Usize).val = 6 := rfl
    have u7 : (7#usize : Usize).val = 7 := rfl
    refine ⟨.Ok (((((((UScalar.cast .U64 (all.val[pos.val + 0]'(by omega)) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 (all.val[pos.val + 1]'(by omega))) 8#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 (all.val[pos.val + 2]'(by omega))) 16#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 (all.val[pos.val + 3]'(by omega))) 24#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 (all.val[pos.val + 4]'(by omega))) 32#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 (all.val[pos.val + 5]'(by omega))) 40#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 (all.val[pos.val + 6]'(by omega))) 48#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 (all.val[pos.val + 7]'(by omega))) 56#i32), pos', ?_, _, rfl, ?_, hp⟩
    · simp [Slice.index_usize, Slice.getElem?_Usize_eq, u0, u1, u2, u3, u4, u5, u6, u7, g0, g1, g2, g3,
        g4, g5, g6, g7, lift]
    · rw [le8_val]
      simp only [Nat.add_zero]
  · rename_i hle
    rw [dif_neg hle]
    subst hr
    exact ⟨_, _, by simp only [bind_ok]; rfl, rfl⟩

/-- `flat::word` as a step specification. -/
@[step] theorem word_spec (all : Slice U8) (pos : Usize) :
    Kernel.flat.word all pos ⦃ r pos' =>
      match leNat (bytesOf all) pos.val 8 with
      | some w => ∃ v : U64, r = .Ok v ∧ v.val = w ∧ pos'.val = pos.val + 8
      | none => r = .Err .Eof ⦄ := by
  obtain ⟨r, pos', h, hr⟩ := word_eq all pos
  rw [h]
  simp only [WP.spec_ok]
  exact hr

/-- `flat::take` as a step specification. -/
@[step] theorem take_spec (all : Slice U8) (pos len : Usize) :
    Kernel.flat.take all pos len ⦃ r pos' =>
      if pos.val + len.val ≤ all.val.length then
        ∃ s, r = .Ok s ∧ s.val = all.val.slice pos.val (pos.val + len.val) ∧
          pos'.val = pos.val + len.val
      else r = .Err .Eof ⦄ := by
  obtain ⟨r, pos', h, hr⟩ := take_eq all pos len
  rw [h]
  simp only [WP.spec_ok]
  exact hr

/-- Slice equality by a decidable element equality. -/
theorem sliceEq_eq {T : Type} [DecidableEq T] (cmp : core.cmp.PartialEq T T)
    (hp : ∀ x y, cmp.eq x y = ok (decide (x = y))) (a b : Slice T) :
    StdModel.sliceEq cmp a b = ok (decide (a.val = b.val)) := by
  unfold StdModel.sliceEq
  split
  · rename_i hlen
    suffices ∀ l1 l2 : List T, l1.length = l2.length →
        List.allM (fun (xy : T × T) => cmp.eq xy.1 xy.2) (l1.zip l2) = ok (decide (l1 = l2)) from
      this _ _ hlen
    intro l1
    induction l1 with
    | nil => intro l2 h; cases l2 <;> simp_all [List.allM_nil, pure]
    | cons x xs ih =>
      intro l2 h
      cases l2 with
      | nil => simp at h
      | cons y ys =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        simp only [List.zip_cons_cons, List.allM_cons, hp, bind_ok]
        by_cases hxy : x = y
        · simp only [hp] at ih
          simpa [hxy] using ih ys h
        · simp [hxy, pure]
  · rename_i hlen
    congr 1
    simp only [Bool.false_eq, decide_eq_false_iff_not]
    intro e; exact hlen (by rw [e])

example : ∀ x y : U8, core.cmp.PartialEqU8.eq x y = ok (decide (x = y)) := by
  intro x y; rfl

end Leap.Image
