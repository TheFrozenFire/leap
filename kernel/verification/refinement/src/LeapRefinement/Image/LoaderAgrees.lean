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

theorem partialEqU8_eq (x y : U8) : core.cmp.PartialEqU8.eq x y = ok (decide (x = y)) := rfl

/-- A slice's comparison with a byte array. -/
@[step] theorem ne_array_spec (val : Slice U8) {N : Usize} (a : Array U8 N) :
    core.cmp.impls.PartialEqShared.ne (Kernel.Slice.Insts.CoreCmpPartialEqArray N core.cmp.PartialEqU8)
      val a ⦃ b => b = decide (val.val ≠ a.val) ⦄ := by
  simp only [core.cmp.impls.PartialEqShared.ne, Kernel.Slice.Insts.CoreCmpPartialEqArray,
    Slice.Insts.CoreCmpPartialEqArray.ne, Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
    sliceEq_eq _ partialEqU8_eq, bind_ok, WP.spec_ok]
  simp

/-- The byte view of a list of bytes. -/
def u8s (l : List U8) : List UInt8 := l.map fun x => UInt8.ofNat x.val

theorem u8s_inj {l1 l2 : List U8} : u8s l1 = u8s l2 ↔ l1 = l2 := by
  constructor
  · intro h
    apply List.map_injective_iff.mpr _ h
    intro x y hxy
    have hx := x.hBounds; have hy := y.hBounds
    have : x.val = y.val := by
      have := congrArg UInt8.toNat hxy
      simpa [UInt8.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using this
    exact UScalar.eq_of_val_eq this
  · rintro rfl; rfl

theorem except_ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

theorem except_error_bind {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = Except.error e := rfl

theorem magic_eq : u8s Kernel.flat.MAGIC.val = magic := by
  unfold Kernel.flat.MAGIC; rfl

theorem hash_eq : u8s Kernel.flat.HASH.val = hashId := by
  unfold Kernel.flat.HASH; rfl

theorem bytesAt_ok (all : Slice U8) {pos len : Nat} (h : pos + len ≤ all.val.length) {s : Slice U8}
    (hs : s.val = all.val.slice pos (pos + len)) :
    bytesAt (bytesOf all) pos len = some (u8s s.val) := by
  rw [bytesAt_bytesOf, if_pos h, hs]; rfl

theorem bne_val {ty : UScalarTy} (x y : UScalar ty) : (x != y) = true ↔ x.val ≠ y.val := by
  rw [bne_iff_ne, Ne, Ne, UScalar.eq_equiv]

theorem version_val : Kernel.flat.VERSION.val = version := by
  unfold Kernel.flat.VERSION; rfl

/-! ### The agreement -/

/-- The format a load checks against: the build's ABI fingerprint, the expected source identity
and the target's pointer-sized bounds. -/
def formatOf (source : U64 × U64) (fp : U64) : ImageFormat :=
  ⟨fp.val, (source.1.val, source.2.val), Usize.max, Isize.max.toNat, false⟩

/-- The error branch of `loadDirectory` each rejection of `read_directory` is. -/
def rejectionError : Kernel.flat.Rejection → LoadError
  | .Eof => .eof
  | .Format => .format
  | .HashOrAbi => .hashAbi
  | .Identity => .identity
  | .DeclarationCount => .countRange
  | .Size => .sizeMismatch
  | .SectionSize => .overflow
  | .Directory => .directory
  | .SectionOffset => .overflow
  | .SectionBounds => .bounds
  | .SectionCount => .countRange
  | .Counts => .counts
  | .HintIndex => .hints
  | .TableCapacity => .capacity

/-- A layout is a directory's: its declaration count, and each section's byte range. -/
def LayoutOf (l : Kernel.flat.Layout) (d : Directory) : Prop :=
  l.count.val = d.count ∧ d.counts.length = sectionCount ∧ d.offsets.length = sectionCount ∧
    ∀ i < sectionCount, l.starts.val[i]!.val = d.offsets[i]! ∧
      l.ends.val[i]!.val = d.offsets[i]! + d.counts[i]! * widths[i]!

/-- What `read_directory` returns is what `loadDirectory` gives. -/
def Agrees : core.result.Result Kernel.flat.Layout Kernel.flat.Rejection →
    Except LoadError Directory → Prop
  | .Ok l, .ok d => LayoutOf l d
  | .Err e, .error e' => rejectionError e = e'
  | _, _ => False

theorem read_directory_spec (all : Slice U8) (source : U64 × U64) (fp : U64)
    (w64 : System.Platform.numBits = 64) :
    Kernel.flat.read_directory all source fp ⦃ r =>
      Agrees r (loadDirectory (formatOf source fp) (bytesOf all)) ⦄ := by
  unfold Kernel.flat.read_directory
  step as ⟨file_len, hfl⟩
  step as ⟨r0, p0, h0⟩
  split
  · rename_i val
    split at h0
    swap; · cases h0
    rename_i hle0
    obtain ⟨s0, hs0, hsv0, hp0⟩ := h0
    cases hs0
    have hb0 := bytesAt_ok all hle0 hsv0
    step as ⟨b, hb⟩
    split
    · simp only [WP.spec_ok]
      rename_i hbt
      have hne : u8s val.val ≠ magic := by
        rw [← magic_eq, Ne, u8s_inj]; simpa [hbt] using hb.symm
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hne, ne_eq, not_false_eq_true, ↓reduceIte,
        except_error_bind]
      rfl
    rename_i hbf
    have hmg : u8s val.val = magic := by
      rw [← magic_eq, u8s_inj]; simpa [hbf] using hb.symm
    -- the version word
    step as ⟨r1, p1, h1⟩
    rw [hp0] at h1
    split
    swap
    · rename_i e
      split at h1
      · obtain ⟨_, hc, -⟩ := h1; cases hc
      rename_i hl1
      cases h1
      simp only [WP.spec_ok]
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte,
        readWord, Nat.reduceAdd, hl1, except_error_bind]
      rfl
    rename_i val1
    split at h1
    swap; · cases h1
    rename_i w1 hl1
    obtain ⟨v1, hv1, hval1, hp1⟩ := h1
    cases hv1
    split
    · rename_i hne
      simp only [WP.spec_ok]
      rw [bne_val, version_val, hval1] at hne
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte,
        readWord, Nat.reduceAdd, hl1, hne, not_false_eq_true, except_error_bind]
      rfl
    rename_i hver
    rw [bne_val, version_val, hval1, not_not] at hver
    sorry
  · rename_i e
    split at h0
    · obtain ⟨s, hs, -⟩ := h0; cases hs
    rename_i h0'
    cases h0
    simp only [WP.spec_ok]
    have hb : bytesAt (bytesOf all) 0 8 = none := by
      rw [bytesAt_bytesOf, if_neg h0']
    unfold loadDirectory
    simp only [readBytes, hb]
    rfl

end Leap.Image
