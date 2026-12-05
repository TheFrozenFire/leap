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

@[step] theorem try_from_usize_spec (x : U64) :
    Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from x ⦃ r =>
      if x.val ≤ Usize.max then ∃ y : Usize, r = .Ok y ∧ y.val = x.val else r = .Err () ⦄ := by
  simp only [Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from, core.num.tryFromUScalar]
  have hm : UScalar.max .Usize = Usize.max := by simp [UScalar.max, Usize.max, Usize.numBits]
  split
  · rename_i h
    rw [hm] at h
    simp only [WP.spec_ok, h, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    simp only [Usize.max, Usize.numBits] at h
    have e : 2 ^ UScalarTy.Usize.numBits = 2 ^ System.Platform.numBits := rfl
    have := Nat.one_le_two_pow (n := System.Platform.numBits)
    omega
  · rename_i h
    rw [hm] at h
    simp only [WP.spec_ok, h, ↓reduceIte]

theorem header_spec : Kernel.flat.HEADER ⦃ h => h.val = headerLen ⦄ := by
  unfold Kernel.flat.HEADER Kernel.flat.SECTIONS
  step*
  simp_all [headerLen, sectionCount]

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

/-- The checks `loadDirectory` makes after the directory. -/
def tailOf (b : ByteArray) (count : Nat) (counts offsets : List Nat) (last : Nat) :
    Except LoadError Directory := do
  let d : Directory := ⟨count, counts, offsets⟩
  if last ≠ b.size ∨ ¬ countsOK d.countOf (2 ^ 32 - 1) then .error .counts
  if d.countOf HINT_TABLE ≠ hintKeys (d.countOf NODES) (d.countOf NAMES) + 1 then .error .hints
  if leNat b ((d.rangeOf HINT_TABLE).2 - 4) 4 ≠ some (d.countOf HINTS) then .error .hints
  if ¬ capacityOK (d.countOf LEVEL_TABLE) (d.countOf LEVELS) ∨
      ¬ capacityOK (d.countOf NAME_TABLE) (d.countOf NAMES) ∨
      ¬ capacityOK (d.countOf DISPLAY_TABLE) (d.countOf NAMES) then .error .capacity
  .ok d

/-- What the directory loop returns, a rejection or the layout, is what the reading gives. -/
def SumAgrees : (core.result.Result Kernel.flat.Layout Kernel.flat.Rejection ⊕ Kernel.flat.Layout) →
    Except LoadError Directory → Prop
  | .inl r, e => Agrees r e
  | .inr l, e => Agrees (.Ok l) e

/-- The directory loop from section `i` on, with sections below `i` read into the arrays. -/
theorem loop_spec (all : Slice U8) (f : ImageFormat) (hfu : f.usizeMax = Usize.max)
    (hfi : f.isizeMax = Isize.max.toNat) (w64 : System.Platform.numBits = 64)
    (a1 a2 fp file_len : U64) (hfl : file_len.val = (bytesOf all).size) (magic' hash' : Slice U8)
    (length stamp : U64) (count : Usize) (h24 : Array U8 24#usize) (h8 : Array U8 8#usize)
    (ver : U64) (secs : Usize) (end1 : U64) :
    ∀ (n : Nat) (i pos : Usize) (endv : U64) (counts starts ends : Array Usize 17#usize)
      (cs offs : List Nat),
      i.val + n = sectionCount → cs.length = i.val → offs.length = i.val →
      (∀ j < i.val, counts.val[j]!.val = cs[j]! ∧ starts.val[j]!.val = offs[j]! ∧
        ends.val[j]!.val = offs[j]! + cs[j]! * widths[j]!) →
      Kernel.flat.read_directory_loop0 all a1 a2 fp file_len pos magic' hash' length stamp count counts
        starts ends endv i h24 h8 ver secs end1 ⦃ s =>
        SumAgrees s (readEntries f (bytesOf all) n i.val endv.val pos.val >>= fun x =>
          tailOf (bytesOf all) count.val (cs ++ x.1) (offs ++ x.2.1) x.2.2) ⦄ := by
  sorry

theorem read_directory_spec (all : Slice U8) (source : U64 × U64) (fp : U64)
    (w64 : System.Platform.numBits = 64) :
    Kernel.flat.read_directory all source fp ⦃ r =>
      Agrees r (loadDirectory (formatOf source fp) (bytesOf all)) ⦄ := by
  obtain ⟨s1, s2⟩ := source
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
    -- the hash identifier
    step as ⟨r2, p2, h2⟩
    rw [hp1] at h2
    split
    swap
    · rename_i e
      split at h2
      · obtain ⟨_, hc, -⟩ := h2; cases hc
      rename_i hle2
      cases h2
      simp only [WP.spec_ok]
      have hb2 : bytesAt (bytesOf all) (0 + 8 + 8) 24 = none := by rw [bytesAt_bytesOf, if_neg hle2]
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte, readWord, Nat.reduceAdd, hl1, hver, formatOf, Prod.mk.injEq, and_self, and_true, true_and, not_false_eq_true, hb2, except_error_bind]
      rfl
    rename_i val2
    split at h2
    swap; · cases h2
    rename_i hle2
    obtain ⟨s2, hs2, hsv2, hp2⟩ := h2
    cases hs2
    have hb2 := bytesAt_ok all hle2 hsv2
    step as ⟨b2, hb2'⟩
    split
    · simp only [WP.spec_ok]
      rename_i hbt
      have hne : u8s val2.val ≠ hashId := by
        rw [← hash_eq, Ne, u8s_inj]; simpa [hbt] using hb2'.symm
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte, readWord, Nat.reduceAdd, hl1, hver, formatOf, Prod.mk.injEq, and_self, and_true, true_and, not_false_eq_true, hb2, hne, except_error_bind]
      rfl
    rename_i hbf2
    have hhs : u8s val2.val = hashId := by
      rw [← hash_eq, u8s_inj]; simpa [hbf2] using hb2'.symm
    -- the ABI fingerprint
    step as ⟨r3, p3, h3⟩
    rw [hp2] at h3
    split
    swap
    · rename_i e
      split at h3
      · obtain ⟨_, hc, -⟩ := h3; cases hc
      rename_i hl3
      cases h3
      simp only [WP.spec_ok]
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte, readWord, Nat.reduceAdd, hl1, hver, formatOf, Prod.mk.injEq, and_self, and_true, true_and, not_false_eq_true, hb2, hhs, hl3, except_error_bind]
      rfl
    rename_i val3
    split at h3
    swap; · cases h3
    rename_i w3 hl3
    obtain ⟨v3, hv3, hval3, hp3⟩ := h3
    cases hv3
    split
    · rename_i hne
      simp only [WP.spec_ok]
      rw [bne_val, hval3] at hne
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte, readWord, Nat.reduceAdd, hl1, hver, formatOf, Prod.mk.injEq, and_self, and_true, true_and, not_false_eq_true, hb2, hhs, hl3, hne, except_error_bind]
      rfl
    rename_i hc3
    rw [bne_val, hval3, not_not] at hc3
    -- the export identity
    step as ⟨r4, p4, h4⟩
    rw [hp3] at h4
    split
    swap
    · rename_i e
      split at h4
      · obtain ⟨_, hc, -⟩ := h4; cases hc
      rename_i hl4
      cases h4
      simp only [WP.spec_ok]
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte, readWord, Nat.reduceAdd, hl1, hver, formatOf, Prod.mk.injEq, and_self, and_true, true_and, not_false_eq_true, hb2, hhs, hl3, hc3, hl4, except_error_bind]
      rfl
    rename_i val4
    split at h4
    swap; · cases h4
    rename_i w4 hl4
    obtain ⟨v4, hv4, hval4, hp4⟩ := h4
    cases hv4
    step as ⟨r5, p5, h5⟩
    rw [hp4] at h5
    split
    swap
    · rename_i e
      split at h5
      · obtain ⟨_, hc, -⟩ := h5; cases hc
      rename_i hl5
      cases h5
      simp only [WP.spec_ok]
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte, readWord, Nat.reduceAdd, hl1, hver, formatOf, Prod.mk.injEq, and_self, and_true, true_and, not_false_eq_true, hb2, hhs, hl3, hc3, hl4, hl5, except_error_bind]
      rfl
    rename_i val5
    split at h5
    swap; · cases h5
    rename_i w5 hl5
    obtain ⟨v5, hv5, hval5, hp5⟩ := h5
    cases hv5
    split
    · rename_i hne
      simp only [WP.spec_ok]
      rw [bne_val, hval4] at hne
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte, readWord, Nat.reduceAdd, hl1, hver, formatOf, Prod.mk.injEq, and_self, and_true, true_and, not_false_eq_true, hb2, hhs, hl3, hc3, hl4, hl5, hne, except_error_bind, false_and]
      rfl
    rename_i hc4
    rw [bne_val, hval4, not_not] at hc4
    split
    · rename_i hne
      simp only [WP.spec_ok]
      rw [bne_val, hval5] at hne
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte, readWord, Nat.reduceAdd, hl1, hver, formatOf, Prod.mk.injEq, and_self, and_true, true_and, not_false_eq_true, hb2, hhs, hl3, hc3, hl4, hl5, hc4, hne, except_error_bind, and_false]
      rfl
    rename_i hc5
    rw [bne_val, hval5, not_not] at hc5
    -- the declaration count
    step as ⟨r6, p6, h6⟩
    rw [hp5] at h6
    split
    swap
    · rename_i e
      split at h6
      · obtain ⟨_, hc, -⟩ := h6; cases hc
      rename_i hl6
      cases h6
      simp only [WP.spec_ok]
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte, readWord, Nat.reduceAdd, hl1, hver, formatOf, Prod.mk.injEq, and_self, and_true, true_and, not_false_eq_true, hb2, hhs, hl3, hc3, hl4, hl5, hc4, hc5, hl6, except_error_bind]
      rfl
    rename_i val6
    split at h6
    swap; · cases h6
    rename_i w6 hl6
    obtain ⟨v6, hv6, hval6, hp6⟩ := h6
    cases hv6
    step as ⟨r7, hr7⟩
    split at hr7
    swap
    · rename_i hcnt
      subst hr7
      simp only [core.result.Result.map_err_err,
        Kernel.flat.read_directory.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorRejection,
        Kernel.flat.read_directory.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorRejection.call_once,
        bind_ok, bind_tc_ok, WP.spec_ok]
      have hgt : Usize.max < w6 := by omega
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte, readWord, Nat.reduceAdd, hl1, hver, formatOf, Prod.mk.injEq, and_self, and_true, true_and, not_false_eq_true, hb2, hhs, hl3, hc3, hl4, hl5, hc4, hc5, hl6, hl6, gt_iff_lt, hgt, except_error_bind]
      rfl
    rename_i hcnt
    obtain ⟨val7, rfl, hval7⟩ := hr7
    simp only [core.result.Result.map_err_ok, bind_ok, bind_tc_ok]
    have hcnt' : ¬ Usize.max < w6 := by omega
    -- the section count
    step as ⟨r8, p8, h8⟩
    rw [hp6] at h8
    split
    swap
    · rename_i e
      split at h8
      · obtain ⟨_, hc, -⟩ := h8; cases hc
      rename_i hl8
      cases h8
      simp only [WP.spec_ok]
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte, readWord, Nat.reduceAdd, hl1, hver, formatOf, Prod.mk.injEq, and_self, and_true, true_and, not_false_eq_true, hb2, hhs, hl3, hc3, hl4, hl5, hc4, hc5, hl6, gt_iff_lt, hcnt', hl8, except_error_bind]
      rfl
    rename_i val8
    split at h8
    swap; · cases h8
    rename_i w8 hl8
    obtain ⟨v8, hv8, hval8, hp8⟩ := h8
    cases hv8
    step as ⟨i3, hi3⟩
    have hi3v : i3.val = sectionCount := by
      rw [hi3]; unfold Kernel.flat.SECTIONS; rw [UScalar.cast_val_eq]; simp [sectionCount]
    split
    · rename_i hne
      simp only [WP.spec_ok]
      rw [bne_val, hi3v, hval8] at hne
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte, readWord, Nat.reduceAdd, hl1, hver, formatOf, Prod.mk.injEq, and_self, and_true, true_and, not_false_eq_true, hb2, hhs, hl3, hc3, hl4, hl5, hc4, hc5, hl6, gt_iff_lt, hcnt', hl8, hne, except_error_bind]
      rfl
    rename_i hc8
    rw [bne_val, hi3v, hval8, not_not] at hc8
    -- the file length
    step as ⟨r9, p9, h9⟩
    rw [hp8] at h9
    split
    swap
    · rename_i e
      split at h9
      · obtain ⟨_, hc, -⟩ := h9; cases hc
      rename_i hl9
      cases h9
      simp only [WP.spec_ok]
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte, readWord, Nat.reduceAdd, hl1, hver, formatOf, Prod.mk.injEq, and_self, and_true, true_and, not_false_eq_true, hb2, hhs, hl3, hc3, hl4, hl5, hc4, hc5, hl6, gt_iff_lt, hcnt', hl8, hc8, hl9, except_error_bind]
      rfl
    rename_i val9
    split at h9
    swap; · cases h9
    rename_i w9 hl9
    obtain ⟨v9, hv9, hval9, hp9⟩ := h9
    cases hv9
    have hflv : file_len.val = (bytesOf all).size := by
      rw [hfl, bytesOf_size, UScalar.cast_val_eq, Slice.len_val]
      apply Nat.mod_eq_of_lt
      have := Slice.length_ineq all
      have : Usize.max < 2 ^ 64 := by simp [Usize.max, Usize.numBits, w64]
      simp only [UScalarTy.numBits]
      have : all.length = all.val.length := rfl
      omega
    split
    · rename_i hne
      simp only [WP.spec_ok]
      rw [bne_val, hflv, hval9] at hne
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte, readWord, Nat.reduceAdd, hl1, hver, formatOf, Prod.mk.injEq, and_self, and_true, true_and, not_false_eq_true, hb2, hhs, hl3, hc3, hl4, hl5, hc4, hc5, hl6, gt_iff_lt, hcnt', hl8, hc8, hl9, hne, except_error_bind]
      rfl
    rename_i hc9
    rw [bne_val, hflv, hval9, not_not] at hc9
    step with header_spec as ⟨hd, hhd⟩
    have hload : loadDirectory (formatOf (s1, s2) fp) (bytesOf all) =
        (readEntries (formatOf (s1, s2) fp) (bytesOf all) 17 0 headerLen 88 >>= fun x =>
          tailOf (bytesOf all) val7.val x.1 x.2.1 x.2.2) := by
      unfold loadDirectory
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte, readWord, Nat.reduceAdd, hl1, hver, formatOf, Prod.mk.injEq, and_self, and_true, true_and, not_false_eq_true, hb2, hhs, hl3, hc3, hl4, hl5, hc4, hc5, hl6, gt_iff_lt, hcnt', hl8, hc8, hl9, hc9, hval7, hval6, hc9, not_true_eq_false]
      rfl
    rw [hload]
    have hp9' : p9.val = 88 := by rw [hp9]
    step with loop_spec all (formatOf (s1, s2) fp) rfl rfl w64 s1 s2 fp file_len hflv val val2 val4 val5 val7
      Kernel.flat.HASH Kernel.flat.MAGIC Kernel.flat.VERSION Kernel.flat.SECTIONS hd 17 0#usize p9 hd
      (Array.repeat 17#usize 0#usize) (Array.repeat 17#usize 0#usize) (Array.repeat 17#usize 0#usize) [] []
      (by simp [sectionCount]) (by simp) (by simp) (by simp) as ⟨sres, hsres⟩
    rw [hp9', hhd] at hsres
    split <;> simp only [WP.spec_ok] <;> simpa [SumAgrees] using hsres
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
