import Proof.Reader.Cursor

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

noncomputable section

/-- The bounded trailing-zero scan returns at most its width. -/
theorem trailingZeros_le (width n : Nat) :
    StdModel.trailingZeros width n ≤ width := by
  induction width generalizing n with
  | zero => simp [StdModel.trailingZeros]
  | succ width ih =>
    simp only [StdModel.trailingZeros]
    split <;> have := ih (n / 2) <;> omega

/-- Every bit below the bounded trailing-zero count is zero. -/
theorem trailingZeros_bit {width n i : Nat}
    (h : i < StdModel.trailingZeros width n) : n.testBit i = false := by
  induction width generalizing n i with
  | zero => simp [StdModel.trailingZeros] at h
  | succ width ih =>
    simp only [StdModel.trailingZeros] at h
    split at h
    · rename_i he
      cases i with
      | zero => simp [Nat.testBit_eq_decide_div_mod_eq, he]
      | succ i => rw [Nat.testBit_succ]; exact ih (by omega)
    · omega

private theorem newline_sub_bit (w : BitVec 64) (j : Nat) (hj : j < 8)
    (h : w.extractLsb' (8 * j) 8 = 10#8) :
    (w - 3472328296227680304#64).getLsbD (8 * j + 7) = true := by
  have hs : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  have hw := w.isLt
  have he := congrArg BitVec.toNat h
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at he
    simp only [BitVec.getLsbD, BitVec.toNat_sub, Nat.testBit_eq_decide_div_mod_eq,
      BitVec.toNat_ofNat, decide_eq_true_eq]
    norm_num at he hw ⊢
    omega

/-- A newline byte sets the SWAR non-digit marker in its own byte, including subtraction borrows. -/
private theorem newline_marker (w : BitVec 64) (j : Nat) (hj : j < 8)
    (h : w.extractLsb' (8 * j) 8 = 10#8) :
    ((((w - 3472328296227680304#64) + 8536140394893047414#64) |||
      (w - 3472328296227680304#64)) &&& 9259542123273814144#64).getLsbD (8 * j + 7) = true := by
  have hsub := newline_sub_bit w j hj h
  have hmask : (9259542123273814144#64).getLsbD (8 * j + 7) = true := by
    have hs : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, hsub, hmask, Bool.or_true, Bool.and_self]

/-- Extracting a byte from a little-endian word recovers its original array byte. -/
theorem from_le_bytes_extract (a : Array U8 8#usize) (j : Nat) (hj : j < 8) :
    (core.num.U64.from_le_bytes a).bv.extractLsb' (8 * j) 8 =
      (a.val[j]'(by have := a.property; scalar_tac)).bv := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]
  change (BitVec.fromLEBytes (a.val.map U8.bv)).getLsbD (8 * j + k) = _
  have hindex : 8 * j + k < 8 * (List.map U8.bv a.val).length := by
    simp only [List.length_map, a.property]
    scalar_tac
  rw [BitVec.getLsbD_eq_getElem hindex, BitVec.fromLEBytes_getElem]
  have hdiv : (8 * j + k) / 8 = j := by omega
  have hmod : (8 * j + k) % 8 = k := by omega
  simp only [hdiv, hmod, List.getElem_map]
  rfl

/-- The SWAR digit count is at most eight and its consumed bytes contain no newline. -/
theorem digit_run_beforeNewline {a : Array U8 8#usize} {len : Usize}
    (h : ingest.digit_run
      (core.num.U64.wrapping_sub (core.num.U64.from_le_bytes a) ingest.ZEROS) = ok len) :
    len.val ≤ 8 ∧ Shell.newline ∉ a.val.take len.val := by
  unfold ingest.digit_run at h
  simp only [lift, bind_ok] at h
  obtain ⟨count, hcount, h⟩ := bind_eq_ok h
  have hc := hcount
  simp only [core.num.U64.trailing_zeros] at hc
  split at hc
  · simp only [Result.ok.injEq] at hc
    have hcountval := congrArg (fun x : U32 => x.val) hc
    simp only [U32.ofNatCore_val_eq] at hcountval
    obtain ⟨quotient, hquot, h⟩ := bind_eq_ok h
    have hdiv := UScalar.div_spec (y := 8#u32) count (by decide)
    obtain ⟨q, hq, hval⟩ := hdiv
    rw [hquot] at hq
    cases Result.ok_injective hq
    cases Result.ok_injective h
    have hcast : (UScalar.cast .Usize quotient).val = quotient.val := by scalar_tac
    have hbound := trailingZeros_le 64
      ((core.num.U64.wrapping_add
        (core.num.U64.wrapping_sub (core.num.U64.from_le_bytes a) ingest.ZEROS)
        8536140394893047414#u64 |||
        core.num.U64.wrapping_sub (core.num.U64.from_le_bytes a) ingest.ZEROS) &&&
        9259542123273814144#u64).val
    refine ⟨by scalar_tac, ?_⟩
    rw [List.mem_take_iff_getElem]
    rintro ⟨j, hj, hb⟩
    have hj8 : j < 8 := by scalar_tac
    have hextract := from_le_bytes_extract a j hj8
    rw [hb] at hextract
    have hm := newline_marker (core.num.U64.from_le_bytes a).bv j hj8 hextract
    have hz := trailingZeros_bit (width := 64)
      (n := ((core.num.U64.wrapping_add
        (core.num.U64.wrapping_sub (core.num.U64.from_le_bytes a) ingest.ZEROS)
        8536140394893047414#u64 |||
        core.num.U64.wrapping_sub (core.num.U64.from_le_bytes a) ingest.ZEROS) &&&
        9259542123273814144#u64).val) (i := 8 * j + 7)
    have hn := hz (by scalar_tac)
    unfold ingest.ZEROS at hn
    change ((((core.num.U64.from_le_bytes a).bv - 3472328296227680304#64 +
      8536140394893047414#64) |||
      ((core.num.U64.from_le_bytes a).bv - 3472328296227680304#64)) &&&
      9259542123273814144#64).getLsbD (8 * j + 7) = false at hn
    rw [hm] at hn
    contradiction
  · simp at hc

/-- A successful SWAR word probe reads exactly eight bytes start its requested offset. -/
theorem swar_word_result {bytes : Slice U8} {start : Usize} {word : U64}
    (h : ingest.swar_natural.closure.Insts.CoreOpsFunctionFnTupleUsizeOptionU64.call
      bytes start = ok (some word)) :
    ∃ a : Array U8 8#usize,
      start.val + 8 ≤ bytes.val.length ∧
      a.val = bytes.val.slice start.val (start.val + 8) ∧
      word = core.num.U64.wrapping_sub (core.num.U64.from_le_bytes a) ingest.ZEROS := by
  unfold ingest.swar_natural.closure.Insts.CoreOpsFunctionFnTupleUsizeOptionU64.call at h
  obtain ⟨stop, hstop, h⟩ := bind_eq_ok h
  have hadd := UScalar.add_equiv start 8#usize
  rw [hstop] at hadd
  simp only [Result.match.ok] at hadd
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get] at h
  split at h
  · rename_i hb
    simp only [bind_ok] at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    have hs := core.array.TryFromArrayCopySlice.try_from.step 8#usize core.marker.CopyU8
      (Slice.from (bytes.val.slice start.val stop.val) (by scalar_tac))
    rw [hr] at hs
    simp only [spec_ok] at hs
    cases r with
    | Err e => cases e; simp [core.result.Result.ok, bind_ok] at h
    | Ok a =>
      simp only [core.result.Result.ok, lift, bind_ok, Result.ok.injEq,
        Option.some.injEq] at h
      refine ⟨a, by scalar_tac, ?_, h.symm⟩
      simpa [hadd.2.1] using hs.1
  · simp [bind_ok] at h

/-- A SWAR digit run consumes a bounded newline-free interval of its source slice. -/
theorem swar_word_run {bytes : Slice U8} {start : Usize} {word : U64} {len : Usize}
    (hw : ingest.swar_natural.closure.Insts.CoreOpsFunctionFnTupleUsizeOptionU64.call
      bytes start = ok (some word))
    (hr : ingest.digit_run word = ok len) :
    len.val ≤ 8 ∧ start.val + len.val ≤ bytes.val.length ∧
      Shell.newline ∉ bytes.val.slice start.val (start.val + len.val) := by
  obtain ⟨a, hb, ha, rfl⟩ := swar_word_result hw
  obtain ⟨hlen, hn⟩ := digit_run_beforeNewline hr
  refine ⟨hlen, by omega, ?_⟩
  have he : a.val.take len.val = bytes.val.slice start.val (start.val + len.val) := by
    rw [ha]
    simp only [List.slice, List.take_drop, List.take_take]
    congr 2
    omega
  exact he ▸ hn

/-- A successful SWAR natural scan consumes a bounded newline-free prefix. -/
theorem swar_natural_beforeNewline {bytes : Slice U8} {n : U64} {len : Usize}
    (h : ingest.swar_natural bytes = ok (some (n, len))) :
    BeforeNewline ⟨bytes, len⟩ := by
  unfold ingest.swar_natural at h
  obtain ⟨w0, hw0, h⟩ := bind_eq_ok h
  cases w0 with
  | none => simp at h
  | some w0 =>
    obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
    obtain ⟨hb0, he0, hn0⟩ := swar_word_run hw0 hr0
    have hprefix : BeforeNewline ⟨bytes, r0⟩ := by
      simpa [BeforeNewline, List.slice] using And.intro he0 hn0
    split at h
    · split at h
      · cases Option.some.inj (Result.ok_injective h)
        exact hprefix
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Option.some.inj (Result.ok_injective h)
        exact hprefix
    · rename_i hb
      have he : r0.val = 8 := by scalar_tac
      obtain ⟨w1, hw1, h⟩ := bind_eq_ok h
      cases w1 with
      | none => simp at h
      | some w1 =>
        obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
        obtain ⟨hb1, he1, hn1⟩ := swar_word_run hw1 hr1
        split at h
        · obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Option.some.inj (Result.ok_injective h)
          simpa [BeforeNewline, he] using hprefix
        · simp at h
        · obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨stop, hs, h⟩ := bind_eq_ok h
          cases Option.some.inj (Result.ok_injective h)
          have hadd := UScalar.add_equiv 8#usize r1
          rw [hs] at hadd
          simp only [Result.match.ok] at hadd
          have hstop : len.val = 8 + r1.val := by scalar_tac
          apply beforeNewline_advance hprefix (stop := len) (by scalar_tac) (by scalar_tac)
          simpa [he, hstop] using hn1

end

end Kernel.Proof.Reader
