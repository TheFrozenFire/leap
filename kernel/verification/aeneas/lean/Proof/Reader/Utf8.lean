module

public import Proof.Spec.History
import all Init.Data.String.Basic
import all Init.Data.String.Decode

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Reader

noncomputable section

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

private theorem utf8_chunk_valid (bytes : ByteArray) (hpos : 0 < bytes.size)
    (hv : bytes.validateUTF8At 0 = true)
    (hs : ∀ h : bytes[0].IsUTF8FirstByte, bytes[0].utf8ByteSize h = bytes.size) :
    bytes.IsValidUTF8 := by
  rw [← ByteArray.validateUTF8_eq_true_iff]
  unfold ByteArray.validateUTF8
  rw [ByteArray.validateUTF8.go]
  simp only [hpos, ↓reduceDIte]
  split
  · next he => simp [hv] at he
  · simp only [hs, Nat.zero_add]
    rw [ByteArray.validateUTF8.go]
    simp

private theorem utf8_one (a : UInt8) (ha : a < 0x80) :
    ([a].toByteArray).IsValidUTF8 := by
  have hm : a &&& 0x80 = 0 := by bv_decide
  apply utf8_chunk_valid _ (by simp)
  · unfold ByteArray.validateUTF8At
    split
    · split <;> simp_all [ByteArray.utf8DecodeChar?.parseFirstByte,
        ByteArray.utf8DecodeChar?.verify₁, List.getElem_toByteArray]
    · simp_all
  · intro h
    simp [UInt8.utf8ByteSize, List.getElem_toByteArray, hm]

private theorem utf8_two (a b : UInt8) (ha : 0xc2 ≤ a ∧ a ≤ 0xdf)
    (hb : 0x80 ≤ b ∧ b ≤ 0xbf) : ([a, b].toByteArray).IsValidUTF8 := by
  have hm0 : a &&& 0x80 ≠ 0 := by bv_decide
  have hm1 : a &&& 0xe0 = 0xc0 := by bv_decide
  have hv : ByteArray.utf8DecodeChar?.verify₂ a b = true := by
    simp only [ByteArray.utf8DecodeChar?.verify₂,
      ByteArray.utf8DecodeChar?.isInvalidContinuationByte,
      ByteArray.utf8DecodeChar?.assemble₂Unchecked, bne]
    bv_decide
  apply utf8_chunk_valid _ (by simp)
  · unfold ByteArray.validateUTF8At
    split
    · split <;> simp_all [ByteArray.utf8DecodeChar?.parseFirstByte, ByteArray.utf8DecodeChar?.verify₁, List.getElem_toByteArray]
    · simp_all
  · intro h
    simp [UInt8.utf8ByteSize, List.getElem_toByteArray, hm0, hm1]

private theorem utf8_three (a b c : UInt8) (ha : 0xe0 ≤ a ∧ a ≤ 0xef)
    (hb : if a = 0xe0 then 0xa0 ≤ b ∧ b ≤ 0xbf else
      if a = 0xed then 0x80 ≤ b ∧ b ≤ 0x9f else 0x80 ≤ b ∧ b ≤ 0xbf)
    (hc : 0x80 ≤ c ∧ c ≤ 0xbf) : ([a, b, c].toByteArray).IsValidUTF8 := by
  have hm0 : a &&& 0x80 ≠ 0 := by bv_decide
  have hm1 : a &&& 0xe0 ≠ 0xc0 := by bv_decide
  have hm2 : a &&& 0xf0 = 0xe0 := by bv_decide
  have hv : ByteArray.utf8DecodeChar?.verify₃ a b c = true := by
    simp only [ByteArray.utf8DecodeChar?.verify₃,
      ByteArray.utf8DecodeChar?.isInvalidContinuationByte,
      ByteArray.utf8DecodeChar?.assemble₃Unchecked, bne]
    try split_ifs at hb
    all_goals bv_decide
  apply utf8_chunk_valid _ (by simp)
  · unfold ByteArray.validateUTF8At
    split
    · split <;> simp_all [ByteArray.utf8DecodeChar?.parseFirstByte, ByteArray.utf8DecodeChar?.verify₁, List.getElem_toByteArray]
    · simp_all
  · intro h
    simp [UInt8.utf8ByteSize, List.getElem_toByteArray, hm0, hm1, hm2]

private theorem utf8_four (a b c d : UInt8) (ha : 0xf0 ≤ a ∧ a ≤ 0xf4)
    (hb : if a = 0xf0 then 0x90 ≤ b ∧ b ≤ 0xbf else
      if a = 0xf4 then 0x80 ≤ b ∧ b ≤ 0x8f else 0x80 ≤ b ∧ b ≤ 0xbf)
    (hc : 0x80 ≤ c ∧ c ≤ 0xbf) (hd : 0x80 ≤ d ∧ d ≤ 0xbf) :
    ([a, b, c, d].toByteArray).IsValidUTF8 := by
  have hm0 : a &&& 0x80 ≠ 0 := by bv_decide
  have hm1 : a &&& 0xe0 ≠ 0xc0 := by bv_decide
  have hm2 : a &&& 0xf0 ≠ 0xe0 := by bv_decide
  have hm3 : a &&& 0xf8 = 0xf0 := by bv_decide
  have hv : ByteArray.utf8DecodeChar?.verify₄ a b c d = true := by
    simp only [ByteArray.utf8DecodeChar?.verify₄,
      ByteArray.utf8DecodeChar?.isInvalidContinuationByte,
      ByteArray.utf8DecodeChar?.assemble₄Unchecked, bne]
    try split_ifs at hb
    all_goals bv_decide
  apply utf8_chunk_valid _ (by simp)
  · unfold ByteArray.validateUTF8At
    split
    · split <;> simp_all [ByteArray.utf8DecodeChar?.parseFirstByte, ByteArray.utf8DecodeChar?.verify₁, List.getElem_toByteArray]
    · simp_all
  · intro h
    simp [UInt8.utf8ByteSize, List.getElem_toByteArray, hm0, hm1, hm2]

private theorem byte_nat (b : U8) : (UInt8.ofNat b.val).toNat = b.val := by
  simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt b.hmax]

/-- Rust's bytewise UTF-8 validation accepts only valid Lean UTF-8 byte arrays. -/
theorem utf8_error_valid (bytes : List U8) (offset : Nat)
    (h : StdModel.utf8Error bytes offset = none) :
    (bytes.map (fun b => UInt8.ofNat b.val)).toByteArray.IsValidUTF8 := by
  fun_induction StdModel.utf8Error bytes offset <;> simp_all only [Option.some_ne_none]
  case case1 => exact .intro [] rfl
  case case2 a rest offset ha ih =>
    have hv := utf8_one (UInt8.ofNat a.val) (by simpa [UInt8.lt_iff_toNat_lt, byte_nat] using ha)
    simpa [← List.toByteArray_append] using hv.append (ih trivial)
  case case4 a offset hnot ha b tail hb ih =>
    have hv := utf8_two (UInt8.ofNat a.val) (UInt8.ofNat b.val)
      (by simpa [UInt8.le_iff_toNat_le, byte_nat] using ha)
      (by simpa [UInt8.le_iff_toNat_le, byte_nat] using hb)
    simpa [← List.toByteArray_append] using hv.append (ih trivial)
  case case8 a offset hnot hnot2 ha b hb c tail hc ih =>
    have hv := utf8_three (UInt8.ofNat a.val) (UInt8.ofNat b.val) (UInt8.ofNat c.val)
      (by simpa [UInt8.le_iff_toNat_le, byte_nat] using ha)
      (by simpa only [UInt8.le_iff_toNat_le, ← UInt8.toNat_inj, byte_nat, UInt8.reduceToNat] using hb)
      (by simpa [UInt8.le_iff_toNat_le, byte_nat] using hc)
    simpa [← List.toByteArray_append] using hv.append (ih trivial)
  case case14 a offset hn1 hn2 hn3 ha b hb c hc d tail hd ih =>
    have hv := utf8_four (UInt8.ofNat a.val) (UInt8.ofNat b.val) (UInt8.ofNat c.val) (UInt8.ofNat d.val)
      (by simpa [UInt8.le_iff_toNat_le, byte_nat] using ha)
      (by simpa only [UInt8.le_iff_toNat_le, ← UInt8.toNat_inj, byte_nat, UInt8.reduceToNat] using hb)
      (by simpa [UInt8.le_iff_toNat_le, byte_nat] using hc)
      (by simpa [UInt8.le_iff_toNat_le, byte_nat] using hd)
    simpa [← List.toByteArray_append] using hv.append (ih trivial)

/-- A successful generated UTF-8 conversion has a mathematical string reading. -/
theorem from_utf8_readable {bytes : Slice U8} {text : Str}
    (h : core.str.converts.from_utf8 bytes = ok (.Ok text)) :
    ∃ value, Spec.StrReads text value := by
  unfold core.str.converts.from_utf8 at h
  split at h
  · next hv =>
    cases Result.ok_injective h
    have hvalid := utf8_error_valid bytes.val 0 hv
    have he : Spec.strBytes bytes = (bytes.val.map (fun b => UInt8.ofNat b.val)).toByteArray := by
      apply ByteArray.ext
      simp [Spec.strBytes]
    have hv' : (Spec.strBytes bytes).IsValidUTF8 := he.symm ▸ hvalid
    exact ⟨String.fromUTF8 (Spec.strBytes bytes) hv', by simp [Spec.StrReads, String.fromUTF8?, hv']⟩
  · simp at h

end
end Kernel.Proof.Reader
