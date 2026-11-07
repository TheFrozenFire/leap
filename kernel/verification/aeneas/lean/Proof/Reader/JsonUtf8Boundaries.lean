import Proof.Reader.JsonStringGrammar

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

/-- Successful decoding preserves the input's exact byte length. -/
theorem strReads_length {s : Str} {text : String} (h : StrReads s text) :
    text.utf8ByteSize = s.val.length := by
  rw [← String.size_toByteArray, ← strReads_iff_bytes.mp h]
  simp [strBytes, ByteArray.size]

set_option maxRecDepth 4096 in
private theorem ascii_first_byte (b : UInt8) (hb : b < (128 : UInt8)) : b.IsUTF8FirstByte := by
  have all : ∀ n : Fin 256, UInt8.ofNat n.val < (128 : UInt8) → (UInt8.ofNat n.val).IsUTF8FirstByte := by decide
  simpa using all ⟨b.toNat,b.toNat_lt⟩ (by simpa using hb)

/-- An ASCII byte in a valid UTF-8 input lies at a character boundary. -/
theorem strReads_ascii_boundary {s : Str} {text : String} {i : Nat} {b : U8}
    (h : StrReads s text) (hb : s.val[i]? = some b) (ha : b.val < 128) :
    (⟨i⟩ : String.Pos.Raw).IsValid text := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hb
  apply String.Pos.Raw.isValid_iff_isUTF8FirstByte.mpr
  have hlt : (⟨i⟩ : String.Pos.Raw) < text.rawEndPos := by
    simpa only [String.Pos.Raw.lt_iff, String.byteIdx_rawEndPos, strReads_length h] using hi
  refine Or.inr ⟨hlt, ?_⟩
  have hnative : text.getUTF8Byte ⟨i⟩ hlt = UInt8.ofNat b.val := by
    simp only [String.getUTF8Byte, ← strReads_iff_bytes.mp h, strBytes,
      ByteArray.getElem_eq_getElem_data, List.getElem_toArray, List.getElem_map, he]
  rw [hnative]
  apply ascii_first_byte
  change (UInt8.ofNat b.val).toNat < (128 : UInt8).toNat
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact ha

/-- A one-byte ASCII interval encodes exactly its scalar character. -/
theorem strBytes_ascii_one {s : Str} {i : Nat} {b : U8}
    (hb : s.val[i]? = some b) (ha : b.val < 128) :
    (strBytes s).extract i (i+1) = [Char.ofNat b.val].utf8Encode := by
  have henc := json_ascii_encoding [b] (by simpa using ha)
  simp only [List.map_cons, List.map_nil] at henc
  rw [henc]
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp only [strBytes, ByteArray.data_extract, Array.toList_extract, List.toList_toArray]
  simp only [List.extract_eq_take_drop, Nat.add_sub_cancel_left]
  rw [← List.map_drop, ← List.map_take]
  have hi := (List.getElem?_eq_some_iff.mp hb).1
  rw [List.drop_eq_getElem_cons hi]
  simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
    (List.getElem?_eq_some_iff.mp hb).2]

/-- The position immediately after an ASCII byte is a UTF-8 boundary, including at the input's end. -/
theorem strReads_after_ascii_boundary {s : Str} {text : String} {i : Nat} {b : U8}
    (h : StrReads s text) (hb : s.val[i]? = some b) (ha : b.val < 128) :
    (⟨i+1⟩ : String.Pos.Raw).IsValid text := by
  have hstart := strReads_ascii_boundary h hb ha
  have hlt := (List.getElem?_eq_some_iff.mp hb).1
  apply String.Pos.Raw.isValid_iff_isValidUTF8_extract_zero.mpr
  refine ⟨?_, ?_⟩
  · simp only [String.Pos.Raw.le_iff, String.byteIdx_rawEndPos, strReads_length h]
    omega
  · change (text.toByteArray.extract 0 (i+1)).IsValidUTF8
    rw [ByteArray.extract_eq_extract_append_extract i (by omega) (by omega)]
    apply ByteArray.IsValidUTF8.append hstart.isValidUTF8_extract_zero
    rw [← strReads_iff_bytes.mp h, strBytes_ascii_one hb ha]
    exact ByteArray.isValidUTF8_utf8Encode

end

end Kernel.Proof.Reader
