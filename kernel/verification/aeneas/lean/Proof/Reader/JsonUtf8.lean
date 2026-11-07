import Proof.Reader.JsonNumbers
import Proof.Reader.JsonUnicodeEscape

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

/-- Successful UTF-8 decoding identifies the exact encoded bytes of a Rust string. -/
theorem strReads_iff_bytes {s : Str} {text : String} :
    StrReads s text ↔ strBytes s = text.toByteArray := by
  unfold StrReads String.fromUTF8?
  split
  · rename_i hv
    simp only [Option.some.injEq]
    constructor
    · rintro rfl
      rfl
    · intro h
      exact String.toByteArray_inj.mp h
  · rename_i hv
    simp only [reduceCtorEq, false_iff]
    intro h
    exact hv (h ▸ text.isValidUTF8)

/-- ASCII bytes encode the corresponding scalar characters without changing the bytes. -/
theorem json_ascii_encoding (bytes : List U8) (h : ∀ b ∈ bytes, b.val < 128) :
    (bytes.map (fun b => Char.ofNat b.val)).utf8Encode =
      (⟨(bytes.map (fun b => UInt8.ofNat b.val)).toArray⟩ : ByteArray) := by
  have hc : ∀ b ∈ bytes, String.utf8EncodeChar (Char.ofNat b.val) = [UInt8.ofNat b.val] := by
    intro b hb
    have hv : b.val.isValidChar := Or.inl (by have := h b hb; omega)
    have hn : (Char.ofNat b.val).toNat = b.val := by
      simp only [Char.ofNat, dite_eq_left hv]
      rfl
    change (Char.ofNat b.val).val.toNat = b.val at hn
    simp only [String.utf8EncodeChar, hn, Nat.le_of_lt_succ (h b hb), ↓reduceIte]
  have he : (bytes.map (fun b => Char.ofNat b.val)).flatMap String.utf8EncodeChar =
      bytes.map (fun b => UInt8.ofNat b.val) := by
    simp only [List.flatMap_map]
    induction bytes with
    | nil => rfl
    | cons b rest ih =>
      simp only [List.flatMap_cons, List.map_cons, hc b (by simp), List.singleton_append]
      congr 1
      exact ih (fun x hx => h x (by simp [hx])) (fun x hx => hc x (by simp [hx]))
  apply ByteArray.ext
  simp only [List.utf8Encode, he, List.data_toByteArray]

/-- An ASCII byte span has the mathematical string given by its scalar interpretation. -/
theorem strReads_ascii {s : Str} (h : ∀ b ∈ s.val, b.val < 128) :
    StrReads s (String.ofList (s.val.map (fun b => Char.ofNat b.val))) := by
  apply strReads_iff_bytes.mpr
  simpa only [String.toByteArray_ofList, strBytes] using (json_ascii_encoding s.val h).symm

/-- Byte extraction agrees with the generated string model's range representation. -/
theorem strBytes_slice (s : Str) (start stop : Nat)
    (h : stop ≤ s.val.length) :
    strBytes (.from ((s.val.take stop).drop start) (by
      have := s.property
      simp only [List.length_drop, List.length_take]
      omega)) = (strBytes s).extract start stop := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp only [strBytes, Slice.from_val, ByteArray.data_extract, Array.toList_extract,
    List.toList_toArray, List.map_drop, List.map_take]
  rw [List.drop_take]

set_option maxRecDepth 4096 in
private theorem firstByte_bound (b : UInt8) (h : b.IsUTF8FirstByte) :
    b.toNat < 128 ∨ 192 ≤ b.toNat := by
  have all : ∀ n : Fin 256, (UInt8.ofNat n.val).IsUTF8FirstByte → n.val < 128 ∨ 192 ≤ n.val := by decide
  exact all ⟨b.toNat,b.toNat_lt⟩ (by simpa using h)

/-- A decoded UTF-8 position passes the generated boundary test. -/
theorem strReads_boundary {s : Str} {text : String} (h : StrReads s text) (i : Nat)
    (hv : (⟨i⟩ : String.Pos.Raw).IsValid text) : StdModel.charBoundary s i = true := by
  have he := strReads_iff_bytes.mp h
  have hlen : text.utf8ByteSize = s.val.length := by
    rw [← String.size_toByteArray, ← he]
    simp [strBytes, ByteArray.size]
  rw [String.Pos.Raw.isValid_iff_isUTF8FirstByte] at hv
  rcases hv with hv | ⟨hlt, hv⟩
  · have hi : i = s.val.length := by
      simpa only [String.Pos.Raw.ext_iff, String.byteIdx_rawEndPos, hlen] using hv
    simp [StdModel.charBoundary, hi]
  · have hi : i < s.val.length := by
      simpa only [String.Pos.Raw.lt_iff, String.byteIdx_rawEndPos, hlen] using hlt
    have hb := List.getElem?_eq_getElem hi
    simp only [StdModel.charBoundary, Nat.ne_of_lt hi, ↓reduceIte, hb, decide_eq_true_eq]
    have hn : (UInt8.ofNat s.val[i].val).toNat = s.val[i].val := by
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by have := s.val[i].hBounds; scalar_tac)]
    have hc := firstByte_bound (text.getUTF8Byte ⟨i⟩ hlt) hv
    simpa only [String.getUTF8Byte, ← he, strBytes, ByteArray.getElem_eq_getElem_data,
      List.getElem_toArray, List.getElem_map, hn] using hc

/-- A successfully decoded input gives a decoded substring at any two ordered character boundaries. -/
theorem strReads_extract {s : Str} {text : String} (h : StrReads s text)
    {start stop : Usize} (hle : start.val ≤ stop.val) (hb : stop.val ≤ s.val.length)
    (hs : (⟨start.val⟩ : String.Pos.Raw).IsValid text)
    (he : (⟨stop.val⟩ : String.Pos.Raw).IsValid text) :
    ∃ raw decoded,
      core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
        ⟨start, stop⟩ s = ok raw ∧
      raw.val = (s.val.take stop.val).drop start.val ∧ StrReads raw decoded ∧
      decoded.toByteArray = (strBytes s).extract start.val stop.val := by
  let raw : Str := .from ((s.val.take stop.val).drop start.val) (by
    have := s.property
    simp only [List.length_drop, List.length_take]
    omega)
  have hv : (strBytes raw).IsValidUTF8 := by
    rw [strBytes_slice s start.val stop.val hb, strReads_iff_bytes.mp h]
    exact (String.Pos.Raw.isValidUTF8_extract_iff _ _ (by exact hle)
      (by simpa only [String.Pos.Raw.le_iff, String.byteIdx_rawEndPos,
        ← String.size_toByteArray, ← strReads_iff_bytes.mp h, strBytes,
        ByteArray.size, Array.size, List.size_toArray, List.length_map] using hb)).mpr
      (Or.inr ⟨hs, he⟩)
  let decoded := String.fromUTF8 (strBytes raw) hv
  refine ⟨raw, decoded, ?_, by exact Slice.from_val _ _, ?_, ?_⟩
  · simp only [core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index,
      StdModel.strGet, hle, hb, strReads_boundary h _ hs, strReads_boundary h _ he, and_self, ↓reduceDIte, bind_ok]
    rfl
  · exact strReads_iff_bytes.mpr rfl
  · exact (strBytes_slice s start.val stop.val hb)

end

end Kernel.Proof.Reader
