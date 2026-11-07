import Proof.Reader.JsonUnicodeComplete
import Proof.Reader.JsonUtf8Boundaries

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

/-- A byte-level total-correctness specification supplies an actual successful return. -/
theorem json_spec_returns {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ x, m = ok x ∧ P x := by
  cases m using Result.cases with
  | ret x => exact ⟨x, rfl, by simpa only [spec_ok] using h⟩
  | vis e k => simp only [spec_vis] at h
  | div => simp only [spec_div] at h

/-- A character sequence's parser encoding has its exact UTF-8 byte length. -/
theorem jsonUtf8_length (cs : List Char) :
    (jsonUtf8 cs).length = (String.ofList cs).utf8ByteSize := by
  rw [← String.size_toByteArray, String.toByteArray_ofList]
  simp only [List.utf8Encode, List.size_toByteArray, jsonUtf8, List.length_map]

/-- The parser's encoding reads as the corresponding mathematical string. -/
theorem strReads_of_utf8 {s : Str} {cs : List Char} (h : s.val = jsonUtf8 cs) :
    StrReads s (String.ofList cs) := by
  apply strReads_iff_bytes.mpr
  apply ByteArray.ext
  simp only [strBytes, h, jsonUtf8_native, String.toByteArray_ofList,
    List.utf8Encode, List.data_toByteArray]

/-- Generated string indexing between character-prefix lengths reads exactly the intervening characters. -/
@[step] theorem json_str_between {raw : Str} {before middle after : List Char}
    {start stop : Usize} (hraw : StrReads raw (String.ofList (before ++ middle ++ after)))
    (hs : start.val = (jsonUtf8 before).length)
    (he : stop.val = (jsonUtf8 (before ++ middle)).length) :
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index ⟨start, stop⟩ raw
      ⦃ part => part.val = jsonUtf8 middle ∧ StrReads part (String.ofList middle) ⦄ := by
  have hbytes : raw.val = jsonUtf8 before ++ jsonUtf8 middle ++ jsonUtf8 after := by
    simpa only [String.toList_ofList, jsonUtf8_append] using strReads_utf8 hraw
  have hle : start.val ≤ stop.val := by simp only [hs, he, jsonUtf8_append, List.length_append]; omega
  have hb : stop.val ≤ raw.val.length := by simp only [he, hbytes, jsonUtf8_append, List.length_append]; omega
  have startValid : (⟨start.val⟩ : String.Pos.Raw).IsValid
      (String.ofList (before ++ middle ++ after)) := by
    apply String.Pos.Raw.isValid_iff_exists_append.mpr
    refine ⟨String.ofList before, String.ofList (middle ++ after), ?_, ?_⟩
    · simp only [String.ofList_append, String.append_assoc]
    · apply String.Pos.Raw.ext
      simp only [String.byteIdx_rawEndPos, hs, jsonUtf8_length]
  have stopValid : (⟨stop.val⟩ : String.Pos.Raw).IsValid
      (String.ofList (before ++ middle ++ after)) := by
    apply String.Pos.Raw.isValid_iff_exists_append.mpr
    refine ⟨String.ofList (before ++ middle), String.ofList after, ?_, ?_⟩
    · simp only [String.ofList_append]
    · apply String.Pos.Raw.ext
      simp only [String.byteIdx_rawEndPos, he, jsonUtf8_length]
  obtain ⟨part, decoded, hindex, hpart, _, _⟩ := strReads_extract hraw hle hb startValid stopValid
  rw [hindex]
  simp only [spec_ok]
  have hpart' : part.val = jsonUtf8 middle := by
    rw [hpart, hbytes, he, jsonUtf8_append,
      List.take_left, hs, List.drop_left]
  exact ⟨hpart', strReads_of_utf8 hpart'⟩

/-- Appending a decoded Rust string appends precisely its mathematical characters. -/
@[step] theorem json_push_str {raw : Str} {text out : String} (h : StrReads raw text) :
    alloc.string.String.push_str out raw ⦃ value => value = out ++ text ⦄ := by
  unfold StrReads strBytes at h
  simp only [alloc.string.String.push_str, StdModel.stringOfStr, h, bind_ok, spec_ok]

set_option backward.isDefEq.respectTransparency false in
/-- The decoder skips a run of ordinary bytes without changing its output or pending-run boundary. -/
theorem json_decode_skip (count : Nat) (raw : Str) (bytes : Slice U8) (out : String)
    (run at_ stop : Usize) (hstop : stop.val = at_.val + count)
    (hb : stop.val ≤ bytes.val.length)
    (hplain : ∀ i, at_.val ≤ i → i < stop.val → bytes.val[i]? ≠ some 92#u8) :
    json.decode_loop raw bytes out run at_ = json.decode_loop raw bytes out run stop := by
  induction count generalizing at_ with
  | zero =>
    have he : at_ = stop := UScalar.eq_of_val_eq (by omega)
    rw [he]
  | succ count ih =>
    have hi : at_.val < bytes.val.length := by omega
    have hindex : Slice.index_usize bytes at_ = ok bytes.val[at_.val] := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hi]
    have hne : bytes.val[at_.val] ≠ 92#u8 := by
      intro he
      apply hplain at_.val (by omega) (by omega)
      rw [List.getElem?_eq_getElem hi, he]
    obtain ⟨next, hn, hval⟩ := json_spec_returns (Usize.add_spec (x := at_) (y := 1#usize) (by
      have := bytes.property
      scalar_tac))
    conv_lhs => rw [json.decode_loop.eq_def]
    have hguard : at_ < Slice.len bytes := by scalar_tac
    have hnval : bytes.val[at_.val].val ≠ 92 := fun he => hne (UScalar.eq_of_val_eq he)
    simp only [hguard, ↓reduceIte, hindex, bind_ok]
    split
    · rw [hn, bind_ok]
      exact ih next (by scalar_tac) (fun i hl hr => hplain i (by scalar_tac) hr)
    · rename_i hfalse
      have heq : bytes.val[at_.val].val = 92 := by simpa using hfalse
      exact (hnval heq).elim

end

end Kernel.Proof.Reader
