import Proof.Reader.JsonDecodeLoop

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- A scan with no escapes contains no backslash byte. -/
theorem json_scan_unescaped {bs : List U8} {escaped : Bool} (h : JsonStringScan bs escaped)
    (he : escaped = false) : 92#u8 ∉ bs := by
  induction h with
  | nil => simp
  | plain _ _ hn _ ih => simpa only [List.mem_cons, not_or] using And.intro (Ne.symm hn) (ih he)
  | escape _ _ _ _ => cases he

/-- A declarative string without a backslash is its own decoded character sequence. -/
theorem json_string_unescaped {source decoded : List Char} (h : JsonString source decoded)
    (hn : '\\' ∉ source) : decoded = source := by
  induction h with
  | nil => rfl
  | @cons chunk rest c cs hc hr ih =>
    have hrest : '\\' ∉ rest := fun hm => hn (List.mem_append_right chunk hm)
    rw [ih hrest]
    cases hc with
    | plain _ _ _ => rfl
    | escape _ => exact (hn (by simp)).elim
    | unicode _ _ _ _ => exact (hn (by simp)).elim
    | surrogate _ _ _ _ _ _ _ => exact (hn (by simp)).elim

/-- A character appearing in a source contributes every byte of its UTF-8 encoding. -/
theorem jsonUtf8_char_mem {c : Char} {cs : List Char} {b : U8}
    (hc : c ∈ cs) (hb : b ∈ jsonUtf8 [c]) : b ∈ jsonUtf8 cs := by
  obtain ⟨before, after, rfl⟩ := List.mem_iff_append.mp hc
  have he : before ++ c :: after = before ++ [c] ++ after := by simp
  rw [he, jsonUtf8_append, jsonUtf8_append]
  exact List.mem_append_left _ (List.mem_append_right _ hb)

/-- Decoding a validated byte span returns precisely its declarative string. The capacity bound is the Rust string-size premise. -/
theorem json_decode_span {text raw : Str} {start stop : U32} {escaped : Bool}
    {source decoded : List Char}
    (hindex : core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
      ⟨UScalar.cast .Usize start, UScalar.cast .Usize stop⟩ text = ok raw)
    (hraw : StrReads raw (String.ofList source)) (hg : JsonString source decoded)
    (hscan : JsonStringScan raw.val escaped) (hcapacity : raw.val.length ≤ Isize.max.toNat) :
    ∃ cow, json.decode text (.String start stop escaped) = ok (.Ok cow) ∧
      CowStringReads cow (String.ofList decoded) := by
  have hbytes : raw.val = jsonUtf8 source := by
    simpa only [String.toList_ofList] using strReads_utf8 hraw
  cases escaped with
  | false =>
    have hn : '\\' ∉ source := by
      intro hm
      have hp : 92#u8 ∈ jsonUtf8 ['\\'] := by decide
      have hmem := jsonUtf8_char_mem hm hp
      rw [← hbytes] at hmem
      exact json_scan_unescaped hscan rfl hmem
    have he := json_string_unescaped hg hn
    refine ⟨.Borrowed raw, ?_, ?_⟩
    · simp only [json.decode, lift, bind_ok, Str.Insts.CoreOpsIndexIndex.index, hindex, Bool.false_eq_true, ↓reduceIte]
    · simpa only [CowStringReads, he] using hraw
  | true =>
    have hloop : json.decode_loop raw raw "" 0#usize 0#usize =
        ok (.inr (String.ofList decoded)) := by
      simpa only [List.nil_append, String.empty_append] using
        json_decode_loop_grammar hg raw raw [] [] "" 0#usize 0#usize rfl
          (by simpa using hraw) rfl rfl
    refine ⟨.Owned (String.ofList decoded), ?_, rfl⟩
    simp only [json.decode, lift, bind_ok, Str.Insts.CoreOpsIndexIndex.index, hindex, ↓reduceIte, core.str.Str.as_bytes,
      core.str.Str.len, alloc.string.String.with_capacity, Slice.len_val, hcapacity,
      ↓reduceIte, bind_ok, hloop]

/-- Scanning a quoted UTF-8 span yields a grammar-valid string and an exact successful generated decode. -/
theorem json_scanned_string {text : Str} {line : String} {bytes : Slice U8}
    {cursor out : Usize} {start stop : U32} {escaped : Bool}
    (htext : StrReads text line) (hbytes : bytes.val = text.val)
    (hsize : bytes.val.length < U32.max) (hcapacity : text.val.length ≤ Isize.max.toNat)
    (hquote : bytes.val[cursor.val]? = some 34#u8)
    (h : json.string bytes cursor = ok (.Ok (start,stop,escaped),out)) :
    ∃ source decoded cow,
      bytes.val.slice start.val stop.val = jsonUtf8 source ∧ JsonString source decoded ∧
      json.decode text (.String start stop escaped) = ok (.Ok cow) ∧
      CowStringReads cow (String.ofList decoded) := by
  obtain ⟨hs, hle, hout, hb, hstop, hscan⟩ := json_string_scan hsize hquote h
  have hstart : (UScalar.cast .Usize start).val = start.val := by
    have := bytes.property
    scalar_tac
  have hend : (UScalar.cast .Usize stop).val = stop.val := by
    have := bytes.property
    scalar_tac
  have hsvalid : (⟨(UScalar.cast .Usize start).val⟩ : String.Pos.Raw).IsValid line := by
    rw [hstart, hs]
    apply strReads_after_ascii_boundary htext (hbytes ▸ hquote) (by decide)
  have hevalid : (⟨(UScalar.cast .Usize stop).val⟩ : String.Pos.Raw).IsValid line := by
    rw [hend]
    exact strReads_ascii_boundary htext (hbytes ▸ hstop) (by decide)
  obtain ⟨raw, decodedRaw, hindex, hraw, hr, _⟩ := strReads_extract htext
    (by omega : (UScalar.cast .Usize start).val ≤ (UScalar.cast .Usize stop).val)
    (by rw [hend, ← hbytes]; omega) hsvalid hevalid
  have hrawBytes : raw.val = bytes.val.slice start.val stop.val := by
    rw [hraw, hstart, hend, ← hbytes, List.slice, List.drop_take]
  have hrawUtf8 : raw.val = jsonUtf8 decodedRaw.toList := strReads_utf8 hr
  obtain ⟨decoded, hg⟩ := json_string_scan_grammar raw.val decodedRaw.toList escaped
    hrawUtf8 (hrawBytes ▸ hscan)
  obtain ⟨cow, hd, hc⟩ := json_decode_span hindex (by simpa using hr) hg
    (hrawBytes ▸ hscan) (by
      have hcapbytes : bytes.val.length ≤ Isize.max.toNat := by simpa only [hbytes] using hcapacity
      rw [hrawBytes, List.slice, List.length_take, List.length_drop]
      omega)
  exact ⟨decodedRaw.toList, decoded, cow, hrawBytes ▸ hrawUtf8, hg, hd, hc⟩

end

end Kernel.Proof.Reader
