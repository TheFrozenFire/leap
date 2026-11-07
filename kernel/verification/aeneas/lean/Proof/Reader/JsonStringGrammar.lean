import Proof.Reader.JsonStringScan

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

/-- Encode scalar characters as the generated parser's UTF-8 bytes. -/
def jsonUtf8 (cs : List Char) : List U8 :=
  (cs.flatMap String.utf8EncodeChar).map (fun b => U8.ofNatCore b.toNat (by
    have := b.toNat_lt
    simpa only [UScalarTy.U8_numBits_eq] using this))

/-- UTF-8 encoding respects concatenation. -/
@[simp] theorem jsonUtf8_append (xs ys : List Char) :
    jsonUtf8 (xs ++ ys) = jsonUtf8 xs ++ jsonUtf8 ys := by
  simp [jsonUtf8, List.flatMap_append]

@[simp] theorem jsonUtf8_nil : jsonUtf8 [] = [] := rfl

private theorem json_native_injective :
    Function.Injective (fun b : U8 => UInt8.ofNat b.val) := by
  intro a b he
  have hn := congrArg UInt8.toNat he
  simp only [UInt8.toNat_ofNat'] at hn
  have ha : a.val < 256 := by have := a.hBounds; scalar_tac
  have hb : b.val < 256 := by have := b.hBounds; scalar_tac
  exact UScalar.eq_of_val_eq (by simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hn)

/-- Converting the parser's encoding to native bytes recovers Lean's UTF-8 encoding. -/
theorem jsonUtf8_native (cs : List Char) :
    (jsonUtf8 cs).map (fun b => UInt8.ofNat b.val) = cs.flatMap String.utf8EncodeChar := by
  simp only [jsonUtf8, List.map_map]
  change (cs.flatMap String.utf8EncodeChar).map (fun b => UInt8.ofNat b.toNat) = _
  simp only [UInt8.ofNat_toNat]
  exact List.map_id' _

/-- A successfully decoded Rust string has exactly its characters' UTF-8 bytes. -/
theorem strReads_utf8 {s : Str} {text : String} (h : StrReads s text) :
    s.val = jsonUtf8 text.toList := by
  apply (List.map_inj_right json_native_injective).mp
  rw [jsonUtf8_native]
  have he := congrArg (fun b : ByteArray => b.data.toList) (strReads_iff_bytes.mp h)
  simpa only [strBytes, List.toList_toArray, ← String.utf8Encode_toList,
    List.utf8Encode, List.toList_data_toByteArray] using he

/-- An ASCII span is its own UTF-8 encoding under its scalar interpretation. -/
theorem jsonUtf8_ascii (bytes : List U8) (h : ∀ b ∈ bytes, b.val < 128) :
    jsonUtf8 (bytes.map (fun b => Char.ofNat b.val)) = bytes := by
  apply (List.map_inj_right json_native_injective).mp
  rw [jsonUtf8_native]
  have he := congrArg (fun b : ByteArray => b.data.toList) (json_ascii_encoding bytes h)
  simpa only [List.utf8Encode, List.toList_data_toByteArray, List.toList_toArray] using he

private theorem byte_char_nat (b : U8) : (Char.ofNat b.val).toNat = b.val := by
  have hv : b.val.isValidChar := Or.inl (by have := b.hBounds; scalar_tac)
  simp only [Char.ofNat, dite_eq_left hv]
  rfl

private theorem hex_ascii {c : Char} {n : Nat} (h : HexDigit c n) : c.toNat < 128 := by
  rcases h with ⟨hl, hr, _⟩ | ⟨hl, hr, _⟩ | ⟨hl, hr, _⟩ <;>
    change _ ≤ c.toNat at hl <;> change c.toNat ≤ _ at hr <;> norm_num at hl hr ⊢ <;> omega

private theorem quad_ascii {cs : List Char} {n : Nat} (h : HexQuad cs n) :
    ∀ c ∈ cs, c.toNat < 128 := by
  obtain ⟨a,b,c,d,x,y,z,w,rfl,ha,hb,hc,hd,_⟩ := h
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact hex_ascii ha
  · exact hex_ascii hb
  · exact hex_ascii hc
  · exact hex_ascii hd

/-- A declarative escaped character uses only ASCII source characters. -/
theorem jsonChar_escape_ascii {cs : List Char} {c : Char}
    (h : JsonChar cs c) (hh : cs.head? = some '\\') : ∀ d ∈ cs, d.toNat < 128 := by
  cases h with
  | plain _ _ hback =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    exact (hback hh).elim
  | escape he =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  | unicode hq _ _ _ =>
    intro d hd
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with (rfl | rfl) | hd
    · decide
    · decide
    · exact quad_ascii hq d hd
  | surrogate hHi hLo _ _ _ _ _ =>
    intro d hd
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with (((rfl | rfl) | hd) | (rfl | rfl)) | hd
    · decide
    · decide
    · exact quad_ascii hHi d hd
    · decide
    · decide
    · exact quad_ascii hLo d hd

/-- Escaped byte chunks have a valid ASCII encoding of their declarative spelling. -/
theorem json_scan_escape_encoding {chunk : List U8} {c : Char}
    (hh : chunk.head? = some 92#u8)
    (hc : JsonChar (chunk.map (fun b => Char.ofNat b.val)) c) :
    jsonUtf8 (chunk.map (fun b => Char.ofNat b.val)) = chunk := by
  apply jsonUtf8_ascii
  have hh' : (chunk.map (fun b => Char.ofNat b.val)).head? = some '\\' := by
    rw [List.head?_map, hh]
    rfl
  intro b hb
  have ha := jsonChar_escape_ascii hc hh' (Char.ofNat b.val) (List.mem_map_of_mem hb)
  simpa only [byte_char_nat] using ha

/-- Bytes preceding an escape can be consumed individually without changing the remaining scan. -/
theorem JsonStringScan.drop_plain {runBytes rest : List U8} {escaped : Bool}
    (hp : ∀ b ∈ runBytes, b ≠ 92#u8)
    (h : JsonStringScan (runBytes ++ rest) escaped) : JsonStringScan rest escaped := by
  induction runBytes with
  | nil => exact h
  | cons b runBytes ih =>
    generalize heq : (b :: runBytes) ++ rest = allBytes at h
    cases h with
    | nil => simp at heq
    | plain _ _ _ hr =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, heq⟩ := heq
      exact ih (fun x hx => hp x (by simp [hx])) (heq.symm ▸ hr)
    | escape hh _ _ =>
      have he := congrArg List.head? heq
      simp only [List.cons_append, List.head?_append, hh, Option.some_or,
        List.head?_cons, Option.some.injEq] at he
      exact (hp b (by simp) he).elim

/-- An ASCII character occupies exactly one parser byte. -/
theorem jsonUtf8_ascii_char (c : Char) (h : c.toNat < 128) :
    jsonUtf8 [c] = [U8.ofNatCore c.toNat (by scalar_tac)] := by
  have hc : c.val.toNat ≤ 127 := by exact Nat.le_of_lt_succ h
  simp only [jsonUtf8, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    String.utf8EncodeChar, hc, ↓reduceIte, List.map_cons, List.map_nil]
  congr 1
  apply UScalar.eq_of_val_eq
  change (UInt8.ofNat c.toNat).toNat = c.toNat
  exact UInt8.toNat_ofNat_of_lt' (by change c.toNat < 256; omega)

private theorem utf8_char_no_backslash {c : Char} (hc : c ≠ '\\') :
    ∀ b ∈ String.utf8EncodeChar c, b.toNat ≠ 92 := by
  intro b hb
  have hn : c.val.toNat ≠ 92 := by
    intro he
    apply hc
    exact Char.ext (UInt32.toNat_inj.mp he)
  unfold String.utf8EncodeChar at hb
  dsimp only at hb
  split at hb
  · rename_i hsmall
    simp only [List.mem_singleton] at hb
    subst b
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hn
  · split at hb
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> rw [UInt8.toNat_ofNat']
      all_goals have := Nat.mod_lt c.val.toNat (by omega : 0 < 64)
      all_goals have := Nat.mod_lt (c.val.toNat / 64) (by omega : 0 < 32)
      all_goals rw [Nat.mod_eq_of_lt (by omega)]; omega
    · split at hb
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl <;> rw [UInt8.toNat_ofNat']
        all_goals have := Nat.mod_lt c.val.toNat (by omega : 0 < 64)
        all_goals have := Nat.mod_lt (c.val.toNat / 64) (by omega : 0 < 64)
        all_goals have := Nat.mod_lt (c.val.toNat / 4096) (by omega : 0 < 16)
        all_goals rw [Nat.mod_eq_of_lt (by omega)]; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl <;> rw [UInt8.toNat_ofNat']
        all_goals have := Nat.mod_lt c.val.toNat (by omega : 0 < 64)
        all_goals have := Nat.mod_lt (c.val.toNat / 64) (by omega : 0 < 64)
        all_goals have := Nat.mod_lt (c.val.toNat / 4096) (by omega : 0 < 64)
        all_goals have := Nat.mod_lt (c.val.toNat / 262144) (by omega : 0 < 8)
        all_goals rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- The UTF-8 bytes of a non-backslash character contain no escape introducer. -/
theorem jsonUtf8_char_no_backslash {c : Char} (hc : c ≠ '\\') :
    ∀ b ∈ jsonUtf8 [c], b ≠ 92#u8 := by
  intro b hb he
  simp only [jsonUtf8, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hb
  obtain ⟨native, hn, rfl⟩ := List.mem_map.mp hb
  have he' := congrArg UScalar.val he
  change native.toNat = 92 at he'
  exact utf8_char_no_backslash hc native hn he'

private theorem jsonUtf8_char_length (c : Char) : 0 < (jsonUtf8 [c]).length := by
  simp only [jsonUtf8, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_map, String.length_utf8EncodeChar]
  exact c.utf8Size_pos

/-- A parser-byte encoding determines its complete scalar-character sequence. -/
theorem jsonUtf8_injective : Function.Injective jsonUtf8 := by
  intro cs ds he
  have hn := congrArg (fun bs : List U8 => bs.map (fun b => UInt8.ofNat b.val)) he
  simp only [jsonUtf8_native] at hn
  have henc : cs.utf8Encode = ds.utf8Encode := congrArg List.toByteArray hn
  have he' := congrArg ByteArray.utf8Decode? henc
  simp only [List.utf8Decode?_utf8Encode, Option.some.injEq] at he'
  exact List.toArray_inj he'

/-- A UTF-8 byte prefix which encodes complete characters is a character prefix. -/
theorem jsonUtf8_prefix {runChars cs : List Char} {rest : List U8}
    (h : jsonUtf8 cs = jsonUtf8 runChars ++ rest) :
    ∃ tail, cs = runChars ++ tail ∧ rest = jsonUtf8 tail := by
  have hn := congrArg (fun bs : List U8 => bs.map (fun b => UInt8.ofNat b.val)) h
  simp only [List.map_append, jsonUtf8_native] at hn
  have henc : runChars.utf8Encode ++
      (rest.map (fun b => UInt8.ofNat b.val)).toByteArray = cs.utf8Encode := by
    change (runChars.flatMap String.utf8EncodeChar).toByteArray ++ _ = _
    rw [← List.toByteArray_append]
    exact congrArg List.toByteArray hn.symm
  obtain ⟨tail, he⟩ := List.isPrefix_of_utf8Encode_append_eq_utf8Encode _ henc
  refine ⟨tail, he.symm, ?_⟩
  rw [← he, jsonUtf8_append] at h
  exact (List.append_cancel_left h).symm

private theorem scanned_head_plain {c : Char} {cs : List Char} {b : U8}
    (hb : (jsonUtf8 (c :: cs)).head? = some b)
    (hcontrol : 32 ≤ b.val) (hquote : b ≠ 34#u8) (hslash : b ≠ 92#u8) :
    32 ≤ c.toNat ∧ c ≠ '"' ∧ c ≠ '\\' := by
  by_cases hc : c.toNat < 128
  · have he : c :: cs = [c] ++ cs := rfl
    rw [he, jsonUtf8_append, jsonUtf8_ascii_char c hc] at hb
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hb
    have heVal := congrArg UScalar.val hb
    change c.toNat = b.val at heVal
    refine ⟨by omega, ?_, ?_⟩
    · intro heq
      subst c
      exact hquote (UScalar.eq_of_val_eq heVal.symm)
    · intro heq
      subst c
      exact hslash (UScalar.eq_of_val_eq heVal.symm)
  · refine ⟨by omega, ?_, ?_⟩ <;> intro heq <;> subst c <;> contradiction

/-- Successful byte scanning of a valid UTF-8 string yields exactly a declarative decoded string. -/
theorem json_string_scan_grammar :
    ∀ (bytes : List U8) (cs : List Char) (escaped : Bool),
      bytes = jsonUtf8 cs → JsonStringScan bytes escaped →
      ∃ decoded, JsonString cs decoded := by
  intro bytes
  induction hn : bytes.length using Nat.strong_induction_on generalizing bytes with
  | h n ih =>
    intro cs escaped he hscan
    cases cs with
    | nil => exact ⟨[], .nil⟩
    | cons c cs =>
      generalize hsource : bytes = source at hscan
      cases hscan with
      | nil =>
        have hlen := congrArg List.length he
        rw [hsource] at hlen
        have henc : c :: cs = [c] ++ cs := rfl
        rw [henc, jsonUtf8_append, List.length_append] at hlen
        have := jsonUtf8_char_length c
        simp only [List.length_nil] at hlen
        omega
      | @plain b rest escaped hc hq hs hrest =>
        have hbytes : b :: rest = jsonUtf8 (c :: cs) := hsource.symm.trans he
        have hh : (jsonUtf8 (c :: cs)).head? = some b := by rw [← hbytes]; rfl
        obtain ⟨hc', hq', hs'⟩ := scanned_head_plain hh hc hq hs
        have henc : c :: cs = [c] ++ cs := rfl
        have hscan : JsonStringScan (jsonUtf8 [c] ++ jsonUtf8 cs) escaped := by
          rw [← jsonUtf8_append, ← henc, ← hbytes]
          exact .plain hc hq hs hrest
        have htail := hscan.drop_plain (jsonUtf8_char_no_backslash hs')
        have hlen : (jsonUtf8 cs).length < n := by
          have hlen := congrArg List.length hbytes
          rw [henc, jsonUtf8_append, List.length_append] at hlen
          simp only [List.length_cons] at hlen
          have := jsonUtf8_char_length c
          rw [← hn, hsource]
          simp only [List.length_cons]
          omega
        obtain ⟨decoded, hd⟩ := ih _ hlen (jsonUtf8 cs) rfl cs escaped rfl htail
        exact ⟨c :: decoded, .cons (.plain hc' hq' hs') hd⟩
      | @escape chunk rest d escaped hh hc hr =>
        have hbytes : chunk ++ rest = jsonUtf8 (c :: cs) := hsource.symm.trans he
        have hchunk := json_scan_escape_encoding hh hc
        have he' : jsonUtf8 (c :: cs) =
            jsonUtf8 (chunk.map (fun b => Char.ofNat b.val)) ++ rest := by
          rw [hchunk]
          exact hbytes.symm
        obtain ⟨tail, htail, hrest⟩ := jsonUtf8_prefix he'
        have hchunkNe : chunk ≠ [] := by intro hn; simp [hn] at hh
        have hlen : rest.length < n := by
          rw [← hn, hsource, List.length_append]
          have := List.length_pos_iff.mpr hchunkNe
          omega
        obtain ⟨decoded, hd⟩ := ih _ hlen rest rfl tail escaped hrest hr
        refine ⟨d :: decoded, ?_⟩
        rw [htail]
        exact .cons hc hd

end

end Kernel.Proof.Reader

