import Proof.Reader.JsonDecodeEscapes

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Decoding the UTF-8 bytes of ASCII characters recovers those characters and their exact length. -/
theorem jsonUtf8_ascii_roundtrip (cs : List Char) (ha : ∀ c ∈ cs, c.toNat < 128) :
    (jsonUtf8 cs).map (fun b => Char.ofNat b.val) = cs ∧ (jsonUtf8 cs).length = cs.length := by
  induction cs with
  | nil => exact ⟨rfl, rfl⟩
  | cons c cs ih =>
    have hc := ha c (by simp)
    obtain ⟨hm, hl⟩ := ih (fun d hd => ha d (by simp [hd]))
    have he : c :: cs = [c] ++ cs := rfl
    rw [he, jsonUtf8_append, jsonUtf8_ascii_char c hc]
    simp only [List.cons_append, List.nil_append, List.map_cons, hm, List.length_cons, hl]
    constructor
    · congr 1
      exact Char.ofNat_toNat c
    · trivial

/-- Extracting a complete middle byte segment recovers that segment. -/
theorem json_slice_middle (before middle after : List U8) :
    (before ++ middle ++ after).slice before.length (before.length + middle.length) = middle := by
  simp only [List.slice, List.append_assoc, List.drop_left, Nat.add_sub_cancel_left, List.take_left]

private theorem hex_ascii {c : Char} {n : Nat} (h : HexDigit c n) : c.toNat < 128 := by
  rcases h with ⟨hl, hr, _⟩ | ⟨hl, hr, _⟩ | ⟨hl, hr, _⟩ <;>
    change _ ≤ c.toNat at hl <;> change c.toNat ≤ _ at hr <;> norm_num at hl hr ⊢ <;> omega

/-- A declarative hex quad has exactly four ASCII source characters. -/
theorem json_hex_quad_ascii {cs : List Char} {n : Nat} (hq : HexQuad cs n) :
    cs.length = 4 ∧ ∀ c ∈ cs, c.toNat < 128 := by
  obtain ⟨a,b,c,d,x,y,z,w,rfl,ha,hb,hc,hd,_⟩ := hq
  refine ⟨rfl, ?_⟩
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact hex_ascii ha
  · exact hex_ascii hb
  · exact hex_ascii hc
  · exact hex_ascii hd

/-- A declarative Unicode escape occurring in the input evaluates to the quad's value. -/
@[step] theorem json_unicode_escape_encoded {bytes : Slice U8} {at_ : Usize}
    {before after : List U8} {cs : List Char} {n : Nat}
    (hbytes : bytes.val = before ++ jsonUtf8 (['\\','u'] ++ cs) ++ after)
    (hat : at_.val = before.length) (hq : HexQuad cs n) :
    json.unicode_escape bytes at_ ⦃ r => ∃ unit, r = .Ok unit ∧ unit.val = n ⦄ := by
  obtain ⟨hfour, hascii⟩ := json_hex_quad_ascii hq
  obtain ⟨hchars, hlen⟩ := jsonUtf8_ascii_roundtrip cs hascii
  have hpre : jsonUtf8 ['\\','u'] = [92#u8,117#u8] := rfl
  rw [jsonUtf8_append, hpre] at hbytes
  have hhexlen : (jsonUtf8 cs).length = 4 := hlen.trans hfour
  apply json_unicode_escape_complete
  · simp only [hbytes, List.length_append, List.length_cons, List.length_nil]
    omega
  · rw [hbytes, hat]
    simpa only [List.append_assoc, List.length_cons, List.length_nil, Nat.reduceAdd] using
      json_slice_middle before [92#u8,117#u8] (jsonUtf8 cs ++ after)
  · have hs : bytes.val.slice (at_.val+2) (at_.val+6) = jsonUtf8 cs := by
      have hbytes' : bytes.val = (before ++ [92#u8,117#u8]) ++ jsonUtf8 cs ++ after := by
        simpa only [List.append_assoc] using hbytes
      have hstart : at_.val+2 = (before ++ [92#u8,117#u8]).length := by simp [hat]
      have hstop : at_.val+6 = (before ++ [92#u8,117#u8]).length + (jsonUtf8 cs).length := by
        simp only [List.length_append, List.length_cons, List.length_nil, hhexlen]
        omega
      rw [hbytes', hstart, hstop, json_slice_middle]
    simpa only [jsonAscii, hs, hchars] using hq

end

end Kernel.Proof.Reader
