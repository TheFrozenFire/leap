import Proof.Reader.JsonDecodeGrammar

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem short_escape {bytes : Slice U8} {at_ : Usize} {before after : List U8}
    {marker : U8} {c : Char}
    (hbytes : bytes.val = before ++ [92#u8,marker] ++ after)
    (hat : at_.val = before.length)
    (hm : (marker, c) ∈ [(34#u8,'"'), (92#u8,'\\'), (47#u8,'/'), (98#u8,'\x08'),
      (102#u8,'\x0c'), (110#u8,'\n'), (114#u8,'\r'), (116#u8,'\t')]) :
    bytes.val[at_.val+1]? = some marker ∧
      json_decode_escape_step bytes at_ marker = ok (.inl (at_,c)) := by
  refine ⟨?_, json_decode_simple_escape bytes at_ marker c hm⟩
  rw [hbytes, hat, List.append_assoc, List.getElem?_append_right (by omega)]
  simp

private theorem short_decode {bytes : Slice U8} {at_ : Usize} {before after : List U8}
    {marker : U8} {c : Char}
    (hbytes : bytes.val = before ++ [92#u8,marker] ++ after)
    (hat : at_.val = before.length)
    (hm : (marker, c) ∈ [(34#u8,'"'), (92#u8,'\\'), (47#u8,'/'), (98#u8,'\x08'),
      (102#u8,'\x0c'), (110#u8,'\n'), (114#u8,'\r'), (116#u8,'\t')]) :
    ∃ next, bytes.val[at_.val+1]? = some next ∧
      json_decode_escape_step bytes at_ next ⦃ r => ∃ pos,
        r = .inl (pos,c) ∧ pos.val+2 = at_.val+2 ⦄ := by
  obtain ⟨hg, he⟩ := short_escape hbytes hat hm
  refine ⟨marker, hg, ?_⟩
  rw [he]
  simp only [spec_ok]
  exact ⟨at_, rfl, rfl⟩

/-- Every declarative escaped character decodes to exactly its character and consumes its full encoding. -/
theorem json_decode_character {bytes : Slice U8} {at_ : Usize} {before after : List U8}
    {chunk : List Char} {c : Char}
    (hbytes : bytes.val = before ++ jsonUtf8 chunk ++ after)
    (hat : at_.val = before.length) (hc : JsonChar chunk c)
    (hh : chunk.head? = some '\\') :
    ∃ marker, bytes.val[at_.val+1]? = some marker ∧
      json_decode_escape_step bytes at_ marker ⦃ r => ∃ pos,
        r = .inl (pos,c) ∧ pos.val+2 = at_.val+chunk.length ⦄ := by
  cases hc with
  | plain _ _ hn =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    exact (hn hh).elim
  | escape he =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals
      apply short_decode hbytes hat
      decide
  | @unicode cs n c hq hn hscalar hchar =>
    obtain ⟨r, hr, unit, rfl, hu⟩ := json_spec_returns (json_unicode_escape_encoded hbytes hat hq)
    obtain ⟨hfour, _⟩ := json_hex_quad_ascii hq
    have hmarker : bytes.val[at_.val+1]? = some 117#u8 := by
      have hp : jsonUtf8 ['\\','u'] = [92#u8,117#u8] := rfl
      rw [jsonUtf8_append, hp] at hbytes
      rw [hbytes, hat]
      simp only [List.append_assoc]
      rw [List.getElem?_append_right (by omega)]
      simp
    refine ⟨117#u8, hmarker, ?_⟩
    apply spec_mono (json_decode_unicode_scalar hr (by omega))
    rintro _ ⟨pos, rfl, hp⟩
    have he : Char.ofNat unit.val = c := by rw [hu, ← hchar, Char.ofNat_toNat]
    exact ⟨pos, by rw [he], by simpa only [List.length_append, List.length_cons,
      List.length_nil, hfour, Nat.reduceAdd] using hp⟩
  | @surrogate hi lo h l c hhi hlo hh0 hh1 hl0 hl1 hchar =>
    obtain ⟨hhlen, hha⟩ := json_hex_quad_ascii hhi
    obtain ⟨hllen, hla⟩ := json_hex_quad_ascii hlo
    obtain ⟨_, hhib⟩ := jsonUtf8_ascii_roundtrip hi hha
    obtain ⟨_, hlob⟩ := jsonUtf8_ascii_roundtrip lo hla
    have hp : jsonUtf8 ['\\','u'] = [92#u8,117#u8] := rfl
    have hhighBytes : bytes.val = before ++ jsonUtf8 (['\\','u'] ++ hi) ++
        (jsonUtf8 (['\\','u'] ++ lo) ++ after) := by
      simpa only [jsonUtf8_append, List.append_assoc] using hbytes
    obtain ⟨r, hr, high, rfl, hhigh⟩ := json_spec_returns
      (json_unicode_escape_encoded hhighBytes hat hhi)
    have hbound : at_.val+12 ≤ bytes.val.length := by
      simp only [hbytes, jsonUtf8_append, hp, List.length_append, List.length_cons,
        List.length_nil, hhib, hlob, hhlen, hllen]
      omega
    obtain ⟨lowAt, hnext, hn⟩ := json_spec_returns (Usize.add_spec (x := at_) (y := 6#usize) (by
      have := bytes.property
      scalar_tac))
    have hlowBytes : bytes.val = (before ++ jsonUtf8 (['\\','u'] ++ hi)) ++
        jsonUtf8 (['\\','u'] ++ lo) ++ after := by
      simpa only [jsonUtf8_append, List.append_assoc] using hbytes
    have hlowAt : lowAt.val = (before ++ jsonUtf8 (['\\','u'] ++ hi)).length := by
      simp only [List.length_append, jsonUtf8_append, hp, List.length_cons,
        List.length_nil, hhib, hhlen]
      scalar_tac
    obtain ⟨r, hl, low, rfl, hlow⟩ := json_spec_returns
      (json_unicode_escape_encoded hlowBytes hlowAt hlo)
    have hmarker : bytes.val[at_.val+1]? = some 117#u8 := by
      rw [jsonUtf8_append, hp] at hhighBytes
      rw [hhighBytes, hat]
      simp only [List.append_assoc]
      rw [List.getElem?_append_right (by omega)]
      simp
    refine ⟨117#u8, hmarker, ?_⟩
    apply spec_mono (json_decode_unicode_surrogate hr hl (by scalar_tac) (by omega) (by omega))
    rintro _ ⟨pos, rfl, hpos⟩
    have he : Char.ofNat (65536 + (high.val-55296)*1024 + (low.val-56320)) = c := by
      rw [hhigh, hlow, ← hchar, Char.ofNat_toNat]
    exact ⟨pos, by rw [he], by simpa only [List.length_append, List.length_cons,
      List.length_nil, hhlen, hllen, Nat.reduceAdd] using hpos⟩

end

end Kernel.Proof.Reader
