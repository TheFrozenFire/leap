import Proof.Reader.JsonDecodeCharacter

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- A decoder escape iteration flushes its pending run, emits the decoded character, and resumes at the next run. -/
theorem json_decode_iteration {raw part : Str} {bytes : Slice U8} {out text : String}
    {run at_ pos next : Usize} {marker : U8} {c : Char}
    (hslash : bytes.val[at_.val]? = some 92#u8)
    (hmarker : bytes.val[at_.val+1]? = some marker)
    (hpart : core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
      ⟨run,at_⟩ raw = ok part)
    (htext : StrReads part text)
    (hstep : json_decode_escape_step bytes at_ marker = ok (.inl (pos,c)))
    (hnext : pos + 2#usize = ok next) :
    json.decode_loop raw bytes out run at_ =
      json.decode_loop raw bytes ((out ++ text).push c) next next := by
  have hi := (List.getElem?_eq_some_iff.mp hslash).1
  have hguard : at_ < Slice.len bytes := by scalar_tac
  obtain ⟨afterSlash, ha, hav⟩ := json_spec_returns (Usize.add_spec (x := at_) (y := 1#usize) (by
    have := bytes.property
    scalar_tac))
  have hget : Slice.index_usize bytes at_ = ok 92#u8 := by
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hslash]
  have hgetMarker : Slice.index_usize bytes afterSlash = ok marker := by
    have he : afterSlash.val = at_.val+1 := by scalar_tac
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, he, hmarker]
  have hpush : alloc.string.String.push_str out part = ok (out ++ text) := by
    obtain ⟨s, hs, rfl⟩ := json_spec_returns (json_push_str (out := out) htext)
    exact hs
  conv_lhs => rw [json.decode_loop.eq_def]
  simp only [hguard, ↓reduceIte, hget, bind_ok]
  change (do
    let p ← core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index ⟨run,at_⟩ raw
    let o ← alloc.string.String.push_str out p
    let a ← at_ + 1#usize
    let m ← Slice.index_usize bytes a
    let s ← json_decode_escape_step bytes at_ m
    match s with
    | Sum.inl pair => do
      let o' ← alloc.string.String.push o pair.2
      let a' ← pair.1 + 2#usize
      json.decode_loop raw bytes o' a' a'
    | Sum.inr r => ok (Sum.inl r)) = _
  simp only [hpart, hpush, ha, hgetMarker, hstep, hnext, bind_tc_ok,
    alloc.string.String.push]

/-- Indexing a UTF-8 suffix at a character-prefix length reads exactly the remaining characters. -/
theorem json_str_suffix {raw : Str} {before rest : List Char} {run : Usize}
    (hraw : StrReads raw (String.ofList (before ++ rest)))
    (hrun : run.val = (jsonUtf8 before).length) :
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index ⟨run⟩ raw
      ⦃ part => StrReads part (String.ofList rest) ⦄ := by
  have hbytes := strReads_utf8 hraw
  simp only [String.toList_ofList, jsonUtf8_append] at hbytes
  have hlen : raw.len.val = (jsonUtf8 (before ++ rest)).length := by
    change raw.val.length = _
    rw [hbytes]
    simp only [jsonUtf8_append, List.length_append]
  have hs := json_str_between (before := before) (middle := rest) (after := [])
    (by simpa only [List.append_nil] using hraw) hrun hlen
  apply spec_mono hs
  intro part hp
  exact hp.2

/-- The decoder loop preserves the exact decoded string, including a pending plain UTF-8 run. -/
theorem json_decode_loop_grammar {source decoded : List Char} (hgrammar : JsonString source decoded) :
    ∀ (raw : Str) (bytes : Slice U8) (before pending : List Char) (out : String) (run at_ : Usize),
      bytes.val = raw.val →
      StrReads raw (String.ofList (before ++ pending ++ source)) →
      run.val = (jsonUtf8 before).length →
      at_.val = (jsonUtf8 (before ++ pending)).length →
      json.decode_loop raw bytes out run at_ = ok (.inr (out ++ String.ofList (pending ++ decoded))) := by
  induction hgrammar with
  | nil =>
    intro raw bytes before pending out run at_ hb hr hrun hat
    have hbytes := strReads_utf8 hr
    simp only [String.toList_ofList, List.append_nil, jsonUtf8_append] at hbytes
    have hlen : at_.val = bytes.val.length := by
      simp only [hb, hbytes, hat, jsonUtf8_append, List.length_append]
    have hguard : ¬ at_ < Slice.len bytes := by scalar_tac
    obtain ⟨part, hp, hreads⟩ := json_spec_returns
      (json_str_suffix (before := before) (rest := pending) (by simpa using hr) hrun)
    obtain ⟨s, hs, rfl⟩ := json_spec_returns (json_push_str (out := out) hreads)
    conv_lhs => rw [json.decode_loop.eq_def]
    simp only [hguard, ↓reduceIte, Str.Insts.CoreOpsIndexIndex.index]
    rw [hp, bind_ok, hs, bind_ok]
    simp only [List.append_nil]
  | @cons chunk rest c cs hc hg ih =>
    intro raw bytes before pending out run at_ hb hr hrun hat
    have hbytes : bytes.val = jsonUtf8 (before ++ pending) ++ jsonUtf8 chunk ++ jsonUtf8 rest := by
      simpa only [String.toList_ofList, jsonUtf8_append, List.append_assoc, hb] using strReads_utf8 hr
    by_cases hh : chunk.head? = some '\\'
    · obtain ⟨marker, hm, hspec⟩ := json_decode_character hbytes hat hc hh
      obtain ⟨r, hs, pos, rfl, hpos⟩ := json_spec_returns hspec
      have hascii := jsonChar_escape_ascii hc hh
      have hchunklen := (jsonUtf8_ascii_roundtrip chunk hascii).2
      have hbound : pos.val+2 ≤ bytes.val.length := by
        simp only [hbytes, List.length_append]
        omega
      obtain ⟨next, hn, hnext⟩ := json_spec_returns (Usize.add_spec (x := pos) (y := 2#usize) (by
        have := bytes.property
        scalar_tac))
      have hslash : bytes.val[at_.val]? = some 92#u8 := by
        cases chunk with
        | nil => simp at hh
        | cons first tail =>
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst first
          have hp : jsonUtf8 ['\\'] = [92#u8] := rfl
          have henc : jsonUtf8 ('\\' :: tail) = [92#u8] ++ jsonUtf8 tail := by
            rw [show '\\' :: tail = ['\\'] ++ tail from rfl, jsonUtf8_append, hp]
          rw [henc] at hbytes
          rw [hbytes, hat]
          simp only [List.append_assoc, List.getElem?_append_right (by omega :
            (jsonUtf8 (before ++ pending)).length ≤ (jsonUtf8 (before ++ pending)).length)]
          simp
      obtain ⟨part, hp, _, hreads⟩ := json_spec_returns
        (json_str_between (before := before) (middle := pending) (after := chunk ++ rest)
          (by simpa only [List.append_assoc] using hr) hrun hat)
      rw [json_decode_iteration hslash hm hp hreads hs hn]
      have hraw' : StrReads raw (String.ofList ((before ++ pending ++ chunk) ++ [] ++ rest)) := by
        simpa only [List.append_nil, List.append_assoc] using hr
      have hnextval : next.val = (jsonUtf8 (before ++ pending ++ chunk)).length := by
        simp only [jsonUtf8_append, List.length_append] at hat ⊢
        scalar_tac
      rw [ih raw bytes (before ++ pending ++ chunk) [] ((out ++ String.ofList pending).push c)
        next next hb hraw' hnextval (by simpa using hnextval)]
      congr 2
      simp only [List.nil_append, String.ofList_append, String.ofList_cons,
        String.push_eq_append, String.append_assoc]
    · have hplain : chunk = [c] ∧ c ≠ '\\' := by
        cases hc with
        | plain _ _ hn => exact ⟨rfl,hn⟩
        | escape _ => simp at hh
        | unicode _ _ _ _ => simp at hh
        | surrogate _ _ _ _ _ _ _ => simp at hh
      obtain ⟨rfl, hn⟩ := hplain
      have hbound : at_.val + (jsonUtf8 [c]).length ≤ bytes.val.length := by
        simp only [hbytes, List.length_append]
        omega
      obtain ⟨stop, hs, hstop⟩ := json_spec_returns
        (Usize.add_spec (x := at_) (y := Usize.ofNatCore (jsonUtf8 [c]).length (by
          have := bytes.property
          scalar_tac)) (by have := bytes.property; scalar_tac))
      have hstopval0 : stop.val = at_.val + (jsonUtf8 [c]).length := by
        simpa only [Usize.ofNatCore_val_eq] using hstop
      have hplainBytes : ∀ i, at_.val ≤ i → i < stop.val → bytes.val[i]? ≠ some 92#u8 := by
        intro i hl hu he
        have hi : i-at_.val < (jsonUtf8 [c]).length := by scalar_tac
        have hget : bytes.val[i]? = (jsonUtf8 [c])[i-at_.val]? := by
          rw [hbytes, List.append_assoc, List.getElem?_append_right (by omega)]
          rw [← hat, List.getElem?_append_left hi]
        rw [hget] at he
        exact jsonUtf8_char_no_backslash hn _ (List.mem_of_getElem? he) rfl
      rw [json_decode_skip (jsonUtf8 [c]).length raw bytes out run at_ stop (by scalar_tac)
        (by omega) hplainBytes]
      have hraw' : StrReads raw (String.ofList (before ++ (pending ++ [c]) ++ rest)) := by
        simpa only [List.append_assoc] using hr
      have hstopval : stop.val = (jsonUtf8 (before ++ (pending ++ [c]))).length := by
        simp only [jsonUtf8_append, List.length_append] at hat ⊢
        scalar_tac
      rw [ih raw bytes before (pending ++ [c]) out run stop hb hraw' hrun hstopval]
      simp only [List.singleton_append, List.append_assoc]

end

end Kernel.Proof.Reader
