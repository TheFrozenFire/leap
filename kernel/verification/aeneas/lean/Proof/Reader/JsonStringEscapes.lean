import Proof.Reader.JsonUtf8

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

/-- A scanned Unicode escape has its exact six-character JSON spelling. -/
theorem json_unicode_escape_spelling {bytes : Slice U8} {at_ : Usize} {unit : U32}
    (h : json.unicode_escape bytes at_ = ok (.Ok unit)) :
    at_.val + 6 ≤ bytes.val.length ∧
      jsonAscii bytes at_.val (at_.val + 6) = ['\\','u'] ++
        jsonAscii bytes (at_.val + 2) (at_.val + 6) ∧
      HexQuad (jsonAscii bytes (at_.val + 2) (at_.val + 6)) unit.val ∧
      unit.val < 65536 := by
  obtain ⟨hb, hp, hq, hv⟩ := json_unicode_escape_result h
  refine ⟨hb, ?_, hq, hv⟩
  rw [jsonAscii_split bytes (mid := at_.val + 2) (by omega) (by omega)]
  simp only [jsonAscii, hp]
  rfl

private theorem scalar_char_nat {n : Nat} (hn : n < 1114112)
    (hs : n < 55296 ∨ 57344 ≤ n) : (Char.ofNat n).toNat = n := by
  have hv : n.isValidChar := by
    rcases hs with hs | hs
    · exact Or.inl hs
    · exact Or.inr ⟨by omega, hn⟩
  simp only [Char.ofNat, dite_eq_left hv]
  rfl

/-- A scanned non-surrogate Unicode code unit denotes exactly its Unicode scalar. -/
theorem json_unicode_scalar {bytes : Slice U8} {at_ : Usize} {unit : U32}
    (h : json.unicode_escape bytes at_ = ok (.Ok unit))
    (hs : unit.val < 55296 ∨ 57344 ≤ unit.val) :
    JsonChar (jsonAscii bytes at_.val (at_.val + 6)) (Char.ofNat unit.val) := by
  obtain ⟨_, hp, hq, hv⟩ := json_unicode_escape_spelling h
  rw [hp]
  exact .unicode hq hv hs (scalar_char_nat (by omega) hs)

/-- Two scanned, paired UTF-16 surrogates denote their exact supplementary Unicode scalar. -/
theorem json_unicode_surrogate {bytes : Slice U8} {at_ next : Usize} {high low : U32}
    (hh : json.unicode_escape bytes at_ = ok (.Ok high))
    (hl : json.unicode_escape bytes next = ok (.Ok low))
    (hn : next.val = at_.val + 6)
    (hhigh : 55296 ≤ high.val ∧ high.val < 56320)
    (hlow : 56320 ≤ low.val ∧ low.val < 57344) :
    let code := 65536 + (high.val - 55296)*1024 + (low.val - 56320)
    code < 1114112 ∧ (Char.ofNat code).toNat = code ∧
      JsonChar (jsonAscii bytes at_.val (at_.val + 12)) (Char.ofNat code) := by
  obtain ⟨_, hp, hq, _⟩ := json_unicode_escape_spelling hh
  obtain ⟨_, lp, lq, _⟩ := json_unicode_escape_spelling hl
  dsimp only
  have hc : 65536 + (high.val - 55296)*1024 + (low.val - 56320) < 1114112 := by omega
  have hs : 57344 ≤ 65536 + (high.val - 55296)*1024 + (low.val - 56320) := by omega
  have hchar := scalar_char_nat hc (Or.inr hs)
  refine ⟨hc, hchar, ?_⟩
  have he : at_.val + 12 = next.val + 6 := by omega
  rw [he, jsonAscii_split bytes (mid := next.val) (by omega) (by omega)]
  rw [← hn] at hp hq
  rw [hp, lp]
  simpa only [List.append_assoc] using
    JsonChar.surrogate hq lq hhigh.1 hhigh.2 hlow.1 hlow.2 hchar

/-- The generated string scanner's escape continuation. -/
def json_string_escape_step (bytes : Slice U8) (cursor : Usize) (next : U8) :
    Result (Sum Usize ((core.result.Result (U32 × U32 × Bool) error_ast.Error) × Usize)) :=
  match next with
  | 34#uscalar =>
    do
    let cursor1 ← cursor + 2#usize
    ok (Sum.inl cursor1)
  | 92#uscalar =>
    do
    let cursor1 ← cursor + 2#usize
    ok (Sum.inl cursor1)
  | 47#uscalar =>
    do
    let cursor1 ← cursor + 2#usize
    ok (Sum.inl cursor1)
  | 98#uscalar =>
    do
    let cursor1 ← cursor + 2#usize
    ok (Sum.inl cursor1)
  | 102#uscalar =>
    do
    let cursor1 ← cursor + 2#usize
    ok (Sum.inl cursor1)
  | 110#uscalar =>
    do
    let cursor1 ← cursor + 2#usize
    ok (Sum.inl cursor1)
  | 114#uscalar =>
    do
    let cursor1 ← cursor + 2#usize
    ok (Sum.inl cursor1)
  | 116#uscalar =>
    do
    let cursor1 ← cursor + 2#usize
    ok (Sum.inl cursor1)
  | 117#uscalar =>
    do
    let r ← json.unicode_escape bytes cursor
    match r with
    | core.result.Result.Ok val =>
      let cursor1 ← cursor + 6#usize
      let b1 ←
        core.ops.range.Range.contains core.cmp.PartialOrdU32
          core.cmp.PartialOrdU32 core.cmp.PartialOrdU32
          { start := 56320#u32, «end» := 57344#u32 } val
      if b1
      then
        let e ←
          core.convert.IntoFrom.into
            error_ast.Error.Insts.CoreConvertFromShared0Str (toStr
            "unpaired JSON surrogate")
        ok (Sum.inr (core.result.Result.Err e, cursor1))
      else
        let b2 ←
          core.ops.range.Range.contains core.cmp.PartialOrdU32
            core.cmp.PartialOrdU32 core.cmp.PartialOrdU32
            { start := 55296#u32, «end» := 56320#u32 } val
        if b2
        then
          let r1 ← json.unicode_escape bytes cursor1
          match r1 with
          | core.result.Result.Ok val1 =>
            let b3 ←
              core.ops.range.Range.contains core.cmp.PartialOrdU32
                core.cmp.PartialOrdU32 core.cmp.PartialOrdU32
                { start := 56320#u32, «end» := 57344#u32 } val1
            if b3
            then let cursor2 ← cursor1 + 6#usize
                 ok (Sum.inl cursor2)
            else
              let e ←
                core.convert.IntoFrom.into
                  error_ast.Error.Insts.CoreConvertFromShared0Str
                  (toStr "unpaired JSON surrogate")
              ok (Sum.inr (core.result.Result.Err e, cursor1))
          | core.result.Result.Err e =>
            ok (Sum.inr (core.result.Result.Err e, cursor1))
        else ok (Sum.inl cursor1)
    | core.result.Result.Err e =>
      ok (Sum.inr (core.result.Result.Err e, cursor))
  | _ =>
    do
    let e ←
      core.convert.IntoFrom.into
        error_ast.Error.Insts.CoreConvertFromShared0Str (toStr
        "invalid JSON escape")
    ok (Sum.inr (core.result.Result.Err e, cursor))

private theorem short_escape {bytes : Slice U8} {cursor out : Usize} {b : U8} {c : Char}
    (hb : bytes.val[cursor.val]? = some 92#u8)
    (hn : bytes.val[cursor.val + 1]? = some b)
    (hc : JsonChar ['\\', Char.ofNat b.val] c)
    (ha : cursor + 2#usize = ok out) :
    cursor.val < out.val ∧ out.val ≤ bytes.val.length ∧
      JsonChar (jsonAscii bytes cursor.val out.val) c := by
  have hadd := UScalar.add_equiv cursor 2#usize
  rw [ha] at hadd
  simp only [Result.match.ok] at hadd
  have hout : out.val = cursor.val + 2 := by scalar_tac
  have hbound := (List.getElem?_eq_some_iff.mp hn).1
  refine ⟨by omega, by omega, ?_⟩
  rw [hout, jsonAscii_split bytes (mid := cursor.val + 1) (by omega) (by omega)]
  rw [jsonAscii_one hb]
  have he : cursor.val + 2 = (cursor.val + 1) + 1 := by omega
  rw [he, jsonAscii_one hn]
  exact hc

private theorem range_u32 (lo hi x : U32) :
    core.ops.range.Range.contains core.cmp.PartialOrdU32 core.cmp.PartialOrdU32
      core.cmp.PartialOrdU32 ⟨lo, hi⟩ x = ok (decide (lo ≤ x ∧ x < hi)) := by
  change (do
    let lower ← ok (decide (lo ≤ x))
    if lower then ok (decide (x < hi)) else ok false) = _
  by_cases hl : lo ≤ x <;> simp [hl]

set_option maxRecDepth 4096 in
/-- Every successful string-scanner escape branch consumes a complete declarative escaped character. -/
theorem json_string_escape_step_result {bytes : Slice U8} {cursor out : Usize} {next : U8}
    (hb : bytes.val[cursor.val]? = some 92#u8)
    (hn : bytes.val[cursor.val + 1]? = some next)
    (h : json_string_escape_step bytes cursor next = ok (.inl out)) :
    cursor.val < out.val ∧ out.val ≤ bytes.val.length ∧
      ∃ c, JsonChar (jsonAscii bytes cursor.val out.val) c := by
  unfold json_string_escape_step at h
  split at h
  · obtain ⟨tailCursor, ha, h⟩ := bind_eq_ok h
    have he : tailCursor = out := Sum.inl.inj (Result.ok_injective h)
    subst tailCursor
    have hs := short_escape (c := '"') hb hn (.escape (by decide)) ha
    exact ⟨hs.1, hs.2.1, _, hs.2.2⟩
  · obtain ⟨tailCursor, ha, h⟩ := bind_eq_ok h
    have he : tailCursor = out := Sum.inl.inj (Result.ok_injective h)
    subst tailCursor
    have hs := short_escape (c := '\\') hb hn (.escape (by decide)) ha
    exact ⟨hs.1, hs.2.1, _, hs.2.2⟩
  · obtain ⟨tailCursor, ha, h⟩ := bind_eq_ok h
    have he : tailCursor = out := Sum.inl.inj (Result.ok_injective h)
    subst tailCursor
    have hs := short_escape (c := '/') hb hn (.escape (by decide)) ha
    exact ⟨hs.1, hs.2.1, _, hs.2.2⟩
  · obtain ⟨tailCursor, ha, h⟩ := bind_eq_ok h
    have he : tailCursor = out := Sum.inl.inj (Result.ok_injective h)
    subst tailCursor
    have hs := short_escape (c := '\x08') hb hn (.escape (by decide)) ha
    exact ⟨hs.1, hs.2.1, _, hs.2.2⟩
  · obtain ⟨tailCursor, ha, h⟩ := bind_eq_ok h
    have he : tailCursor = out := Sum.inl.inj (Result.ok_injective h)
    subst tailCursor
    have hs := short_escape (c := '\x0c') hb hn (.escape (by decide)) ha
    exact ⟨hs.1, hs.2.1, _, hs.2.2⟩
  · obtain ⟨tailCursor, ha, h⟩ := bind_eq_ok h
    have he : tailCursor = out := Sum.inl.inj (Result.ok_injective h)
    subst tailCursor
    have hs := short_escape (c := '\n') hb hn (.escape (by decide)) ha
    exact ⟨hs.1, hs.2.1, _, hs.2.2⟩
  · obtain ⟨tailCursor, ha, h⟩ := bind_eq_ok h
    have he : tailCursor = out := Sum.inl.inj (Result.ok_injective h)
    subst tailCursor
    have hs := short_escape (c := '\r') hb hn (.escape (by decide)) ha
    exact ⟨hs.1, hs.2.1, _, hs.2.2⟩
  · obtain ⟨tailCursor, ha, h⟩ := bind_eq_ok h
    have he : tailCursor = out := Sum.inl.inj (Result.ok_injective h)
    subst tailCursor
    have hs := short_escape (c := '\t') hb hn (.escape (by decide)) ha
    exact ⟨hs.1, hs.2.1, _, hs.2.2⟩
  · obtain ⟨r, hr, h⟩ := bind_eq_ok h
    cases r with
    | Err e => simp at h
    | Ok unit =>
      obtain ⟨tailCursor, ha, h⟩ := bind_eq_ok h
      have hadd := UScalar.add_equiv cursor 6#usize
      rw [ha] at hadd
      simp only [Result.match.ok] at hadd
      have htail : tailCursor.val = cursor.val + 6 := by scalar_tac
      simp only [range_u32, bind_ok, decide_eq_true_eq] at h
      split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        simp at h
      · rename_i hnotLow
        split at h
        · rename_i hhigh
          obtain ⟨r, hl, h⟩ := bind_eq_ok h
          cases r with
          | Err e => simp at h
          | Ok low =>
            dsimp! only at h
            split at h
            · rename_i hlow
              obtain ⟨endCursor, he, h⟩ := bind_eq_ok h
              have heq : endCursor = out := Sum.inl.inj (Result.ok_injective h)
              subst endCursor
              have hend := UScalar.add_equiv tailCursor 6#usize
              rw [he] at hend
              simp only [Result.match.ok] at hend
              have hout : out.val = cursor.val + 12 := by scalar_tac
              obtain ⟨hbound, _, _, _⟩ := json_unicode_escape_result hl
              have hchar := json_unicode_surrogate hr hl htail
                (by scalar_tac) (by scalar_tac)
              refine ⟨by omega, by omega,
                Char.ofNat (65536 + (unit.val - 55296)*1024 + (low.val - 56320)), ?_⟩
              rw [hout]
              exact hchar.2.2
            · obtain ⟨_, _, h⟩ := bind_eq_ok h
              simp at h
        · rename_i hnotHigh
          have heq : tailCursor = out := Sum.inl.inj (Result.ok_injective h)
          subst tailCursor
          have hscalar : unit.val < 55296 ∨ 57344 ≤ unit.val := by scalar_tac
          obtain ⟨hbound, _, _, _⟩ := json_unicode_escape_result hr
          refine ⟨by omega, by omega, Char.ofNat unit.val, ?_⟩
          rw [htail]
          exact json_unicode_scalar hr hscalar
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp at h

end

end Kernel.Proof.Reader
