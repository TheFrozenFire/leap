import Proof.Reader.JsonStringEscapes

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

/-- Validated string bytes, with ordinary bytes retained and escapes checked against the character grammar. -/
inductive JsonStringScan : List U8 → Bool → Prop
  | nil : JsonStringScan [] false
  | plain {b rest escaped} : 32 ≤ b.val → b ≠ 34#u8 → b ≠ 92#u8 →
      JsonStringScan rest escaped → JsonStringScan (b :: rest) escaped
  | escape {chunk rest c escaped} : chunk.head? = some 92#u8 →
      JsonChar (chunk.map (fun b => Char.ofNat b.val)) c →
      JsonStringScan rest escaped → JsonStringScan (chunk ++ rest) true

private def stringStep (bytes : Slice U8) (cursor start : Usize) (escaped : Bool) (b : U8) :
    Result (Sum (Usize × Bool) ((core.result.Result (U32 × U32 × Bool) error_ast.Error) × Usize)) :=
  match b with
  | 34#uscalar =>
    do
    let cursor1 ← cursor + 1#usize
    let i ← lift (UScalar.cast .U32 start)
    let i1 ← lift (UScalar.cast .U32 cursor)
    ok (Sum.inr (core.result.Result.Ok (i, i1, escaped), cursor1))
  | 92#uscalar =>
    do
    let i ← cursor + 1#usize
    let o1 := bytes.val[i.val]?
    match o1 with
    | none =>
      let e ←
        core.convert.IntoFrom.into
          error_ast.Error.Insts.CoreConvertFromShared0Str (toStr
          "invalid JSON escape")
      ok (Sum.inr (core.result.Result.Err e, cursor))
    | some i1 =>
      let s1 ← json_string_escape_step bytes cursor i1
      match s1 with
      | Sum.inl cursor1 => ok (Sum.inl (cursor1, true))
      | Sum.inr p => ok (Sum.inr p)
  | _ =>
    if b < 32#u8
    then
      do
      let e ←
        core.convert.IntoFrom.into
          error_ast.Error.Insts.CoreConvertFromShared0Str (toStr
          "control character in JSON string")
      ok (Sum.inr (core.result.Result.Err e, cursor))
    else do
         let cursor1 ← cursor + 1#usize
         ok (Sum.inl (cursor1, escaped))

/-- Concatenating scanned string intervals retains their exact escape flag. -/
theorem JsonStringScan.append {xs ys : List U8} {ex ey : Bool}
    (hx : JsonStringScan xs ex) (hy : JsonStringScan ys ey) :
    JsonStringScan (xs ++ ys) (ex || ey) := by
  induction hx with
  | nil => exact hy
  | plain hb hq hs _ ih => exact .plain hb hq hs ih
  | escape hh hc _ ih =>
    simpa only [List.append_assoc, Bool.true_or] using JsonStringScan.escape hh hc ih

private theorem slice_one {bytes : Slice U8} {i : Nat} {b : U8}
    (h : bytes.val[i]? = some b) : bytes.val.slice i (i + 1) = [b] := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp h
  simp only [List.slice, Nat.add_sub_cancel_left]
  rw [List.drop_eq_getElem_cons hi]
  simp [he]

private theorem slice_head {bytes : Slice U8} {i j : Nat} {b : U8}
    (h : bytes.val[i]? = some b) (hij : i < j) :
    (bytes.val.slice i j).head? = some b := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp h
  simp only [List.slice]
  rw [List.drop_eq_getElem_cons hi]
  have heq : j - i = (j - i - 1) + 1 := by omega
  rw [heq, List.take_succ_cons]
  simp only [List.head?_cons, he]

private theorem stringStep_continue {bytes : Slice U8} {cursor start next : Usize}
    {escaped outEscaped : Bool} {b : U8}
    (hb : bytes.val[cursor.val]? = some b)
    (h : stringStep bytes cursor start escaped b = ok (.inl (next, outEscaped))) :
    cursor.val < next.val ∧ next.val ≤ bytes.val.length ∧
      ∃ found, outEscaped = (escaped || found) ∧
        JsonStringScan (bytes.val.slice cursor.val next.val) found := by
  unfold stringStep at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp [lift] at h
  · obtain ⟨afterSlash, ha, h⟩ := bind_eq_ok h
    have hadd := UScalar.add_equiv cursor 1#usize
    rw [ha] at hadd
    simp only [Result.match.ok] at hadd
    have hafter : afterSlash.val = cursor.val + 1 := by scalar_tac
    dsimp! only at h
    cases hn : bytes.val[afterSlash.val]? with
    | none =>
      simp only [hn] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp at h
    | some marker =>
      simp only [hn] at h
      obtain ⟨step, hs, h⟩ := bind_eq_ok h
      cases step with
      | inr p => simp at h
      | inl tailCursor =>
        have he := Sum.inl.inj (Result.ok_injective h)
        cases he
        have hr := json_string_escape_step_result hb (hafter ▸ hn) hs
        obtain ⟨hl, hb', c, hc⟩ := hr
        refine ⟨hl, hb', true, by simp, ?_⟩
        simpa only [List.append_nil] using
          JsonStringScan.escape (slice_head hb hl) hc JsonStringScan.nil
  · rename_i hq hs
    split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp at h
    · rename_i hc
      obtain ⟨tailCursor, ha, h⟩ := bind_eq_ok h
      have he := Sum.inl.inj (Result.ok_injective h)
      cases he
      have hadd := UScalar.add_equiv cursor 1#usize
      rw [ha] at hadd
      simp only [Result.match.ok] at hadd
      have hnext : next.val = cursor.val + 1 := by scalar_tac
      have hbound := (List.getElem?_eq_some_iff.mp hb).1
      refine ⟨by omega, by omega, false, by simp, ?_⟩
      rw [hnext, slice_one hb]
      exact .plain (by scalar_tac) hq hs .nil

private theorem escape_not_finish {bytes : Slice U8} {cursor stop : Usize} {marker : U8}
    {a z : U32} {escaped : Bool}
    (h : json_string_escape_step bytes cursor marker = ok (.inr (.Ok (a,z,escaped), stop))) : False := by
  unfold json_string_escape_step at h
  split at h
  all_goals try (solve |
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp at h)
  obtain ⟨r, _, h⟩ := bind_eq_ok h
  cases r with
  | Err e => simp at h
  | Ok unit =>
    obtain ⟨tailCursor, _, h⟩ := bind_eq_ok h
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    cases b with
    | true =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp at h
    | false =>
      obtain ⟨b, _, h⟩ := bind_eq_ok h
      cases b with
      | false => simp at h
      | true =>
        obtain ⟨r, _, h⟩ := bind_eq_ok h
        cases r with
        | Err e => simp at h
        | Ok low =>
          obtain ⟨b, _, h⟩ := bind_eq_ok h
          cases b with
          | true =>
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            simp at h
          | false =>
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            simp at h

private theorem stringStep_finish {bytes : Slice U8} {cursor start stop : Usize}
    {escaped outEscaped : Bool} {b : U8} {a z : U32}
    (hsize : bytes.val.length < U32.max) (hstart : start.val ≤ cursor.val)
    (hb : bytes.val[cursor.val]? = some b)
    (h : stringStep bytes cursor start escaped b = ok (.inr (.Ok (a,z,outEscaped), stop))) :
    a.val = start.val ∧ z.val = cursor.val ∧ stop.val = cursor.val + 1 ∧
      outEscaped = escaped ∧ bytes.val[cursor.val]? = some 34#u8 := by
  have hbound := (List.getElem?_eq_some_iff.mp hb).1
  unfold stringStep at h
  split at h
  · obtain ⟨tailCursor, ha, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok, Result.ok.injEq, Sum.inr.injEq, Prod.mk.injEq,
      core.result.Result.Ok.injEq] at h
    obtain ⟨⟨heA, heZ, heE⟩, heStop⟩ := h
    subst a
    subst z
    subst stop
    have hadd := UScalar.add_equiv cursor 1#usize
    rw [ha] at hadd
    simp only [Result.match.ok] at hadd
    exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, heE.symm, hb⟩
  · obtain ⟨afterSlash, _, h⟩ := bind_eq_ok h
    dsimp! only at h
    cases hn : bytes.val[afterSlash.val]? with
    | none =>
      simp only [hn] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp at h
    | some marker =>
      simp only [hn] at h
      obtain ⟨step, hs, h⟩ := bind_eq_ok h
      cases step with
      | inl tailCursor => simp at h
      | inr p =>
        have he := Sum.inr.inj (Result.ok_injective h)
        subst p
        exact (escape_not_finish hs).elim
  · split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp at h

/-- A successful string loop scans a validated byte sequence and finishes at its closing quote, with an exact escape flag and untruncated content span. -/
theorem json_string_loop_scan (bytes : Slice U8) (start : Usize) :
    ∀ (cursor : Usize) (escaped : Bool) (a z : U32) (outEscaped : Bool) (stop : Usize),
      json.string_loop bytes cursor start escaped = ok (.Ok (a,z,outEscaped), stop) →
      bytes.val.length < U32.max → start.val ≤ cursor.val → cursor.val ≤ bytes.val.length →
      a.val = start.val ∧ cursor.val ≤ z.val ∧ stop.val = z.val + 1 ∧
      stop.val ≤ bytes.val.length ∧ bytes.val[z.val]? = some 34#u8 ∧
      ∃ found, outEscaped = (escaped || found) ∧
        JsonStringScan (bytes.val.slice cursor.val z.val) found := by
  partial_induct json.string_loop
  intro f ih cursor escaped a z outEscaped stop h hsize hstart hcursor
  dsimp only at h
  simp only [core.slice.Slice.get, core.slice.index.Usize.get,
    Slice.getElem?_Usize_eq, bind_ok] at h
  cases hb : bytes.val[cursor.val]? with
  | none =>
    simp only [hb] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp at h
  | some b =>
    simp only [hb] at h
    change (do
      let s ← stringStep bytes cursor start escaped b
      match s with
      | .inl p =>
        let (next, escaped') := p
        f next escaped'
      | .inr result => ok result) = ok (.Ok (a,z,outEscaped), stop) at h
    obtain ⟨step, hs, h⟩ := bind_eq_ok h
    cases step with
    | inr result =>
      have he := Result.ok_injective h
      subst result
      obtain ⟨ha, hz, hstop, he, hq⟩ := stringStep_finish hsize hstart hb hs
      have hb' := (List.getElem?_eq_some_iff.mp hq).1
      refine ⟨ha, by omega, by omega, by omega, hz ▸ hq, false, ?_, ?_⟩
      · simpa using he
      · rw [hz]
        simpa [List.slice] using JsonStringScan.nil
    | inl p =>
      obtain ⟨next, escaped'⟩ := p
      obtain ⟨hl, hr, found, he, hscan⟩ := stringStep_continue hb hs
      obtain ⟨ha, hz, hstop, hbound, hq, restFound, he', hrest⟩ :=
        ih next escaped' a z outEscaped stop h hsize (by omega) hr
      refine ⟨ha, by omega, hstop, hbound, hq, found || restFound, ?_, ?_⟩
      · simp only [he', he, Bool.or_assoc]
      · have hsplits : bytes.val.slice cursor.val z.val =
            bytes.val.slice cursor.val next.val ++ bytes.val.slice next.val z.val := by
          simp only [List.slice]
          have heq : z.val - cursor.val = (next.val - cursor.val) + (z.val - next.val) := by omega
          rw [heq, List.take_add, List.drop_drop]
          have heq : cursor.val + (next.val - cursor.val) = next.val := by omega
          rw [heq]
        rw [hsplits]
        exact hscan.append hrest

/-- A successful string scanner returns precisely the content between its opening and closing quotes. The opening quote is supplied by the generated value/object dispatcher. -/
theorem json_string_scan {bytes : Slice U8} {cursor stop : Usize} {a z : U32} {escaped : Bool}
    (hsize : bytes.val.length < U32.max)
    (hquote : bytes.val[cursor.val]? = some 34#u8)
    (h : json.string bytes cursor = ok (.Ok (a,z,escaped), stop)) :
    a.val = cursor.val + 1 ∧ a.val ≤ z.val ∧ stop.val = z.val + 1 ∧
      stop.val ≤ bytes.val.length ∧ bytes.val[z.val]? = some 34#u8 ∧
      JsonStringScan (bytes.val.slice a.val z.val) escaped := by
  unfold json.string at h
  obtain ⟨next, hn, h⟩ := bind_eq_ok h
  have hadd := UScalar.add_equiv cursor 1#usize
  rw [hn] at hadd
  simp only [Result.match.ok] at hadd
  have hnext : next.val = cursor.val + 1 := by scalar_tac
  have hb := (List.getElem?_eq_some_iff.mp hquote).1
  obtain ⟨ha, hz, hstop, hb', hq, found, he, hscan⟩ :=
    json_string_loop_scan bytes next next false a z escaped stop h hsize (by omega) (by omega)
  simp only [Bool.false_or] at he
  subst found
  exact ⟨by omega, by omega, hstop, hb', hq, ha ▸ hscan⟩

end

end Kernel.Proof.Reader
