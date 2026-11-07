import Proof.Reader.Lines
import Proof.Fixpoint
import Aeneas.Std.Array.ArraySlice
import Aeneas.Std.Scalar.EqOrd


open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

noncomputable section

private theorem byte_slice_eq {a b : Slice U8} {equal : Bool}
    (h : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok equal) :
    equal = true ↔ a = b := by
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a b
    (by intro x y; simp [core.cmp.impls.PartialEqU8.ne, spec_ok])
  rw [h] at hs
  simpa only [spec_ok] using hs

/-- A successful literal match advances by its exact byte length and matches the entire consumed interval. Failure preserves the cursor. -/
theorem literal_result {c : ingest.Exact} {s : Slice U8} {matched : Option Unit}
    {out : ingest.Exact} (h : ingest.Exact.literal c s = ok (matched, out)) :
    out.bytes = c.bytes ∧
      (match matched with
       | none => out = c
       | some _ => c.at.val ≤ out.at.val ∧ out.at.val ≤ c.bytes.val.length ∧
           out.at.val = c.at.val + s.val.length ∧ c.bytes.val.slice c.at.val out.at.val = s.val) := by
  unfold ingest.Exact.literal at h
  obtain ⟨stop, hstop, h⟩ := bind_eq_ok h
  have hadd := UScalar.add_equiv c.at (Slice.len s)
  rw [hstop] at hadd
  simp only [Result.match.ok] at hadd
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get] at h
  split at h
  · rename_i hbounds
    simp only [bind_ok] at h
    obtain ⟨equal, hequal, h⟩ := bind_eq_ok h
    have heq := byte_slice_eq hequal
    simp only [core.bool.Bool.thenTupleliteralclosure, bind_ok] at h
    cases equal with
    | false =>
      change ok (none, c) = ok (matched, out) at h
      have ho : matched = none ∧ out = c := by simpa using (Result.ok_injective h).symm
      obtain ⟨rfl, rfl⟩ := ho
      exact ⟨rfl, rfl⟩
    | true =>
      change ok (some (), { c with «at» := stop }) = ok (matched, out) at h
      have ho : matched = some () ∧ out = { c with «at» := stop } := by
        simpa using (Result.ok_injective h).symm
      obtain ⟨rfl, rfl⟩ := ho
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · scalar_tac
      · exact hbounds.2
      · simpa using hadd.2.1
      · simpa [Slice.from, Slice.val, Data.ListN.ListN.from_to_inverse] using congrArg Slice.val (heq.mp rfl)
  · simp only [bind_ok, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩

/-- Extending a newline-free prefix by a newline-free interval preserves the cursor invariant. -/
theorem beforeNewline_advance {c : ingest.Exact} {stop : Usize}
    (hc : BeforeNewline c) (hstart : c.at.val ≤ stop.val)
    (hstop : stop.val ≤ c.bytes.val.length)
    (hbytes : Shell.newline ∉ c.bytes.val.slice c.at.val stop.val) :
    BeforeNewline { c with «at» := stop } := by
  refine ⟨hstop, ?_⟩
  have hsplit : c.bytes.val.take stop.val =
      c.bytes.val.take c.at.val ++ c.bytes.val.slice c.at.val stop.val := by
    simp only [List.slice]
    rw [← List.take_add]
    congr 1
    omega
  rw [hsplit, List.mem_append]
  exact not_or.mpr ⟨hc.2, hbytes⟩

/-- Literal matching consumes no newline when its literal contains none, including failed probes. -/
theorem literal_beforeNewline {c : ingest.Exact} {s : Slice U8}
    {matched : Option Unit} {out : ingest.Exact} (hc : BeforeNewline c)
    (hs : Shell.newline ∉ s.val) (h : ingest.Exact.literal c s = ok (matched, out)) :
    BeforeNewline out := by
  have hr := literal_result h
  cases matched with
  | none => exact hr.2 ▸ hc
  | some value =>
    have ho : out = { c with «at» := out.at } := by cases c; cases out; simp_all
    rw [ho]
    exact beforeNewline_advance hc hr.2.1 hr.2.2.1 (hr.2.2.2.2 ▸ hs)

/-- A successful plain-string scan stops at a quote and encounters no newline, including its closing quote. -/
theorem plain_end_result (bytes : Slice U8) :
    ∀ start stop, ingest.plain_end_loop bytes start = ok (some stop) →
      start.val ≤ stop.val ∧ stop.val < bytes.val.length ∧
      bytes.val[stop.val]? = some 34#u8 ∧
      ∀ i, start.val ≤ i → i ≤ stop.val → bytes.val[i]? ≠ some Shell.newline := by
  partial_induct ingest.plain_end_loop
  intro f ih start stop h
  dsimp only at h
  simp only [core.slice.Slice.get, core.slice.index.Usize.get,
    Slice.getElem?_Usize_eq, bind_ok] at h
  cases hx : bytes.val[start.val]? with
  | none => simp [hx] at h
  | some b =>
    simp only [hx] at h
    split at h
    · have he : start = stop := by simpa using Result.ok_injective h
      subst stop
      refine ⟨Nat.le_refl _, (List.getElem?_eq_some_iff.mp hx).1, hx, ?_⟩
      intro i hleft hright
      have hi : i = start.val := by scalar_tac
      norm_num [hi, hx, Shell.newline]
      decide
    · simp at h
    · rename_i hquote hslash
      have hzero : 0#u8 ≤ b := by scalar_tac
      simp only [hzero, ↓reduceIte] at h
      split at h
      · simp at h
      · rename_i hcontrol
        simp only [bind_ok] at h
        obtain ⟨next, hn, h⟩ := bind_eq_ok h
        have hadd := UScalar.add_equiv start 1#usize
        rw [hn] at hadd
        simp only [Result.match.ok] at hadd
        obtain ⟨hstart, hstop, hquote, hscan⟩ := ih next stop h
        refine ⟨by scalar_tac, hstop, hquote, ?_⟩
        intro i hleft hright
        by_cases he : i = start.val
        · have hb : b ≠ Shell.newline := by
            intro hb
            subst b
            norm_num [Shell.newline] at hcontrol
          simpa [he, hx] using hb
        · apply hscan i (by scalar_tac) hright

/-- A successful plain-string scan extends a newline-free cursor prefix through the closing quote. -/
theorem plain_end_beforeNewline {c : ingest.Exact} {stop : Usize}
    (hc : BeforeNewline c) (h : ingest.plain_end c.bytes c.at = ok (some stop))
    {next : Usize} (hn : stop + 1#usize = ok next) :
    BeforeNewline { c with «at» := next } := by
  obtain ⟨hstart, hstop, _, hscan⟩ := plain_end_result c.bytes c.at stop h
  have hadd := UScalar.add_equiv stop 1#usize
  rw [hn] at hadd
  simp only [Result.match.ok] at hadd
  refine ⟨by scalar_tac, ?_⟩
  rw [List.mem_take_iff_getElem]
  rintro ⟨i, hi, hx⟩
  by_cases hb : i < c.at.val
  · apply hc.2
    rw [List.mem_take_iff_getElem]
    exact ⟨i, by scalar_tac, hx⟩
  · apply hscan i (by scalar_tac) (by scalar_tac)
    exact List.getElem?_eq_some_iff.mpr ⟨by scalar_tac, hx⟩

/-- Plain-string parsing preserves the source bytes and a newline-free consumed prefix on both successful and failed probes. -/
theorem plain_string_beforeNewline {c : ingest.Exact} {text : Option Str} {out : ingest.Exact}
    (hc : BeforeNewline c) (h : ingest.Exact.plain_string c = ok (text, out)) :
    out.bytes = c.bytes ∧ BeforeNewline out := by
  unfold ingest.Exact.plain_string at h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨matched, c1⟩, hliteral, h⟩ := bind_eq_ok h
  have hbytes := (literal_result hliteral).1
  have hcursor := literal_beforeNewline hc (by decide) hliteral
  cases matched with
  | none =>
    cases Result.ok_injective h
    exact ⟨hbytes, hcursor⟩
  | some value =>
    obtain ⟨stop, hstop, h⟩ := bind_eq_ok h
    cases stop with
    | none =>
      cases Result.ok_injective h
      exact ⟨hbytes, hcursor⟩
    | some stop =>
      obtain ⟨bytes, _, h⟩ := bind_eq_ok h
      obtain ⟨decoded, _, h⟩ := bind_eq_ok h
      obtain ⟨valid, hvalid, h⟩ := bind_eq_ok h
      cases valid with
      | none =>
        cases Result.ok_injective h
        exact ⟨hbytes, hcursor⟩
      | some valid =>
        obtain ⟨next, hn, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨hbytes, plain_end_beforeNewline hcursor hstop hn⟩

/-- Probing newline-free binder spellings preserves both the current prefix and the common restart prefix. -/
theorem binder_info_loop_beforeNewline {items : List (Slice U8)} {c : ingest.Exact}
    {start : Usize} {matched : Option Unit} {out : ingest.Exact}
    (hs : ∀ info ∈ items, Shell.newline ∉ info.val)
    (hc : BeforeNewline c) (hstart : BeforeNewline { c with «at» := start })
    (h : ingest.Exact.binder_info_loop ⟨items⟩ c start = ok (matched, out)) :
    out.bytes = c.bytes ∧ BeforeNewline out := by
  induction items generalizing c matched out with
  | nil =>
    rw [ingest.Exact.binder_info_loop] at h
    simp only [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
      StdModel.arrayIterator, StdModel.arrayNext, bind_ok] at h
    cases Result.ok_injective h
    exact ⟨rfl, hc⟩
  | cons info items ih =>
    rw [ingest.Exact.binder_info_loop] at h
    simp only [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
      StdModel.arrayIterator, StdModel.arrayNext, bind_ok] at h
    obtain ⟨⟨found, c1⟩, hliteral, h⟩ := bind_eq_ok h
    have hbytes := (literal_result hliteral).1
    have hcursor := literal_beforeNewline hstart (hs info (by simp)) hliteral
    cases found with
    | some value =>
      simp only [core.option.Option.is_some] at h
      cases Result.ok_injective h
      exact ⟨hbytes, hcursor⟩
    | none =>
      simp only [core.option.Option.is_some] at h
      have hrestart : BeforeNewline { c1 with «at» := start } := by
        simpa only [BeforeNewline, hbytes] using hstart
      obtain ⟨hfinal, hcursor⟩ := ih (by intro s hmem; exact hs s (by simp [hmem])) hcursor hrestart h
      exact ⟨hfinal.trans hbytes, hcursor⟩

/-- Binder-info parsing consumes no newline on successful or failed probes. -/
theorem binder_info_beforeNewline {c : ingest.Exact} {matched : Option Unit} {out : ingest.Exact}
    (hc : BeforeNewline c) (h : ingest.Exact.binder_info c = ok (matched, out)) :
    out.bytes = c.bytes ∧ BeforeNewline out := by
  unfold ingest.Exact.binder_info at h
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index,
    lift, bind_ok, Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter] at h
  apply binder_info_loop_beforeNewline (c := c) (start := c.at) (hc := hc) (hstart := hc) (h := h)
  decide

end

end Kernel.Proof.Reader
