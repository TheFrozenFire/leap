import Proof.Native.LineLayout

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Native

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000


private def bytePosition (n : Nat) (h : n ≤ Usize.max) : Usize :=
  UScalar.ofNatCore n (by scalar_tac)

private theorem bytePosition_val (n : Nat) (h : n ≤ Usize.max) :
    (bytePosition n h).val = n := UScalar.ofNatCore_val_eq ..

private theorem position_next (stop : Usize) (h : stop.val + 1 ≤ Usize.max) :
    stop + 1#usize = ok (bytePosition (stop.val + 1) h) := by
  obtain ⟨out, ho, hv⟩ := Reader.json_spec_returns
    (UScalar.add_spec (x := stop) (y := 1#usize) (by scalar_tac))
  have he : out = bytePosition (stop.val + 1) h := by
    apply UScalar.eq_of_val_eq
    simpa only [bytePosition_val, UScalar.ofNatCore_val_eq] using hv
  simpa only [he] using ho

/-- The exact LF-terminated byte sequence of a sequence of fixed records. -/
def recordBytes (lines : List Str) : List U8 :=
  lines.flatMap fun line => line.val ++ [10#u8]

/-- Native embedded records use ASCII JSON text without literal line breaks.
Escaped newlines and carriage returns remain ordinary JSON source bytes. -/
def FixedRecordText (line : Str) : Prop :=
  (∀ b ∈ line.val, b.val < 128) ∧ 10#u8 ∉ line.val ∧ 13#u8 ∉ line.val

/-- An exact remaining suffix gives each occupied byte's original position. -/
theorem suffix_index {α : Type} {xs ys : List α} {start i : Nat} {b : α}
    (h : xs.drop start = ys) (hi : ys[i]? = some b) : xs[start + i]? = some b := by
  rw [← h, List.getElem?_drop] at hi
  exact hi

/-- A fixed record sequence determines the generated loader's complete line
layout. Only finite byte-list properties are required of each record, and the
strict size bound makes the final LF increment valid on every pointer width. -/
theorem fixed_layout_suffix (text : Str) (bytes : Slice U8)
    (hbytes : bytes.val = text.val) (hsize : bytes.val.length < Usize.max) :
    ∀ (lines : List Str) (start : Usize),
      (∀ line ∈ lines, FixedRecordText line) →
      bytes.val.drop start.val = recordBytes lines →
      FixedLineLayout text bytes lines start := by
  intro lines
  induction lines with
  | nil =>
    intro start _ hsource
    apply FixedLineLayout.nil
    have h := List.length_eq_zero_iff.mpr hsource
    simp only [List.length_drop] at h
    scalar_tac
  | cons line lines ih =>
    intro start hall hsource
    obtain ⟨hascii, hnl, hcr⟩ := hall line (by simp)
    have hsource' : bytes.val.drop start.val = line.val ++ 10#u8 :: recordBytes lines := by
      simpa only [recordBytes, List.flatMap_cons, List.append_assoc, List.singleton_append] using hsource
    have hlength := congrArg List.length hsource'
    simp only [List.length_drop, List.length_append, List.length_cons] at hlength
    have hbound : start.val + line.val.length < bytes.val.length := by omega
    let stop : Usize := bytePosition (start.val + line.val.length) (by omega)
    have hstopval : stop.val = start.val + line.val.length := bytePosition_val ..
    have hget : bytes.val[stop.val]? = some 10#u8 := by
      rw [hstopval]
      apply suffix_index hsource'
      simp
    have hscan : ∀ i b, start.val ≤ i → i < stop.val → bytes.val[i]? = some b → b ≠ 10#u8 := by
      intro i b hi hs hg
      have he : line.val[i - start.val]? = some b := by
        have hh : (bytes.val.drop start.val)[i - start.val]? = some b := by
          simpa only [List.getElem?_drop, Nat.add_sub_cancel' hi] using hg
        rw [hsource', List.getElem?_append_left (by omega)] at hh
        exact hh
      exact fun heq => hnl (heq ▸ List.mem_of_getElem? he)
    have hbefore : start.val < stop.val → bytes.val[stop.val - 1]? ≠ some 13#u8 := by
      intro hlt hg
      apply hcr
      have hi : start.val ≤ stop.val - 1 := by omega
      have hh : (bytes.val.drop start.val)[stop.val - 1 - start.val]? = some 13#u8 := by
        simpa only [List.getElem?_drop, Nat.add_sub_cancel' hi] using hg
      rw [hsource', List.getElem?_append_left (by omega)] at hh
      exact List.mem_of_getElem? hh
    have hstart : StdModel.charBoundary text start.val = true := by
      cases hfirst : line.val with
      | nil =>
        have hs : bytes.val[start.val]? = some 10#u8 := by
          have hv := hget
          simpa [hstopval, hfirst] using hv
        simp only [StdModel.charBoundary, ← hbytes, hs]
        split
        · rfl
        · decide
      | cons b bs =>
        have hs : bytes.val[start.val]? = some b := by
          simpa using suffix_index (i := 0) hsource' (by simp [hfirst])
        have hb := hascii b (by simp [hfirst])
        simp only [StdModel.charBoundary, ← hbytes, hs]
        split
        · rfl
        · simp only [hb, true_or, decide_true]
    have hend : StdModel.charBoundary text stop.val = true := by
      simp only [StdModel.charBoundary, ← hbytes, hget]
      split
      · rfl
      · decide
    have hline : line.val = (text.val.take stop.val).drop start.val := by
      rw [← hbytes, List.drop_take]
      rw [hsource', hstopval, Nat.add_sub_cancel_left]
      simp
    have hinterval := referenceLine_of_interval hbytes start stop hget
      (by omega) hscan hbefore hstart hend hline
    let next : Usize := bytePosition (stop.val + 1) (by omega)
    have hnextval : next.val = stop.val + 1 := bytePosition_val ..
    have hnext : stop + 1#usize = ok next := position_next stop _
    have htail : bytes.val.drop next.val = recordBytes lines := by
      rw [hnextval]
      have he : stop.val + 1 = start.val + (line.val.length + 1) := by omega
      rw [he, ← List.drop_drop, hsource']
      simp
    have hguard : start < Slice.len bytes := by
      change start.val < (Slice.len bytes).val
      rw [Slice.len_val]
      change start.val < bytes.val.length
      omega
    exact FixedLineLayout.cons hguard hinterval hnext
      (ih next (fun l hl => hall l (by simp [hl])) htail)

/-- A fixed record sequence starting at byte zero supplies all scanner and
substring evidence needed by `fixed_load_of_records`. -/
theorem fixed_layout (text : Str) (lines : List Str)
    (hsize : text.val.length < Usize.max)
    (hall : ∀ line ∈ lines, FixedRecordText line)
    (hsource : text.val = recordBytes lines) :
    FixedLineLayout text (Slice.from text.val text.property) lines 0#usize := by
  apply fixed_layout_suffix text (Slice.from text.val text.property)
    (by simp only [Slice.from_val]) (by simpa only [Slice.from_val] using hsize) lines 0#usize hall
  simpa only [Slice.from_val, UScalar.ofNatCore_val_eq, List.drop_zero] using hsource

end Kernel.Proof.Native
