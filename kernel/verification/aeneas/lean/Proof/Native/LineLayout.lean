import Proof.Native.FixedRecordTrace
import Proof.Reader.JsonDecodeSupport

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Native

set_option backward.isDefEq.respectTransparency false

/-- A terminating newline with no earlier newline determines the generated
native line scan, on either supported pointer width. -/
theorem line_end_at (bytes : Slice U8) (initial stop : Usize)
    (hstop : bytes.val[stop.val]? = some 10#u8) :
    ∀ current, current.val ≤ stop.val →
      (∀ i b, current.val ≤ i → i < stop.val → bytes.val[i]? = some b → b ≠ 10#u8) →
      native.line_end_loop bytes initial current = ok stop := by
  intro current hle hn
  have hbound : stop.val < bytes.val.length := (List.getElem?_eq_some_iff.mp hstop).1
  by_cases he : current = stop
  · subst current
    rw [native.line_end_loop]
    have hlt : stop < Slice.len bytes := by scalar_tac
    simp only [hlt, ↓reduceIte, Slice.index_usize, Slice.getElem?_Usize_eq,
      hstop, bind_ok, bne_self_eq_false, Bool.false_eq_true]
  · have hlt : current.val < stop.val := by
      have hne : current.val ≠ stop.val := fun h => he (UScalar.eq_of_val_eq h)
      omega
    have hb : current.val < bytes.val.length := by omega
    let b := bytes.val[current.val]
    have hget : bytes.val[current.val]? = some b := List.getElem?_eq_some_iff.mpr ⟨hb, rfl⟩
    have hbn : b ≠ 10#u8 := hn _ _ (Nat.le_refl _) hlt hget
    let next : Usize := UScalar.ofNatCore (current.val + 1) (by have := stop.hBounds; omega)
    have hadd : current + 1#usize = ok next := by
      have hh := UScalar.add_spec (x := current) (y := 1#usize) (by scalar_tac)
      obtain ⟨out, ho, hv⟩ := Reader.json_spec_returns hh
      have heq : out = next := by apply UScalar.eq_of_val_eq; scalar_tac
      simpa [heq] using ho
    rw [native.line_end_loop]
    have hcur : current < Slice.len bytes := by scalar_tac
    simp only [hcur, ↓reduceIte, Slice.index_usize, Slice.getElem?_Usize_eq, hget,
      bind_ok, bne_iff_ne, hadd]
    split
    · simp only [bind_ok]
      exact line_end_at bytes initial stop hstop next (by scalar_tac)
        (fun i b hi hs hg => hn i b (by scalar_tac) hs hg)
    · rename_i hbad
      exact False.elim (hbad hbn)
termination_by current => stop.val - current.val

/-- The generated native line operation returns an LF-terminated, non-CR
record at its exact original byte interval. The boundary premises are the
UTF-8 string-slice checks performed by the collection model. -/
theorem referenceLine_of_interval {text : Str} {bytes : Slice U8} {line : Str}
    (hbytes : bytes.val = text.val) (start stop : Usize)
    (hstop : bytes.val[stop.val]? = some 10#u8) (hle : start.val ≤ stop.val)
    (hn : ∀ i b, start.val ≤ i → i < stop.val → bytes.val[i]? = some b → b ≠ 10#u8)
    (hcr : start.val < stop.val → bytes.val[stop.val - 1]? ≠ some 13#u8)
    (hs : StdModel.charBoundary text start.val = true)
    (he : StdModel.charBoundary text stop.val = true)
    (hline : line.val = (text.val.take stop.val).drop start.val) :
    referenceLine text bytes start = ok (line, stop) := by
  have hscan := line_end_at bytes start stop hstop start hle hn
  have hbound : stop.val < bytes.val.length := (List.getElem?_eq_some_iff.mp hstop).1
  have hindex : Str.Insts.CoreOpsIndexIndex.index
      core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr text
      { start, «end» := stop } = ok line := by
    simp only [Str.Insts.CoreOpsIndexIndex.index,
      core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index, StdModel.strGet]
    have hb : start.val ≤ stop.val ∧ stop.val ≤ text.val.length ∧
        StdModel.charBoundary text start.val ∧ StdModel.charBoundary text stop.val :=
      ⟨hle, by simpa [hbytes] using Nat.le_of_lt hbound, hs, he⟩
    simp only [hb, and_self, ↓reduceDIte, bind_ok]
    congr 1
    apply (Slice.eq_iff _ _).mpr
    simpa only [Slice.from_val] using hline.symm
  unfold referenceLine native.line_end
  rw [hscan]
  simp only [bind_ok]
  have hlt : stop < Slice.len bytes := by scalar_tac
  simp only [hlt, ↓reduceIte]
  by_cases hp : stop > start
  · have hsub : stop - 1#usize = ok (UScalar.ofNatCore (stop.val - 1)
        (by have := stop.hBounds; omega)) := by
      have hh := UScalar.sub_spec (x := stop) (y := 1#usize) (by scalar_tac)
      obtain ⟨out, ho, hv⟩ := Reader.json_spec_returns hh
      have heq : out = UScalar.ofNatCore (stop.val - 1) (by have := stop.hBounds; omega) := by
        apply UScalar.eq_of_val_eq
        scalar_tac
      simpa [heq] using ho
    have hb : stop.val - 1 < bytes.val.length := by omega
    have hncr := hcr (by scalar_tac)
    have hne : bytes.val[stop.val - 1] ≠ 13#u8 := by
      intro heq
      apply hncr
      exact List.getElem?_eq_some_iff.mpr ⟨hb, heq⟩
    simp only [hp, ↓reduceIte, hsub, bind_ok, Slice.index_usize, Slice.getElem?_Usize_eq,
      UScalar.ofNatCore_val_eq, List.getElem?_eq_getElem hb, hne, hindex]
  · simp only [hp, ↓reduceIte, bind_ok, hindex]

end Kernel.Proof.Native
