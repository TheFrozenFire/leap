import Proof.Reader.SwarReduction

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Reader

noncomputable section

/-- Positional decimal evaluation of a sequence of ASCII digit bytes. -/
def decimalBytes (bytes : List U8) : Nat :=
  bytes.foldl (fun value byte => value * 10 + (byte.val - 48)) 0

/-- Each counted source byte is an ASCII digit, and the subtracted packed byte is its exact value. -/
theorem digit_run_byte_values {bytes : Array U8 8#usize} {run : Usize}
    (h : ingest.digit_run
      (core.num.U64.wrapping_sub (core.num.U64.from_le_bytes bytes) ingest.ZEROS) = ok run) :
    run.val ≤ 8 ∧ ∀ i, i < run.val →
      ∃ byte, bytes.val[i]? = some byte ∧ 48 ≤ byte.val ∧ byte.val ≤ 57 ∧
        (((core.num.U64.from_le_bytes bytes).bv - 3472328296227680304#64).extractLsb' (8 * i) 8).toNat = byte.val - 48 := by
  obtain ⟨hb, hd⟩ := digit_run_array_digits h
  refine ⟨hb, ?_⟩
  intro i hi
  obtain ⟨hl, hu, hv, he⟩ := hd i hi
  have hi8 : i < 8 := by omega
  have hiLen : i < bytes.val.length := by have := bytes.property; scalar_tac
  have hr := from_le_bytes_extract bytes i hi8
  rw [hr] at hl hu he
  refine ⟨bytes.val[i], List.getElem?_eq_getElem hiLen, hl, hu, ?_⟩
  have hval := congrArg BitVec.toNat he
  have hv' : (((core.num.U64.from_le_bytes bytes).bv - 3472328296227680304#64).extractLsb' (8 * i) 8).toNat ≤ 9 := hv
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hval
  change (_ + 48) % 256 = (bytes.val[i]).val at hval
  omega

/-- Decimal evaluation of packed source bytes equals evaluation of their consumed source prefix. -/
theorem swar_decimal_bytes {bytes : Array U8 8#usize} {run : Usize}
    (h : ingest.digit_run
      (core.num.U64.wrapping_sub (core.num.U64.from_le_bytes bytes) ingest.ZEROS) = ok run) :
    swarDecimalNat run.val ((core.num.U64.from_le_bytes bytes).bv - 3472328296227680304#64) =
      decimalBytes (bytes.val.take run.val) := by
  obtain ⟨hb, hd⟩ := digit_run_byte_values h
  have hprefix : ∀ n, n ≤ run.val →
      swarDecimalNat n ((core.num.U64.from_le_bytes bytes).bv - 3472328296227680304#64) =
        decimalBytes (bytes.val.take n) := by
    intro n hn
    induction n with
    | zero => simp [swarDecimalNat, decimalBytes]
    | succ n ih =>
      obtain ⟨byte, hg, _, _, he⟩ := hd n (by omega)
      rw [swarDecimalNat, ih (by omega), he, List.take_add_one, hg]
      simp [decimalBytes, List.foldl_append]
  exact hprefix run.val (by omega)

/-- The generated SWAR reducer returns the exact decimal value of its original ASCII prefix. -/
theorem digits_value_source {bytes : Array U8 8#usize} {run : Usize} {value : U64}
    (hr : ingest.digit_run
      (core.num.U64.wrapping_sub (core.num.U64.from_le_bytes bytes) ingest.ZEROS) = ok run)
    (hne : 0 < run.val)
    (hv : ingest.digits_value
      (core.num.U64.wrapping_sub (core.num.U64.from_le_bytes bytes) ingest.ZEROS) run = ok value) :
    value.val = decimalBytes (bytes.val.take run.val) ∧
      ∀ byte ∈ bytes.val.take run.val, 48 ≤ byte.val ∧ byte.val ≤ 57 := by
  obtain ⟨hb, hd⟩ := digit_run_array_digits hr
  have hvn := digits_value_nat
    (word := core.num.U64.wrapping_sub (core.num.U64.from_le_bytes bytes) ingest.ZEROS)
    ⟨hne, hb⟩ (by
      intro i hi
      unfold ingest.ZEROS
      exact (hd i hi).2.2.1) hv
  unfold ingest.ZEROS at hvn
  refine ⟨hvn.1.trans (swar_decimal_bytes hr), ?_⟩
  intro byte hm
  obtain ⟨i, hi, he⟩ := List.mem_take_iff_getElem.mp hm
  obtain ⟨b, hg, hl, hu, _⟩ := (digit_run_byte_values hr).2 i (by omega)
  have hbyte : b = byte := by simpa [he] using ((List.getElem?_eq_getElem (by omega)).symm.trans hg).symm
  simpa [hbyte] using And.intro hl hu

end
end Kernel.Proof.Reader
