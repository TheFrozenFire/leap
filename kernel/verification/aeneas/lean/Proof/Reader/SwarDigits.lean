import Proof.Reader.Swar
import Std.Tactic.BVDecide

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Reader

noncomputable section

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

/-- High-bit markers for nondecimal bytes after subtracting ASCII zero. -/
def swarDigitMask (digits : BitVec 64) : BitVec 64 :=
  ((digits + 8536140394893047414#64) ||| digits) &&& 9259542123273814144#64

/-- An unmarked byte prefix consists entirely of ASCII decimal digits, including subtraction borrows. -/
theorem swar_prefix_digit (word : BitVec 64) (i : Nat) (hi : i < 8)
    (h : swarDigitMask (word - 3472328296227680304#64) &&&
      BitVec.ofNat 64 (2 ^ (8 * (i + 1)) - 1) = 0#64) :
    48#8 ≤ word.extractLsb' (8 * i) 8 ∧ word.extractLsb' (8 * i) 8 ≤ 57#8 ∧
      (word - 3472328296227680304#64).extractLsb' (8 * i) 8 ≤ 9#8 ∧
      (word - 3472328296227680304#64).extractLsb' (8 * i) 8 + 48#8 = word.extractLsb' (8 * i) 8 := by
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals unfold swarDigitMask at h
  all_goals bv_decide (config := {timeout := 120})

/-- Zero low bits make their complete prefix mask zero. -/
theorem bitvec_prefix_zero {word : BitVec 64} {count : Nat}
    (h : ∀ i, i < count → word.getLsbD i = false) :
    word &&& BitVec.ofNat 64 (2 ^ count - 1) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases hb : i < count
  · simp [h i hb, hb]
  · simp [hb]

/-- The generated SWAR run marks every bit below its returned byte count as zero. -/
theorem digit_run_prefix {digits : U64} {run : Usize}
    (h : ingest.digit_run digits = ok run) :
    run.val ≤ 8 ∧
      ∀ i, i < 8 * run.val → (swarDigitMask digits.bv).getLsbD i = false := by
  unfold ingest.digit_run at h
  simp only [lift, bind_ok] at h
  obtain ⟨count, hc, h⟩ := Proof.Fixpoint.bind_eq_ok h
  simp only [core.num.U64.trailing_zeros] at hc
  split at hc
  · simp only [Result.ok.injEq] at hc
    have he := congrArg (fun x : U32 => x.val) hc
    simp only [U32.ofNatCore_val_eq] at he
    obtain ⟨quotient, hq, h⟩ := Proof.Fixpoint.bind_eq_ok h
    obtain ⟨q, hq', hval⟩ := UScalar.div_spec (y := 8#u32) count (by decide)
    rw [hq] at hq'
    cases Result.ok_injective hq'
    cases Result.ok_injective h
    have hcast : (UScalar.cast .Usize quotient).val = quotient.val := by scalar_tac
    have hb := trailingZeros_le 64
      ((core.num.U64.wrapping_add digits 8536140394893047414#u64 ||| digits) &&&
        9259542123273814144#u64).val
    refine ⟨by scalar_tac, ?_⟩
    intro i hi
    have hz := trailingZeros_bit (width := 64)
      (n := ((core.num.U64.wrapping_add digits 8536140394893047414#u64 ||| digits) &&&
        9259542123273814144#u64).val) (i := i) (by scalar_tac)
    exact hz
  · simp at hc

/-- Every byte counted by the generated SWAR scanner is an ASCII decimal digit with its exact subtracted digit value. -/
theorem digit_run_array_digits {bytes : Array U8 8#usize} {run : Usize}
    (h : ingest.digit_run
      (core.num.U64.wrapping_sub (core.num.U64.from_le_bytes bytes) ingest.ZEROS) = ok run) :
    run.val ≤ 8 ∧ ∀ i, i < run.val →
      let raw := (core.num.U64.from_le_bytes bytes).bv
      48#8 ≤ raw.extractLsb' (8 * i) 8 ∧ raw.extractLsb' (8 * i) 8 ≤ 57#8 ∧
      (raw - 3472328296227680304#64).extractLsb' (8 * i) 8 ≤ 9#8 ∧
      (raw - 3472328296227680304#64).extractLsb' (8 * i) 8 + 48#8 = raw.extractLsb' (8 * i) 8 := by
  obtain ⟨hb, hp⟩ := digit_run_prefix h
  refine ⟨hb, ?_⟩
  intro i hi
  apply swar_prefix_digit _ i (by omega)
  apply bitvec_prefix_zero
  intro j hj
  have hjr : j < 8 * run.val := by clear h hp; omega
  have hzero := hp j hjr
  unfold ingest.ZEROS at hzero
  exact hzero

end
end Kernel.Proof.Reader
