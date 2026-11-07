import Proof.Reader.Swar

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Reader

noncomputable section

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

/-- High-bit markers for nondecimal bytes after subtracting ASCII zero. -/
def swarDigitMask (digits : BitVec 64) : BitVec 64 :=
  ((digits + 8536140394893047414#64) ||| digits) &&& 9259542123273814144#64

private theorem slice_mod (n start len : Nat) (h : start + len ≤ 64) :
    n % 2 ^ 64 / 2 ^ start % 2 ^ len = n / 2 ^ start % 2 ^ len := by
  have hp : 2 ^ 64 = 2 ^ start * 2 ^ (64 - start) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hp, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
private theorem byte_add_nat (a b : BitVec 64) (i : Nat) (hi : i < 8) :
    ((a + b).extractLsb' (8 * i) 8).toNat =
      ((a.extractLsb' (8 * i) 8).toNat + (b.extractLsb' (8 * i) 8).toNat +
        if 2 ^ (8 * i) ≤ a.toNat % 2 ^ (8 * i) + b.toNat % 2 ^ (8 * i)
        then 1 else 0) % 256 := by
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_add, Nat.shiftRight_eq_div_pow]
  rw [slice_mod _ _ _ (by omega), Nat.add_div (Nat.two_pow_pos _)]
  omega
private theorem byte_high_false (a : BitVec 64) (i : Nat)
    (h : a.getLsbD (8 * i + 7) = false) :
    (a.extractLsb' (8 * i) 8).toNat < 128 := by
  have he : (a.extractLsb' (8 * i) 8).msb = false := by
    simpa [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_extractLsb'] using h
  exact BitVec.toNat_lt_of_msb_false he
private theorem digit_byte_bound (digits : BitVec 64) (i : Nat) (hi : i < 8)
    (h0 : digits.getLsbD (8 * i + 7) = false)
    (h1 : (digits + 8536140394893047414#64).getLsbD (8 * i + 7) = false) :
    digits.extractLsb' (8 * i) 8 ≤ 9#8 := by
  have ha := byte_high_false digits i h0
  have hb := byte_high_false (digits + 8536140394893047414#64) i h1
  have he := byte_add_nat digits 8536140394893047414#64 i hi
  have hc : ((8536140394893047414#64).extractLsb' (8 * i) 8).toNat = 118 := by
    have h : ∀ j : Fin 8, ((8536140394893047414#64).extractLsb' (8 * j.val) 8).toNat = 118 := by decide
    exact h ⟨i, hi⟩
  rw [hc] at he
  change (digits.extractLsb' (8 * i) 8).toNat ≤ 9
  split at he <;> omega

/-- An unmarked byte prefix consists entirely of ASCII decimal digits, including subtraction borrows. -/
theorem swar_prefix_digit (word : BitVec 64) (i : Nat) (hi : i < 8)
    (h : swarDigitMask (word - 3472328296227680304#64) &&&
      BitVec.ofNat 64 (2 ^ (8 * (i + 1)) - 1) = 0#64) :
    48#8 ≤ word.extractLsb' (8 * i) 8 ∧ word.extractLsb' (8 * i) 8 ≤ 57#8 ∧
      (word - 3472328296227680304#64).extractLsb' (8 * i) 8 ≤ 9#8 ∧
      (word - 3472328296227680304#64).extractLsb' (8 * i) 8 + 48#8 = word.extractLsb' (8 * i) 8 := by
  have hb : ∀ j : Fin 8, j.val ≤ i →
      (word - 3472328296227680304#64).getLsbD (8 * j.val + 7) = false ∧
      (word - 3472328296227680304#64 + 8536140394893047414#64).getLsbD
        (8 * j.val + 7) = false := by
    intro j hj
    have he := congrArg (fun v : BitVec 64 => v.getLsbD (8 * j.val + 7)) h
    have hm : (9259542123273814144#64).getLsbD (8 * j.val + 7) = true := by
      exact (by decide : ∀ k : Fin 8, (9259542123273814144#64).getLsbD (8 * k.val + 7) = true) j
    have hp : (BitVec.ofNat 64 (2 ^ (8 * (i + 1)) - 1)).getLsbD
        (8 * j.val + 7) = true := by
      simp only [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
      simp [show 8 * j.val + 7 < 64 by omega, show 8 * j.val + 7 < 8 * (i + 1) by omega]
    simpa [swarDigitMask, BitVec.getLsbD_and, BitVec.getLsbD_or, hm, hp,
      Bool.or_eq_false_iff, and_comm] using he
  have hd : ∀ j, j ≤ i → (word - 3472328296227680304#64).extractLsb' (8 * j) 8 ≤ 9#8 := by
    intro j hj
    obtain ⟨h0, h1⟩ := hb ⟨j, by omega⟩ hj
    exact digit_byte_bound _ j (by omega) h0 h1
  let digits := word - 3472328296227680304#64
  have hcarry : digits.toNat % 2 ^ (8 * i) +
      (3472328296227680304#64).toNat % 2 ^ (8 * i) < 2 ^ (8 * i) := by
    have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    have hp : ∀ j, j < i → (digits.extractLsb' (8 * j) 8).toNat ≤ 9 := by
      intro j hj
      exact hd j (by omega)
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
      exact Nat.mod_one _
    · have hp' := hp 0 (by decide)
      have he := Nat.mod_mul_right_div_self digits.toNat 1 256
      simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at hp'
      norm_num at hp' he ⊢
      omega
    · have hp' := hp 1 (by decide)
      have he := Nat.mod_mul_right_div_self digits.toNat 256 256
      simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at hp'
      norm_num at hp' he ⊢
      omega
    · have hp' := hp 2 (by decide)
      have he := Nat.mod_mul_right_div_self digits.toNat 65536 256
      simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at hp'
      norm_num at hp' he ⊢
      omega
    · have hp' := hp 3 (by decide)
      have he := Nat.mod_mul_right_div_self digits.toNat 16777216 256
      simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at hp'
      norm_num at hp' he ⊢
      omega
    · have hp' := hp 4 (by decide)
      have he := Nat.mod_mul_right_div_self digits.toNat 4294967296 256
      simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at hp'
      norm_num at hp' he ⊢
      omega
    · have hp' := hp 5 (by decide)
      have he := Nat.mod_mul_right_div_self digits.toNat 1099511627776 256
      simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at hp'
      norm_num at hp' he ⊢
      omega
    · have hp' := hp 6 (by decide)
      have he := Nat.mod_mul_right_div_self digits.toNat 281474976710656 256
      simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at hp'
      norm_num at hp' he ⊢
      omega
  have hz : ((3472328296227680304#64).extractLsb' (8 * i) 8).toNat = 48 := by
    exact (by decide : ∀ j : Fin 8,
      ((3472328296227680304#64).extractLsb' (8 * j.val) 8).toNat = 48) ⟨i, hi⟩
  have he := byte_add_nat digits 3472328296227680304#64 i hi
  rw [ite_eq_right (by omega), hz] at he
  have hw : digits + 3472328296227680304#64 = word := by simp [digits]
  rw [hw] at he
  have hdigit := hd i (by omega)
  change (digits.extractLsb' (8 * i) 8).toNat ≤ 9 at hdigit
  dsimp only [digits] at he hdigit
  simp only [BitVec.le_def, ← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at hdigit he ⊢
  norm_num at hdigit he ⊢
  omega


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
