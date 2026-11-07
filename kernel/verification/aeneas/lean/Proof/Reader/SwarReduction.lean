import Proof.Reader.SwarDigits
import Proof.Reader.SwarValue

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Reader

noncomputable section

set_option maxHeartbeats 5000000

/-- Moving a decimal prefix to the high bytes inserts only zero digits before it. -/
theorem swar_aligned_digit (word : BitVec 64) (run i : Nat)
    (hr : 1 ≤ run ∧ run ≤ 8) (hi : i < 8)
    (hd : ∀ j, j < run → word.extractLsb' (8 * j) 8 ≤ 9#8) :
    (word <<< (64 - 8 * run)).extractLsb' (8 * i) 8 ≤ 9#8 := by
  rw [show 64 - 8 * run = 8 * (8 - run) by omega, swar_shift_byte word _ i hi]
  split
  · decide
  · exact hd _ (by omega)

/-- Alignment preserves the positional value of the original decimal prefix. -/
theorem swar_aligned_decimal (word : BitVec 64) (run : Nat)
    (hr : 1 ≤ run ∧ run ≤ 8) :
    swarDecimalWord 8 (word <<< (64 - 8 * run)) = swarDecimalWord run word := by
  have h0 := swar_shift_byte word (8 - run) 0 (by decide)
  have h1 := swar_shift_byte word (8 - run) 1 (by decide)
  have h2 := swar_shift_byte word (8 - run) 2 (by decide)
  have h3 := swar_shift_byte word (8 - run) 3 (by decide)
  have h4 := swar_shift_byte word (8 - run) 4 (by decide)
  have h5 := swar_shift_byte word (8 - run) 5 (by decide)
  have h6 := swar_shift_byte word (8 - run) 6 (by decide)
  have h7 := swar_shift_byte word (8 - run) 7 (by decide)
  have hs : run = 1 ∨ run = 2 ∨ run = 3 ∨ run = 4 ∨ run = 5 ∨ run = 6 ∨ run = 7 ∨ run = 8 := by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Nat.reduceSub, Nat.reduceMul, Nat.reduceLT, ↓reduceIte] at h0 h1 h2 h3 h4 h5 h6 h7
    simp only [swarDecimalWord, BitVec.ofNat_eq_ofNat, Nat.reduceMul, Nat.reduceSub]
    simp only [swar_word_byte]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7]
  all_goals simp

/-- The packed reducer computes the exact decimal value for every supported nonempty prefix. -/
theorem swar_prefix_value (word : BitVec 64) (run : Nat)
    (hr : 1 ≤ run ∧ run ≤ 8)
    (hd : ∀ j, j < run → word.extractLsb' (8 * j) 8 ≤ 9#8) :
    swarDigitsValue word run = swarDecimalWord run word := by
  have h8 := swar_eight_digits (word <<< (64 - 8 * run))
    (swar_aligned_digit word run 0 hr (by decide) hd)
    (swar_aligned_digit word run 1 hr (by decide) hd)
    (swar_aligned_digit word run 2 hr (by decide) hd)
    (swar_aligned_digit word run 3 hr (by decide) hd)
    (swar_aligned_digit word run 4 hr (by decide) hd)
    (swar_aligned_digit word run 5 hr (by decide) hd)
    (swar_aligned_digit word run 6 hr (by decide) hd)
    (swar_aligned_digit word run 7 hr (by decide) hd)
  have he : swarDigitsValue word run = swarDigitsValue (word <<< (64 - 8 * run)) 8 := by
    simp [swarDigitsValue]
  exact he.trans (h8.trans (swar_aligned_decimal word run hr))

/-- The generated checked arithmetic has exactly the packed reducer's bitvector result. -/
theorem digits_value_spec (word : U64) (run : Usize)
    (hr : 1 ≤ run.val ∧ run.val ≤ 8) :
    ingest.digits_value word run ⦃ value => value.bv = swarDigitsValue word.bv run.val ⦄ := by
  unfold ingest.digits_value
  step*
  all_goals
    have hi6 : i6 = 4294967296000100#u64 := by scalar_tac
    have hi10 : i10 = 42949672960001#u64 := by scalar_tac
    simp_all [swarDigitsValue]

/-- A masked shifted byte has exactly the corresponding extraction's natural value. -/
theorem swar_byte_value (word : BitVec 64) (i : Nat) :
    ((word >>> (8 * i)) &&& 255#64).toNat =
      (word.extractLsb' (8 * i) 8).toNat := by
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    BitVec.extractLsb'_toNat]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

/-- Decimal positional evaluation of the low bytes without modular arithmetic. -/
def swarDecimalNat : Nat → BitVec 64 → Nat
  | 0, _ => 0
  | n + 1, word => swarDecimalNat n word * 10 + (word.extractLsb' (8 * n) 8).toNat

/-- At most eight decimal bytes have their unbounded positional value and cannot wrap the word. -/
theorem swar_decimal_nat (word : BitVec 64) (run : Nat) (hr : run ≤ 8)
    (hd : ∀ j, j < run → word.extractLsb' (8 * j) 8 ≤ 9#8) :
    (swarDecimalWord run word).toNat = swarDecimalNat run word ∧
      swarDecimalNat run word < 10 ^ run := by
  induction run with
  | zero => simp [swarDecimalWord, swarDecimalNat]
  | succ n ih =>
    obtain ⟨he, hb⟩ := ih (by omega) (fun j hj => hd j (by omega))
    have hn : (word.extractLsb' (8 * n) 8).toNat ≤ 9 := hd n (by omega)
    have hpow : 10 ^ n ≤ 10 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hpow
    have hnext : swarDecimalNat (n + 1) word < 10 ^ (n + 1) := by
      simp only [swarDecimalNat, Nat.pow_succ]
      omega
    refine ⟨?_, hnext⟩
    have hbyte := swar_byte_value word n
    simp only [swarDecimalWord, swarDecimalNat, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, he]
    norm_num at hbyte ⊢
    omega

/-- Successful generated decimal reduction agrees with unbounded positional evaluation. -/
theorem digits_value_nat {word : U64} {run : Usize} {value : U64}
    (hr : 1 ≤ run.val ∧ run.val ≤ 8)
    (hd : ∀ j, j < run.val → word.bv.extractLsb' (8 * j) 8 ≤ 9#8)
    (h : ingest.digits_value word run = ok value) :
    value.val = swarDecimalNat run.val word.bv ∧ swarDecimalNat run.val word.bv < 10 ^ run.val := by
  have hs := digits_value_spec word run hr
  rw [h, WP.spec_ok] at hs
  rw [swar_prefix_value word.bv run.val hr hd] at hs
  have hn := swar_decimal_nat word.bv run.val hr.2 hd
  exact ⟨(congrArg BitVec.toNat hs).trans hn.1, hn.2⟩

end
end Kernel.Proof.Reader
