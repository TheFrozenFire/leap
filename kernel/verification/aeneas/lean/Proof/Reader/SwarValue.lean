import Proof.Reader.Swar

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Reader

noncomputable section

set_option maxHeartbeats 5000000

/-- The little-endian digit bytes interpreted in source decimal order. -/
def swarDecimalWord : Nat → BitVec 64 → BitVec 64
  | 0, _ => 0
  | n + 1, word => swarDecimalWord n word * 10 + ((word >>> (8 * n)) &&& 255)

/-- The packed pairs and weighted words in the generated SWAR decimal reducer. -/
def swarDigitsValue (word : BitVec 64) (run : Nat) : BitVec 64 :=
  let aligned := word <<< (64 - 8 * run)
  let pairs := aligned * 10 + (aligned >>> 8)
  let low := (pairs &&& 1095216660735) * (100 + (1000000 <<< 32))
  let high := ((pairs >>> 16) &&& 1095216660735) * (1 + (10000 <<< 32))
  (low + high) >>> 32

/-- The low masked byte is the zero extension of its byte extraction. -/
theorem swar_word_byte (word : BitVec 64) (i : Nat) :
    ((word >>> i) &&& 255#64) = (word.extractLsb' i 8).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64), BitVec.extractLsb'_toNat]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

/-- A byte-aligned left shift inserts zero bytes below the shifted source bytes. -/
theorem swar_shift_byte (word : BitVec 64) (s i : Nat) (hi : i < 8) :
    (word <<< (8 * s)).extractLsb' (8 * i) 8 =
      if i < s then 0#8 else word.extractLsb' (8 * (i - s)) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  by_cases h : i < s
  · simp only [h, ↓reduceIte, BitVec.getLsbD_extractLsb', hk, decide_true,
      Bool.true_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    simp only [show 8 * i + k < 8 * s by omega, decide_true, Bool.not_true,
      Bool.and_false, Bool.false_and]
  · simp only [h, ↓reduceIte, BitVec.getLsbD_extractLsb', hk, decide_true,
      Bool.true_and, BitVec.getLsbD_shiftLeft]
    simp only [show 8 * i + k < 64 by omega, show ¬8 * i + k < 8 * s by omega,
      show 8 * i + k - 8 * s = 8 * (i - s) + k by omega, decide_true, decide_false,
      Bool.not_false, Bool.true_and]

private theorem radix_step (n p : Nat) :
    n / p = n / (p * 256) * 256 + n / p % 256 := by
  rw [← Nat.div_div_eq_div_mul]
  omega
private theorem word_nat_bytes (word : BitVec 64) :
    word.toNat =
      (word.extractLsb' 0 8).toNat + 256 * (word.extractLsb' 8 8).toNat +
      65536 * (word.extractLsb' 16 8).toNat + 16777216 * (word.extractLsb' 24 8).toNat +
      4294967296 * (word.extractLsb' 32 8).toNat + 1099511627776 * (word.extractLsb' 40 8).toNat +
      281474976710656 * (word.extractLsb' 48 8).toNat + 72057594037927936 * (word.extractLsb' 56 8).toNat := by
  have h0 := radix_step word.toNat 1
  have h1 := radix_step word.toNat 256
  have h2 := radix_step word.toNat 65536
  have h3 := radix_step word.toNat 16777216
  have h4 := radix_step word.toNat 4294967296
  have h5 := radix_step word.toNat 1099511627776
  have h6 := radix_step word.toNat 281474976710656
  have h7 := radix_step word.toNat 72057594037927936
  have hw := word.isLt
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  norm_num at *
  omega
private theorem mask_bytes (word : BitVec 64) :
    (word &&& 1095216660735#64).toNat =
      (word.extractLsb' 0 8).toNat + 4294967296 * (word.extractLsb' 32 8).toNat := by
  have he : word &&& 1095216660735#64 =
      ((word.extractLsb' 32 8).setWidth 64 <<< 32) ||| (word.extractLsb' 0 8).setWidth 64 := by
    as_aux_lemma =>
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      have hm : (1095216660735#64).getLsbD k = decide (k < 8 ∨ 32 ≤ k ∧ k < 40) := by
        exact (by decide : ∀ j : Fin 64, (1095216660735#64).getLsbD j.val =
          decide (j.val < 8 ∨ 32 ≤ j.val ∧ j.val < 40)) ⟨k, hk⟩
      simp only [BitVec.getLsbD_and, hm, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb']
      by_cases h8 : k < 8 <;> by_cases h32 : k < 32 <;> by_cases h40 : k < 40
      all_goals
        simp (disch := omega) [h8, h32, h40, hk,
          show (32 ≤ k) ↔ ¬ k < 32 by omega,
          show k - 32 < 64 by omega,
          show k - 32 < 8 ↔ k < 40 by omega]

  rw [he]
  have hhi := (word.extractLsb' 32 8).isLt
  have hlo := (word.extractLsb' 0 8).isLt
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft,
    BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64), Nat.shiftLeft_eq]
  norm_num at hhi hlo ⊢
  rw [Nat.mod_eq_of_lt (by omega), Nat.mul_comm _ 4294967296,
    ← Nat.two_pow_add_eq_or_of_lt (i := 32) (by omega)]
  omega

private theorem packed_decimal (p0 p2 p4 p6 : Nat)
    (h0 : p0 < 100) (h2 : p2 < 100) (h4 : p4 < 100) (h6 : p6 < 100) :
    (((p0 + 4294967296 * p4) * 4294967296000100 +
      (p2 + 4294967296 * p6) * 42949672960001) % 18446744073709551616) / 4294967296 =
      p0 * 1000000 + p2 * 10000 + p4 * 100 + p6 := by
  have he : (p0 + 4294967296 * p4) * 4294967296000100 +
      (p2 + 4294967296 * p6) * 42949672960001 =
      (4294967296 * (p0 * 1000000 + p2 * 10000 + p4 * 100 + p6) + p0 * 100 + p2) +
        18446744073709551616 * (p4 * 1000000 + p6 * 10000) := by as_aux_lemma => omega
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem decimal_word_nat (word : BitVec 64) :
    (swarDecimalWord 8 word).toNat =
      (10000000 * (word.extractLsb' 0 8).toNat + 1000000 * (word.extractLsb' 8 8).toNat +
       100000 * (word.extractLsb' 16 8).toNat + 10000 * (word.extractLsb' 24 8).toNat +
       1000 * (word.extractLsb' 32 8).toNat + 100 * (word.extractLsb' 40 8).toNat +
       10 * (word.extractLsb' 48 8).toNat + (word.extractLsb' 56 8).toNat) % 18446744073709551616 := by
  simp only [swarDecimalWord]
  simp only [BitVec.ofNat_eq_ofNat]
  simp only [swar_word_byte]
  simp only [BitVec.toNat_add, BitVec.toNat_mul,
    BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64), BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod, Nat.reduceMul,
    Nat.mod_add_mod, Nat.mod_mul_mod]
  congr 1
  omega

private theorem constants_normalize (word : BitVec 64) :
    swarDigitsValue word 8 =
      (((word * 10 + (word >>> 8)) &&& 1095216660735) * 4294967296000100 +
        (((word * 10 + (word >>> 8)) >>> 16) &&& 1095216660735) * 42949672960001) >>> 32 := by
  simp only [swarDigitsValue, show 64 - 8 * 8 = 0 from rfl, BitVec.shiftLeft_zero,
    Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMul]
  rfl

private theorem weighted_nat (a b c d : BitVec 64) :
    ((a * c + b * d) >>> 32).toNat =
      ((a.toNat * c.toNat + b.toNat * d.toNat) % 18446744073709551616) / 4294967296 := by
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_mul,
    Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.add_mod_mod, Nat.mod_add_mod]

private theorem low_weight : (4294967296000100#64).toNat = 4294967296000100 := by decide
private theorem high_weight : (42949672960001#64).toNat = 42949672960001 := by decide

private theorem reducer_nat (word pairs : BitVec 64)
    (hpdef : word * 10 + (word >>> 8) = pairs)
    (hp0 : (pairs.extractLsb' 0 8).toNat < 100)
    (hp2 : (pairs.extractLsb' 16 8).toNat < 100)
    (hp4 : (pairs.extractLsb' 32 8).toNat < 100)
    (hp6 : (pairs.extractLsb' 48 8).toNat < 100) :
    (swarDigitsValue word 8).toNat =
      (pairs.extractLsb' 0 8).toNat * 1000000 +
      (pairs.extractLsb' 16 8).toNat * 10000 +
      (pairs.extractLsb' 32 8).toNat * 100 +
      (pairs.extractLsb' 48 8).toNat := by
  have hl := mask_bytes pairs
  have hh := mask_bytes (pairs >>> 16)
  have hshift0 : ((pairs >>> 16).extractLsb' 0 8).toNat = (pairs.extractLsb' 16 8).toNat := by
    as_aux_lemma =>
      simp [BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hshift32 : ((pairs >>> 16).extractLsb' 32 8).toNat = (pairs.extractLsb' 48 8).toNat := by
    as_aux_lemma =>
      simp [BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  rw [hshift0, hshift32] at hh
  rw [constants_normalize, hpdef, weighted_nat]
  simp only [BitVec.natCast_eq_ofNat, BitVec.ofNat_eq_ofNat]
  rw [low_weight, high_weight, hl, hh]
  exact packed_decimal _ _ _ _ hp0 hp2 hp4 hp6

/-- Eight decimal digit bytes are reduced to exactly their positional decimal value. -/
theorem swar_eight_digits (word : BitVec 64)
    (h0 : word.extractLsb' 0 8 ≤ 9#8) (h1 : word.extractLsb' 8 8 ≤ 9#8)
    (h2 : word.extractLsb' 16 8 ≤ 9#8) (h3 : word.extractLsb' 24 8 ≤ 9#8)
    (h4 : word.extractLsb' 32 8 ≤ 9#8) (h5 : word.extractLsb' 40 8 ≤ 9#8)
    (h6 : word.extractLsb' 48 8 ≤ 9#8) (h7 : word.extractLsb' 56 8 ≤ 9#8) :
    swarDigitsValue word 8 = swarDecimalWord 8 word := by
  have hw := word_nat_bytes word
  change (word.extractLsb' 0 8).toNat ≤ 9 at h0
  change (word.extractLsb' 8 8).toNat ≤ 9 at h1
  change (word.extractLsb' 16 8).toNat ≤ 9 at h2
  change (word.extractLsb' 24 8).toNat ≤ 9 at h3
  change (word.extractLsb' 32 8).toNat ≤ 9 at h4
  change (word.extractLsb' 40 8).toNat ≤ 9 at h5
  change (word.extractLsb' 48 8).toNat ≤ 9 at h6
  change (word.extractLsb' 56 8).toNat ≤ 9 at h7
  have hdiv : word.toNat / 256 =
      (word.extractLsb' 8 8).toNat + 256 * (word.extractLsb' 16 8).toNat +
      65536 * (word.extractLsb' 24 8).toNat + 16777216 * (word.extractLsb' 32 8).toNat +
      4294967296 * (word.extractLsb' 40 8).toNat + 1099511627776 * (word.extractLsb' 48 8).toNat +
      281474976710656 * (word.extractLsb' 56 8).toNat := by as_aux_lemma => omega
  generalize hpdef : word * 10 + (word >>> 8) = pairs
  have hpn : pairs.toNat = word.toNat * 10 + word.toNat / 256 := by
    as_aux_lemma =>
      conv_lhs =>
        rw [← hpdef]
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ushiftRight,
          Nat.shiftRight_eq_div_pow]
        norm_num
      exact Nat.mod_eq_of_lt (by omega)
  have hpairs : pairs.toNat =
      (10 * (word.extractLsb' 0 8).toNat + (word.extractLsb' 8 8).toNat) +
      256 * (10 * (word.extractLsb' 8 8).toNat + (word.extractLsb' 16 8).toNat) +
      65536 * (10 * (word.extractLsb' 16 8).toNat + (word.extractLsb' 24 8).toNat) +
      16777216 * (10 * (word.extractLsb' 24 8).toNat + (word.extractLsb' 32 8).toNat) +
      4294967296 * (10 * (word.extractLsb' 32 8).toNat + (word.extractLsb' 40 8).toNat) +
      1099511627776 * (10 * (word.extractLsb' 40 8).toNat + (word.extractLsb' 48 8).toNat) +
      281474976710656 * (10 * (word.extractLsb' 48 8).toNat + (word.extractLsb' 56 8).toNat) +
      72057594037927936 * (10 * (word.extractLsb' 56 8).toNat) := by as_aux_lemma => omega
  clear hw hdiv hpn
  have hp0 : (pairs.extractLsb' 0 8).toNat =
      10 * (word.extractLsb' 0 8).toNat + (word.extractLsb' 8 8).toNat := by
    as_aux_lemma =>
      have hq : pairs.toNat / 1 =
          (10 * (word.extractLsb' 0 8).toNat + (word.extractLsb' 8 8).toNat) +
          256 * (10 * (word.extractLsb' 8 8).toNat + (word.extractLsb' 16 8).toNat) +
          65536 * (10 * (word.extractLsb' 16 8).toNat + (word.extractLsb' 24 8).toNat) +
          16777216 * (10 * (word.extractLsb' 24 8).toNat + (word.extractLsb' 32 8).toNat) +
          4294967296 * (10 * (word.extractLsb' 32 8).toNat + (word.extractLsb' 40 8).toNat) +
          1099511627776 * (10 * (word.extractLsb' 40 8).toNat + (word.extractLsb' 48 8).toNat) +
          281474976710656 * (10 * (word.extractLsb' 48 8).toNat + (word.extractLsb' 56 8).toNat) +
          72057594037927936 * (10 * (word.extractLsb' 56 8).toNat) := by omega
      conv_lhs =>
        simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
        norm_num
      simp only [Nat.div_one] at hq
      rw [hq]
      omega
  have hp2 : (pairs.extractLsb' 16 8).toNat =
      10 * (word.extractLsb' 16 8).toNat + (word.extractLsb' 24 8).toNat := by
    as_aux_lemma =>
      have hq : pairs.toNat / 65536 =
          (10 * (word.extractLsb' 16 8).toNat + (word.extractLsb' 24 8).toNat) +
          256 * (10 * (word.extractLsb' 24 8).toNat + (word.extractLsb' 32 8).toNat) +
          65536 * (10 * (word.extractLsb' 32 8).toNat + (word.extractLsb' 40 8).toNat) +
          16777216 * (10 * (word.extractLsb' 40 8).toNat + (word.extractLsb' 48 8).toNat) +
          4294967296 * (10 * (word.extractLsb' 48 8).toNat + (word.extractLsb' 56 8).toNat) +
          1099511627776 * (10 * (word.extractLsb' 56 8).toNat) := by omega
      conv_lhs =>
        simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
        norm_num
      rw [hq]
      omega
  have hp4 : (pairs.extractLsb' 32 8).toNat =
      10 * (word.extractLsb' 32 8).toNat + (word.extractLsb' 40 8).toNat := by
    as_aux_lemma =>
      have hq : pairs.toNat / 4294967296 =
          (10 * (word.extractLsb' 32 8).toNat + (word.extractLsb' 40 8).toNat) +
          256 * (10 * (word.extractLsb' 40 8).toNat + (word.extractLsb' 48 8).toNat) +
          65536 * (10 * (word.extractLsb' 48 8).toNat + (word.extractLsb' 56 8).toNat) +
          16777216 * (10 * (word.extractLsb' 56 8).toNat) := by omega
      conv_lhs =>
        simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
        norm_num
      rw [hq]
      omega
  have hp6 : (pairs.extractLsb' 48 8).toNat =
      10 * (word.extractLsb' 48 8).toNat + (word.extractLsb' 56 8).toNat := by
    as_aux_lemma =>
      have hq : pairs.toNat / 281474976710656 =
          (10 * (word.extractLsb' 48 8).toNat + (word.extractLsb' 56 8).toNat) +
          256 * (10 * (word.extractLsb' 56 8).toNat) := by omega
      conv_lhs =>
        simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
        norm_num
      rw [hq]
      omega
  clear hpairs
  apply BitVec.eq_of_toNat_eq
  rw [reducer_nat word pairs hpdef (by omega) (by omega) (by omega) (by omega)]
  rw [hp0, hp2, hp4, hp6, decimal_word_nat]
  clear hp0 hp2 hp4 hp6 hpdef pairs
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

end
end Kernel.Proof.Reader
