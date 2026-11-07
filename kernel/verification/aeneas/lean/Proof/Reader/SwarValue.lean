import Proof.Reader.Swar
import Std.Tactic.BVDecide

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

private def swarByte (word : BitVec 64) (i : Nat) : BitVec 64 :=
  (word >>> (8 * i)) &&& 255

private def swarPair (word : BitVec 64) (i : Nat) : BitVec 64 :=
  ((word * 10 + (word >>> 8)) >>> (16 * i)) &&& 255

private theorem swar_pair (word : BitVec 64)
    (h0 : word.extractLsb' 0 8 ≤ 9#8) (h1 : word.extractLsb' 8 8 ≤ 9#8)
    (h2 : word.extractLsb' 16 8 ≤ 9#8) (h3 : word.extractLsb' 24 8 ≤ 9#8)
    (h4 : word.extractLsb' 32 8 ≤ 9#8) (h5 : word.extractLsb' 40 8 ≤ 9#8)
    (h6 : word.extractLsb' 48 8 ≤ 9#8) (h7 : word.extractLsb' 56 8 ≤ 9#8)
    (i : Nat) (hi : i < 4) :
    swarPair word i = swarByte word (2*i) * 10 + swarByte word (2*i+1) ∧
      swarPair word i ≤ 99#64 := by
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hs with rfl | rfl | rfl | rfl
  all_goals
    simp only [swarPair, swarByte]
    bv_decide (config := {timeout := 30})

private theorem swar_pairs_value (a b c d : BitVec 64)
    (ha : a ≤ 99#64) (hb : b ≤ 99#64) (hc : c ≤ 99#64) (hd : d ≤ 99#64) :
    (((a + (c <<< 32)) * (100 + (1000000 <<< 32)) +
      (b + (d <<< 32)) * (1 + (10000 <<< 32))) >>> 32) =
      a * 1000000 + b * 10000 + c * 100 + d := by
  bv_decide (config := {timeout := 30})

/-- Eight decimal digit bytes are reduced to exactly their positional decimal value. -/
theorem swar_eight_digits (word : BitVec 64)
    (h0 : word.extractLsb' 0 8 ≤ 9#8) (h1 : word.extractLsb' 8 8 ≤ 9#8)
    (h2 : word.extractLsb' 16 8 ≤ 9#8) (h3 : word.extractLsb' 24 8 ≤ 9#8)
    (h4 : word.extractLsb' 32 8 ≤ 9#8) (h5 : word.extractLsb' 40 8 ≤ 9#8)
    (h6 : word.extractLsb' 48 8 ≤ 9#8) (h7 : word.extractLsb' 56 8 ≤ 9#8) :
    swarDigitsValue word 8 = swarDecimalWord 8 word := by
  obtain ⟨hp0, hb0⟩ := swar_pair word h0 h1 h2 h3 h4 h5 h6 h7 0 (by decide)
  obtain ⟨hp1, hb1⟩ := swar_pair word h0 h1 h2 h3 h4 h5 h6 h7 1 (by decide)
  obtain ⟨hp2, hb2⟩ := swar_pair word h0 h1 h2 h3 h4 h5 h6 h7 2 (by decide)
  obtain ⟨hp3, hb3⟩ := swar_pair word h0 h1 h2 h3 h4 h5 h6 h7 3 (by decide)
  have hlo : (word * 10 + (word >>> 8)) &&& 1095216660735 =
      swarPair word 0 + (swarPair word 2 <<< 32) := by
    simp only [swarPair]
    bv_decide
  have hhi : (((word * 10 + (word >>> 8)) >>> 16) &&& 1095216660735) =
      swarPair word 1 + (swarPair word 3 <<< 32) := by
    simp only [swarPair]
    bv_decide
  simp only [swarDigitsValue, show 64 - 8 * 8 = 0 from rfl, BitVec.shiftLeft_zero]
  rw [hlo, hhi, swar_pairs_value _ _ _ _ hb0 hb1 hb2 hb3, hp0, hp1, hp2, hp3]
  simp only [swarDecimalWord, swarByte, BitVec.add_mul, BitVec.mul_assoc]
  norm_num
  ac_rfl

end
end Kernel.Proof.Reader
