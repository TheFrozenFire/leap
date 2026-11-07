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

/-- Eight decimal digit bytes are reduced to exactly their positional decimal value. -/
theorem swar_eight_digits (word : BitVec 64)
    (h0 : word.extractLsb' 0 8 ≤ 9#8) (h1 : word.extractLsb' 8 8 ≤ 9#8)
    (h2 : word.extractLsb' 16 8 ≤ 9#8) (h3 : word.extractLsb' 24 8 ≤ 9#8)
    (h4 : word.extractLsb' 32 8 ≤ 9#8) (h5 : word.extractLsb' 40 8 ≤ 9#8)
    (h6 : word.extractLsb' 48 8 ≤ 9#8) (h7 : word.extractLsb' 56 8 ≤ 9#8) :
    swarDigitsValue word 8 = swarDecimalWord 8 word := by
  simp only [swarDigitsValue, swarDecimalWord]
  bv_decide (config := {timeout := 1200})

end
end Kernel.Proof.Reader
