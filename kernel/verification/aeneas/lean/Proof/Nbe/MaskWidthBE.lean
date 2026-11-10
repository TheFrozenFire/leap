import Proof.Nbe.PushValuesScanBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint
namespace Kernel.Proof.Nbe

/-- The significant width returned by the machine leading-zero operation contains every selected bit. -/
theorem U64.leading_zeros_width (m : U64) {z : U32}
    (hz : core.num.U64.leading_zeros m = z) :
    z.val ≤ 64 ∧ m.val < 2 ^ (64-z.val) := by
  subst z
  unfold core.num.U64.leading_zeros
  have hraw : BitVec.leadingZeros m.bv ≤ 64 ∧
      m.bv.toNat < 2 ^ (64-BitVec.leadingZeros m.bv) := by
    unfold BitVec.leadingZeros
    split
    · rename_i h
      simp [h]
    · rename_i h
      have hp : m.bv.toNat ≠ 0 := fun hz => h (BitVec.eq_of_toNat_eq hz)
      have hm : m.bv.toNat < 2 ^ 64 := m.bv.isLt
      have hl := Nat.log_lt_of_lt_pow hp hm
      have hb := Nat.lt_pow_succ_log_self (by omega : 1 < 2) m.bv.toNat
      refine ⟨by omega, ?_⟩
      rw [show 64 - (64 - Nat.log 2 m.bv.toNat - 1) = (Nat.log 2 m.bv.toNat).succ by omega]
      exact hb
  have hwidth : BitVec.leadingZeros m.bv < 2^32 := by omega
  change (BitVec.ofNat 32 (BitVec.leadingZeros m.bv)).toNat ≤ 64 ∧
    m.bv.toNat < 2 ^ (64-(BitVec.ofNat 32 (BitVec.leadingZeros m.bv)).toNat)
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwidth] using hraw

end Kernel.Proof.Nbe
