import Proof.Nbe.PushValuesBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint
namespace Kernel.Proof.Nbe
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- The chain scan's decision to copy its current captured cell. -/
def pickMaskCell (s : nbe.Store) (bits power : U64) (v : nbe.V) :
    Result (alloc.vec.Vec nbe.V × U64) :=
  if (bits &&& power) != 0#u64 then do
    let values ← alloc.vec.Vec.push s.frame_values v
    let complement ← lift (~~~power)
    let rest ← lift (bits &&& complement)
    ok (values, rest)
  else ok (s.frame_values, bits)

/-- Picking the first remaining index splits off precisely its singleton prefix. -/
theorem pickMaskCell_spec {s : nbe.Store} {bits power : U64} {v : nbe.V} {base : Nat}
    {values : alloc.vec.Vec nbe.V} {rest : U64}
    (hp : power.val = 2 ^ base) (hbase : base < 64) (hbits : 0 < bits.val)
    (hlo : ∀ i ∈ maskIndices 64 bits.val, base ≤ i)
    (call : pickMaskCell s bits power v = ok (values, rest)) :
    values.val = s.frame_values.val ++ (if bits.val.testBit base then [v] else []) ∧
      maskIndices 64 bits.val = (if bits.val.testBit base then [base] else []) ++
        maskIndices 64 rest.val ∧
      ∀ i ∈ maskIndices 64 rest.val, base+1 ≤ i := by
  have hmax : bits.val < 2 ^ 64 := by simpa only [UScalarTy.U64_numBits_eq] using bits.hmax
  have hmasked : (bits &&& power).val = if bits.val.testBit base then 2 ^ base else 0 := by
    rw [UScalar.val_and, hp, Nat.and_two_pow]
    cases bits.val.testBit base <;> simp
  unfold pickMaskCell at call
  split at call
  · rename_i hne
    have hbit : bits.val.testBit base = true := by
      cases hb : bits.val.testBit base with
      | true => rfl
      | false =>
        have hz : bits &&& power = 0#u64 := UScalar.eq_of_val_eq (by simpa [hb] using hmasked)
        simp [hz] at hne
    have htz : base = StdModel.trailingZeros 64 bits.val := by
      have hle := trailingZeros_le hbase hbit
      have hkeys := maskIndices_clear hmax hbits
      have hmem : StdModel.trailingZeros 64 bits.val ∈ maskIndices 64 bits.val := by
        rw [hkeys]; exact .head _
      have hge := hlo _ hmem
      omega
    obtain ⟨pushed, hpush, call⟩ := bind_eq_ok call
    obtain ⟨complement, hcomplement, call⟩ := bind_eq_ok call
    simp only [lift] at hcomplement
    cases Result.ok_injective hcomplement
    obtain ⟨remaining, hremaining, call⟩ := bind_eq_ok call
    simp only [lift] at hremaining
    cases Result.ok_injective hremaining
    cases Result.ok_injective call
    have hrest := U64.clear_at_low hp htz hbits
    have hkeys : maskIndices 64 bits.val = base :: maskIndices 64 (bits &&& ~~~power).val := by
      rw [hrest, htz]
      exact maskIndices_clear hmax hbits
    refine ⟨by simpa [hbit] using vec_push hpush, by simpa [hbit] using hkeys, ?_⟩
    intro i hi
    have hmem := List.mem_filter.mp hi
    have hiorig : i ∈ maskIndices 64 bits.val := by
      rw [hkeys]
      exact List.mem_cons_of_mem _ hi
    have hilow := hlo i hiorig
    have hineq : i ≠ base := by
      intro heq
      subst i
      have hz : (bits &&& ~~~power).val.testBit base = false := by
        rw [hrest, htz]
        exact clear_low_bit_at hmax hbits
      rw [hz] at hmem
      cases hmem.2
    omega
  · rename_i hzero
    have hz : bits &&& power = 0#u64 := by scalar_tac
    have hbit : bits.val.testBit base = false := by
      have hval := congrArg UScalar.val hz
      rw [hmasked] at hval
      cases hb : bits.val.testBit base with
      | false => rfl
      | true => simp [hb] at hval
    cases Result.ok_injective call
    refine ⟨by simp [hbit], by simp [hbit], ?_⟩
    intro i hi
    have hilow := hlo i hi
    have hine : i ≠ base := by
      intro heq
      subst i
      have htrue := (List.mem_filter.mp hi).2
      simp [hbit] at htrue
    omega

end Kernel.Proof.Nbe
