import Proof.Nbe.ReductionNativeMemo

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxHeartbeats 100000

/-- BigUint's default greater-or-equal test compares its natural readings. -/
theorem biguint_ge (a b : num_bigint.biguint.BigUint) :
    core.cmp.PartialOrd.ge.trait_default num_bigint.biguint.BigUint.Insts.CoreCmpPartialOrdBigUint a b =
      ok (decide (b.val ≤ a.val)) := by
  simp [core.cmp.PartialOrd.ge.trait_default, core.cmp.PartialOrd.ge.default,
    core.cmp.PartialOrd.ge_body,
    Nat.compare_eq_gt]
  by_cases hlt : a.val < b.val <;> by_cases hgt : b.val < a.val <;>
    by_cases he : a.val = b.val <;> by_cases hle : a.val ≤ b.val <;>
    by_cases hge : b.val ≤ a.val <;> simp_all <;> omega

/-- BigUint's default less-or-equal test compares its natural readings. -/
theorem biguint_le (a b : num_bigint.biguint.BigUint) :
    core.cmp.PartialOrd.le.trait_default num_bigint.biguint.BigUint.Insts.CoreCmpPartialOrdBigUint a b =
      ok (decide (a.val ≤ b.val)) := by
  simp [core.cmp.PartialOrd.le.trait_default, core.cmp.PartialOrd.le.default,
    core.cmp.PartialOrd.le_body,
    Nat.compare_eq_lt]
  by_cases hlt : a.val < b.val <;> by_cases hgt : b.val < a.val <;>
    by_cases he : a.val = b.val <;> by_cases hle : a.val ≤ b.val <;>
    by_cases hge : b.val ≤ a.val <;> simp_all <;> omega

private theorem pow_limit : (1#u32 <<< 24#i32 : Result Std.U32) = ok (16777216#u32) := rfl

private theorem shift_left_limit : (1#u32 <<< 26#i32 : Result Std.U32) = ok (67108864#u32) := rfl

/-- The native exponent filter enforces its resource bound. -/
theorem native_pow_filter (exp : Std.U32) :
    core.option.Option.filter
      nbe.Engine.native_arithmetic.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U32Bool
      (some exp) () = ok (if exp.val ≤ 2 ^ 24 then some exp else none) := by
  simp only [core.option.Option.filter,
    nbe.Engine.native_arithmetic.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U32Bool.call_once,
    pow_limit, bind_ok]
  simp only [decide_eq_true_eq, UScalar.le_equiv]
  rfl

/-- The native left-shift filter enforces its resource bound. -/
theorem native_shift_left_filter (exp : Std.U32) :
    core.option.Option.filter
      nbe.Engine.native_arithmetic.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1U32Bool
      (some exp) () = ok (if exp.val ≤ 2 ^ 26 then some exp else none) := by
  simp only [core.option.Option.filter,
    nbe.Engine.native_arithmetic.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1U32Bool.call_once,
    shift_left_limit, bind_ok]
  simp only [decide_eq_true_eq, UScalar.le_equiv]
  rfl

/-- The native equality operation selects equality of numeral readings. -/
theorem native_beq_test : nbe.NatOp.Insts.CoreCmpPartialEqNatOp.eq .Beq .Beq = ok true := by
  simp [nbe.NatOp.Insts.CoreCmpPartialEqNatOp.eq, nbe.NatOp.read_discriminant]

/-- The native order operation selects order comparison of numeral readings. -/
theorem native_ble_test : nbe.NatOp.Insts.CoreCmpPartialEqNatOp.eq .Ble .Beq = ok false := by
  simp [nbe.NatOp.Insts.CoreCmpPartialEqNatOp.eq, nbe.NatOp.read_discriminant]

/-- Exact reading of the verified arbitrary-size right shift. -/
def NeedsBR.ShiftRightSpec : Prop :=
  ∀ a b r, verified_shift.shift_right a b = ok r → r.val = a.val >>> b.val

end Kernel.Proof.Nbe
