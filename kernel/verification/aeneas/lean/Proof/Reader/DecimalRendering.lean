import Proof.Reader.NameStrings
import Proof.Native.FixedLiterals

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Reader
noncomputable section

/-- The decimal digit writer appends precisely its indexed ASCII digit. -/
theorem push_digit_rendering {text out : String} {digit : Usize}
    (bound : digit.val < 10) (run : env.push_digit text digit = ok out) :
    out = text ++ String.singleton (Nat.digitChar digit.val) := by
  have cases : digit = 0#usize ∨ digit = 1#usize ∨ digit = 2#usize ∨ digit = 3#usize ∨
      digit = 4#usize ∨ digit = 5#usize ∨ digit = 6#usize ∨ digit = 7#usize ∨ digit = 8#usize ∨ digit = 9#usize := by scalar_tac
  have computation : env.push_digit text digit = ok (text ++ String.singleton (Nat.digitChar digit.val)) := by
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cbv
  exact (Result.ok_injective (computation.symm.trans run)).symm

/-- The bounded decimal writer appends the canonical decimal representation. -/
theorem push_decimal_rendering : ∀ text n out, env.push_decimal text n = ok out →
    out = text ++ Nat.repr n.val := by
  intro text
  partial_induct env.push_decimal
  intro decimal ih n out run
  try dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
  split at run
  · next large =>
    obtain ⟨quotient, hq, run⟩ := bind_eq_ok run
    obtain ⟨writtenPrefix, hp, run⟩ := bind_eq_ok run
    obtain ⟨remainder, hr, run⟩ := bind_eq_ok run
    simp only [lift, bind_ok, bind_tc_ok] at run
    have hvq : quotient.val = n.val / 10 := by
      obtain ⟨q, hq', hv⟩ := UScalar.div_spec n (y := 10#u64) (by decide)
      cases Result.ok_injective (hq.symm.trans hq')
      exact hv
    have hvr : remainder.val = n.val % 10 := by
      have hv := UScalar.rem_spec n (y := 10#u64) (by decide)
      rw [hr, WP.spec_ok] at hv
      exact hv
    have cast : (UScalar.cast .Usize remainder).val = remainder.val := by
      apply UScalar.cast_val_mod_pow_of_inBounds_eq
      cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits] <;> omega
    have written := push_digit_rendering (by rw [cast, hvr]; omega) run
    rw [written, ih _ _ hp, Nat.repr_of_ge (n := n.val) (by scalar_tac)]
    simp only [cast, hvq, hvr, String.append_assoc]
  · next small =>
    obtain ⟨remainder, hr, run⟩ := bind_eq_ok run
    simp only [lift, bind_ok, bind_tc_ok] at run
    have hvr : remainder.val = n.val % 10 := by
      have hv := UScalar.rem_spec n (y := 10#u64) (by decide)
      rw [hr, WP.spec_ok] at hv
      exact hv
    have bound : n.val < 10 := by scalar_tac
    have cast : (UScalar.cast .Usize remainder).val = remainder.val := by
      apply UScalar.cast_val_mod_pow_of_inBounds_eq
      cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits] <;> omega
    have written := push_digit_rendering (by rw [cast, hvr]; omega) run
    simpa only [cast, hvr, Nat.mod_eq_of_lt bound, Nat.repr_of_lt bound] using written

/-- The characters printed from a stack of least-significant-first digits. -/
def decimalTail (digits : List U8) : String :=
  String.ofList (digits.reverse.map (fun digit => Nat.digitChar digit.val))

/-- Reverse digit iteration prints exactly the remaining stack, from its end. -/
theorem push_reversed_digits_loop_rendering : ∀ iter text out,
    env.push_reversed_digits_loop iter text = ok out →
    (∀ digit ∈ iter.iter.val, digit.val < 10) →
    out = text ++ decimalTail iter.iter.val := by
  partial_induct env.push_reversed_digits_loop
  intro loop ih iter text out run valid
  dsimp only at run
  obtain ⟨⟨option, remaining⟩, step, run⟩ := bind_eq_ok run
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next at step
  obtain ⟨⟨option', stack⟩, backed, step⟩ := bind_eq_ok step
  cases Result.ok_injective step
  have spec := alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsDouble_endedDoubleEndedIterator.next_back_spec iter.iter
  change alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsDouble_endedDoubleEndedIterator.next_back iter.iter = ok (option, stack) at backed
  rw [backed, WP.spec_ok] at spec
  obtain ⟨head, tail⟩ := spec
  cases option with
  | none =>
    cases Result.ok_injective run
    have zero : iter.iter.val = [] := List.getLast?_eq_none_iff.mp head.symm
    simp [decimalTail, zero]
  | some digit =>
    simp only [lift, bind_ok, bind_tc_ok] at run
    obtain ⟨written, hd, run⟩ := bind_eq_ok run
    have decomposition : iter.iter.val = iter.iter.val.take (iter.iter.val.length - 1) ++ [digit] := by
      obtain ⟨front, equation⟩ := List.getLast?_eq_some_iff.mp head.symm
      rw [equation]
      simp
    have digitBound := valid digit (by rw [decomposition]; simp)
    have textEquation := push_digit_rendering (by simpa only [U8.cast_Usize_val_eq] using digitBound) hd
    have result := ih _ _ _ run (fun d member => valid d (List.mem_of_mem_take (tail ▸ member)))
    rw [result, textEquation, tail]
    conv_rhs => rw [decomposition]
    simp only [decimalTail, List.reverse_append, List.reverse_singleton, List.map_append,
      List.map_singleton, String.ofList_append, String.singleton_eq_ofList,
      String.append_assoc, U8.cast_Usize_val_eq]

/-- Printing a digit stack appends its canonical character sequence. -/
theorem push_reversed_digits_rendering {text out : String} {digits : alloc.vec.Vec U8}
    (valid : ∀ digit ∈ digits.val, digit.val < 10)
    (run : env.push_reversed_digits text digits = ok out) : out = text ++ decimalTail digits.val := by
  simp only [env.push_reversed_digits, alloc.vec.IntoIteratorVec.into_iter,
    core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default, bind_ok, bind_tc_ok] at run
  simp only [alloc.vec.into_iter.IntoIter] at run
  try dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
  try simp only [bind_ok, bind_tc_ok] at run
  exact push_reversed_digits_loop_rendering _ _ _ run valid

/-- Successful bounded BigUint conversion returns the source's unbounded natural value. -/
theorem bigint_to_scalar_value {n : num_bigint.biguint.BigUint} {ty : UScalarTy}
    {scalar : UScalar ty} (conversion : UScalar.tryMkOpt ty n.val = some scalar) :
    scalar.val = n.val := by
  have exactValue := UScalar.tryMkOpt_eq ty n.val
  rw [conversion] at exactValue
  exact exactValue.1

private theorem bigint_ge (n ten : num_bigint.biguint.BigUint) :
    core.cmp.PartialOrd.ge.trait_default num_bigint.biguint.BigUint.Insts.CoreCmpPartialOrdBigUint n ten =
      ok (decide (ten.val ≤ n.val)) := by
  simp only [num_bigint.biguint.BigUint.Insts.CoreCmpPartialOrdBigUint,
    core.cmp.PartialOrd.ge.trait_default, core.cmp.PartialOrd.ge.default,
    core.cmp.PartialOrd.ge_body, num_bigint.biguint.BigUint.Insts.CoreCmpPartialOrdBigUint.partial_cmp,
    bind_ok, bind_tc_ok, Option.some.injEq, Nat.compare_eq_gt, Nat.compare_eq_eq]
  have equivalent : (ten.val < n.val ∨ n.val = ten.val) ↔ ten.val ≤ n.val := by omega
  simp only [equivalent]

/-- The unbounded decimal loop extracts a stack of valid digits and preserves the represented decimal string. -/
theorem push_big_decimal_loop_rendering (ten : num_bigint.biguint.BigUint) (base : ten.val = 10) :
    ∀ n digits final stack, env.push_big_decimal_loop n digits ten = ok (final, stack) →
    (∀ digit ∈ digits.val, digit.val < 10) →
    final.val < 10 ∧ (∀ digit ∈ stack.val, digit.val < 10) ∧
      n.val.repr ++ decimalTail digits.val = final.val.repr ++ decimalTail stack.val := by
  partial_induct env.push_big_decimal_loop
  intro loop ih n digits final stack run valid
  dsimp only at run
  rw [bigint_ge, base] at run
  simp only [bind_ok, bind_tc_ok] at run
  split at run
  · next large =>
    simp only [decide_eq_true_eq] at large
    simp only [num_bigint.biguint.BigUint.Insts.CoreCloneClone.clone, bind_ok, bind_tc_ok,
      num_bigint.biguint.BigUint.Insts.CoreOpsArithRemBigUintBigUint.rem,
      num_bigint.biguint.BigUint.Insts.CoreOpsArithDivBigUintBigUint.div,
      base, Nat.reduceEqDiff, ↓reduceIte,
      num_bigint.biguint.BigUint.Insts.Num_traitsCastToPrimitive.to_u32] at run
    generalize conversion : UScalar.tryMkOpt .U32 (n.val % 10) = optional at run
    cases optional with
    | none => simp [core.option.Option.unwrap, Result.ofOption] at run
    | some small =>
      have smallValue : small.val = n.val % 10 := by
        have spec := UScalar.tryMkOpt_eq .U32 (n.val % 10)
        rw [conversion] at spec
        exact spec.1
      have cast : (UScalar.cast .U8 small).val = n.val % 10 := by
        rw [UScalar.cast_val_eq, smallValue]
        simp [UScalarTy.numBits, Nat.mod_eq_of_lt (by omega : n.val % 10 < 256)]
      simp only [core.option.Option.unwrap, Result.ofOption, bind_ok, bind_tc_ok, lift] at run
      obtain ⟨pushed, hp, run⟩ := bind_eq_ok run
      have appended := Levels.vec_push_val hp
      have newValid : ∀ digit ∈ pushed.val, digit.val < 10 := by
        intro digit member
        rw [appended, List.mem_append, List.mem_singleton] at member
        rcases member with member | rfl
        · exact valid digit member
        · rw [cast]; omega
      have result := ih _ _ _ _ run newValid
      refine ⟨result.1, result.2.1, ?_⟩
      rw [← result.2.2, appended, Nat.repr_of_ge large]
      simp only [decimalTail, List.reverse_append, List.reverse_singleton, List.map_append,
        List.map_singleton, String.ofList_append, ← String.singleton_eq_ofList,
        cast, String.append_assoc]
  · next small =>
    simp only [decide_eq_true_eq] at small
    cases Result.ok_injective run
    exact ⟨by omega, valid, rfl⟩

/-- The generated BigUint writer appends exactly the canonical decimal representation at every supported numeric size. -/
theorem push_big_decimal_rendering {text out : String} {n : num_bigint.biguint.BigUint}
    (run : env.push_big_decimal text n = ok out) : out = text ++ n.val.repr := by
  unfold env.push_big_decimal at run
  obtain ⟨optional, conversion, run⟩ := bind_eq_ok run
  simp only [num_bigint.biguint.BigUint.Insts.Num_traitsCastToPrimitive.to_u64,
    Result.ok.injEq] at conversion
  cases optional with
  | some small =>
    have value := bigint_to_scalar_value conversion
    simpa only [value] using push_decimal_rendering text small out run
  | none =>
    simp only [num_bigint.biguint.BigUint.Insts.CoreCloneClone.clone,
      num_bigint.biguint.BigUint.Insts.CoreConvertFromU32.from, bind_ok, bind_tc_ok] at run
    obtain ⟨⟨last, digits⟩, extracted, run⟩ := bind_eq_ok run
    have result := push_big_decimal_loop_rendering _ rfl _ _ _ _ extracted (by simp [alloc.vec.Vec.new])
    obtain ⟨lastBound, valid, equation⟩ := result
    simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, decimalTail, List.reverse_nil,
      List.map_nil, String.ofList_nil, String.append_empty] at equation
    change n.val.repr = last.val.repr ++ decimalTail digits.val at equation
    simp only [num_bigint.biguint.BigUint.Insts.Num_traitsCastToPrimitive.to_u32,
      bind_ok, bind_tc_ok] at run
    generalize hopt : UScalar.tryMkOpt .U32 last.val = option at run
    cases option with
    | none =>
      have impossible := UScalar.tryMkOpt_eq .U32 last.val
      rw [hopt] at impossible
      exact False.elim (impossible (by scalar_tac))
    | some small =>
      have value : small.val = last.val := bigint_to_scalar_value hopt
      have cast : (UScalar.cast .Usize small).val = last.val := by
        rw [U32.cast_Usize_val_eq, value]
      simp only [core.option.Option.unwrap, Result.ofOption, hopt, bind_ok, bind_tc_ok, lift] at run
      obtain ⟨bounded, boundedRun, run⟩ := bind_eq_ok run
      change core.option.Option.unwrap (UScalar.tryMkOpt .U32 last.val) = ok bounded at boundedRun
      rw [hopt] at boundedRun
      simp only [core.option.Option.unwrap, Result.ofOption] at boundedRun
      cases Result.ok_injective boundedRun
      try simp only [lift, bind_ok] at run
      obtain ⟨initial, digitRun, run⟩ := bind_eq_ok run
      have written := push_digit_rendering (by rw [cast]; exact lastBound) digitRun
      have tail := push_reversed_digits_rendering valid run
      rw [tail, written, cast, ← Nat.repr_of_lt lastBound, String.append_assoc, ← equation]


end
end Kernel.Proof.Reader
