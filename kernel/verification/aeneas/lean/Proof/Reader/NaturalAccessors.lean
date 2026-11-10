import Proof.Reader.JsonMembers
import Proof.Reader.NaturalJson

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Reader
open Spec
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- Decimal digit bytes read by the unsigned model have their exact positional accumulator. -/
theorem parseDigits_decimal {bytes : List U8} {bound acc number}
    (digits : ∀ byte ∈ bytes, 48 ≤ byte.val ∧ byte.val ≤ 57)
    (parsed : StdModel.parseDigits 10 bound bytes acc = .Ok number) :
    number = bytes.foldl (fun n byte => n * 10 + (byte.val - 48)) acc := by
  induction bytes generalizing acc with
  | nil => exact (core.result.Result.Ok.inj parsed).symm
  | cons byte bytes ih =>
    obtain ⟨lower, upper⟩ := digits byte (by simp)
    simp only [StdModel.parseDigits, StdModel.digit, lower, upper, and_self, ↓reduceIte] at parsed
    have small : byte.val - 48 < 10 := by omega
    simp only [small, ↓reduceIte] at parsed
    split at parsed
    · exact ih (fun b member => digits b (by simp [member])) parsed
    · cases parsed

/-- Decimal unsigned parsing agrees with the source-byte natural value on every successful result. -/
theorem parseUnsigned_decimal {bytes : Str} {bound number}
    (digits : ∀ byte ∈ bytes.val, 48 ≤ byte.val ∧ byte.val ≤ 57)
    (parsed : StdModel.parseUnsigned 10 bound bytes = .Ok number) : number = decimalBytes bytes.val := by
  unfold StdModel.parseUnsigned at parsed
  cases shape : bytes.val with
  | nil => simp only [shape] at parsed; cases parsed
  | cons byte rest =>
    obtain ⟨lower, upper⟩ := digits byte (by simp [shape])
    have noPlus : byte.val ≠ 43 := by omega
    simp only [shape, noPlus, ↓reduceIte] at parsed
    rw [shape] at digits
    exact parseDigits_decimal digits parsed

/-- BigUint decimal accumulation agrees with the same positional source-byte value. -/
theorem decimalTail_decimal {bytes : List U8} {acc number}
    (digits : ∀ byte ∈ bytes, 48 ≤ byte.val ∧ byte.val ≤ 57)
    (parsed : num_bigint.biguint.BigUint.decimalTail bytes acc = .Ok number) :
    number.val = bytes.foldl (fun n byte => n * 10 + (byte.val - 48)) acc := by
  induction bytes generalizing acc with
  | nil => cases parsed; rfl
  | cons byte bytes ih =>
    obtain ⟨lower, upper⟩ := digits byte (by simp)
    have noUnderscore : byte.val ≠ 95 := by omega
    simp only [num_bigint.biguint.BigUint.decimalTail, noUnderscore, lower, upper,
      and_self, ↓reduceIte] at parsed
    simpa only [List.foldl_cons, Nat.mul_comm] using ih (fun b member => digits b (by simp [member])) parsed

/-- The unbounded decimal fallback preserves the mathematical source index. -/
theorem parseDecimal_decimal {bytes : Str} {number}
    (digits : ∀ byte ∈ bytes.val, 48 ≤ byte.val ∧ byte.val ≤ 57)
    (parsed : num_bigint.biguint.BigUint.parseDecimal bytes.val = .Ok number) :
    number.val = decimalBytes bytes.val := by
  unfold num_bigint.biguint.BigUint.parseDecimal num_bigint.biguint.BigUint.decimalBody at parsed
  cases shape : bytes.val with
  | nil => simp only [shape] at parsed; cases parsed
  | cons byte rest =>
    obtain ⟨lower, upper⟩ := digits byte (by simp [shape])
    have noPlus : byte.val ≠ 43 := by omega
    have noUnderscore : byte.val ≠ 95 := by omega
    simp only [shape, noPlus, noUnderscore, ↓reduceIte] at parsed
    rw [shape] at digits
    exact decimalTail_decimal digits parsed

/-- The generated all-digits iterator checks every remaining byte. -/
theorem natural_digits_loop : ∀ iter state out,
    StdModel.all (core.iter.traits.iterator.IteratorSliceIter U8)
      json.Value.natural_digits.closure.Insts.CoreOpsFunctionFnMutTupleU8Bool iter state = ok (true, out) →
    ∀ byte ∈ iter.slice.val.drop iter.i, 48 ≤ byte.val ∧ byte.val ≤ 57 := by
  partial_induct StdModel.all
  intro loop ih iter state out called
  dsimp! only at called
  obtain ⟨⟨item, next⟩, stepped, called⟩ := bind_eq_ok called
  unfold core.slice.iter.IteratorSliceIter.next at stepped
  split at stepped
  · rename_i bound
    cases Result.ok_injective stepped
    rw [List.drop_eq_getElem_cons (by simpa using bound)]
    simp only [json.Value.natural_digits.closure.Insts.CoreOpsFunctionFnMutTupleU8Bool.call_mut,
      core.num.U8.is_ascii_digit, bind_ok] at called
    dsimp! only at called
    split at called
    · rename_i digit
      have digit : 48 ≤ iter.slice[iter.i].val ∧ iter.slice[iter.i].val ≤ 57 := by simpa using digit
      intro byte member
      rcases List.mem_cons.mp member with rfl | member
      · exact digit
      · exact ih _ _ _ called byte member
    · cases Result.ok_injective called
  · rename_i done
    rw [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt done)]
    simp

/-- Successful natural-token extraction retains its original byte span and checks every digit. -/
theorem natural_digits_bytes {value : json.Value} {digits : Str}
    (called : json.Value.natural_digits value = ok (.Ok digits)) :
    (∀ byte ∈ digits.val, 48 ≤ byte.val ∧ byte.val ≤ 57) ∧
      ∃ first stop, json.Value.item value = ok (.Number first stop) ∧
        Str.Insts.CoreOpsIndexIndex.index
          core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr value.text
          ⟨UScalar.cast .Usize first, UScalar.cast .Usize stop⟩ = ok digits := by
  unfold json.Value.natural_digits at called
  obtain ⟨item, itemCall, called⟩ := bind_eq_ok called
  cases item with
  | Number first stop =>
    simp only [lift, bind_ok] at called
    obtain ⟨raw, sliced, called⟩ := bind_eq_ok called
    simp only [core.str.Str.bytes, bind_ok] at called
    obtain ⟨⟨all, rest⟩, scanned, called⟩ := bind_eq_ok called
    dsimp! only at called
    split at called
    · rename_i yes
      have yes : all = true := yes
      subst all
      cases core.result.Result.Ok.inj (Result.ok_injective called)
      refine ⟨?_, first, stop, itemCall, sliced⟩
      unfold core.str.iter.Bytes.Insts.CoreIterTraitsIteratorIteratorU8.all at scanned
      obtain ⟨⟨answer, iter⟩, loop, scanned⟩ := bind_eq_ok scanned
      cases Result.ok_injective scanned
      simpa only [List.drop_zero] using natural_digits_loop _ _ _ loop
    · repeat' dependency_step called
      all_goals cases Result.ok_injective called
  | _ =>
    obtain ⟨_, _, called⟩ := bind_eq_ok called
    cases Result.ok_injective called

/-- The machine-word decimal parser returns the exact source value. -/
theorem u64_fromStr_decimal {bytes : Str} {number : U64}
    (digits : ∀ byte ∈ bytes.val, 48 ≤ byte.val ∧ byte.val ≤ 57)
    (parsed : U64.Insts.CoreStrTraitsFromStrParseIntError.from_str bytes = ok (.Ok number)) :
    number.val = decimalBytes bytes.val ∧ bytes.val ≠ [] := by
  unfold U64.Insts.CoreStrTraitsFromStrParseIntError.from_str at parsed
  cases checked : StdModel.parseUnsigned 10 U64.max bytes with
  | Err error => simp only [checked] at parsed; cases Result.ok_injective parsed
  | Ok value =>
    simp only [checked] at parsed
    split at parsed
    · cases core.result.Result.Ok.inj (Result.ok_injective parsed)
      refine ⟨parseUnsigned_decimal digits checked, ?_⟩
      intro empty
      simp only [StdModel.parseUnsigned, empty] at checked
      cases checked
    · simp at parsed

/-- The BigUint fallback returns the exact source value. -/
theorem biguint_fromStr_decimal {bytes : Str} {number : num_bigint.biguint.BigUint}
    (digits : ∀ byte ∈ bytes.val, 48 ≤ byte.val ∧ byte.val ≤ 57)
    (parsed : num_bigint.biguint.BigUint.Insts.CoreStrTraitsFromStrParseBigIntError.from_str bytes = ok (.Ok number)) :
    number.val = decimalBytes bytes.val ∧ bytes.val ≠ [] := by
  have checked : num_bigint.biguint.BigUint.parseDecimal bytes.val = .Ok number := Result.ok_injective parsed
  refine ⟨parseDecimal_decimal digits checked, ?_⟩
  intro empty
  simp only [num_bigint.biguint.BigUint.parseDecimal, num_bigint.biguint.BigUint.decimalBody, empty] at checked
  cases checked

/-- The two generated natural-number representations have the same mathematical carrier. -/
def NaturalValue : core.result.Result U64 num_bigint.biguint.BigUint → Nat
  | .Ok value => value.val
  | .Err value => value.val

/-- Both generated natural-number paths retain the exact original decimal byte value. -/
theorem as_natural_decimal {value number}
    (called : json.Value.as_natural value = ok (.Ok number)) :
    ∃ digits, json.Value.natural_digits value = ok (.Ok digits) ∧ digits.val ≠ [] ∧
      NaturalValue number = decimalBytes digits.val := by
  unfold json.Value.as_natural at called
  obtain ⟨token, extracted, called⟩ := bind_eq_ok called
  cases token with
  | Err error => cases Result.ok_injective called
  | Ok digits =>
    have digitBytes := (natural_digits_bytes extracted).1
    obtain ⟨parsed, parsedCall, called⟩ := bind_eq_ok called
    change U64.Insts.CoreStrTraitsFromStrParseIntError.from_str digits = ok parsed at parsedCall
    cases parsed with
    | Ok word =>
      simp only [core.result.Result.map_err, bind_ok] at called
      cases core.result.Result.Ok.inj (Result.ok_injective called)
      have source := u64_fromStr_decimal digitBytes parsedCall
      exact ⟨digits, extracted, source.2, source.1⟩
    | Err error =>
      simp only [core.result.Result.map_err,
        json.Value.as_natural.closure.Insts.CoreOpsFunctionFnOnceTupleParseIntErrorBigUint.call_once] at called
      obtain ⟨big, fallback, called⟩ := bind_eq_ok called
      obtain ⟨natural, built, fallback⟩ := bind_eq_ok fallback
      obtain ⟨result, converted, built⟩ := bind_eq_ok built
      change num_bigint.biguint.BigUint.Insts.CoreStrTraitsFromStrParseBigIntError.from_str digits = ok result at converted
      cases result with
      | Err error =>
        unfold core.result.Result.expect at built
        repeat' dependency_step built
        simp at built
      | Ok value =>
        simp only [core.result.Result.expect] at built
        cases Result.ok_injective built
        cases Result.ok_injective fallback
        cases core.result.Result.Ok.inj (Result.ok_injective called)
        have source := biguint_fromStr_decimal digitBytes converted
        exact ⟨digits, extracted, source.2, source.1⟩

/-- A successful string range has the UTF-8 reading of precisely its original byte span. -/
theorem str_range_reads {text raw : Str} {first stop : Usize} {source : String}
    (sliced : Str.Insts.CoreOpsIndexIndex.index
      core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr text ⟨first, stop⟩ = ok raw)
    (sourceRead : String.fromUTF8? ((strBytes text).extract first.val stop.val) = some source) :
    StrReads raw source := by
  change core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index ⟨first, stop⟩ text = ok raw at sliced
  unfold core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index StdModel.strGet at sliced
  split at sliced
  · rename_i bounds
    simp only [bind_ok] at sliced
    cases Result.ok_injective sliced
    unfold StrReads
    rw [strBytes_slice text first.val stop.val bounds.2.1]
    exact sourceRead
  · simp at sliced

/-- A stored numeric item identifies the numeric branch of every complete mathematical JSON reading. -/
theorem number_item_reads {value source first stop}
    (reading : JsonValueReads value source)
    (item : json.Value.item value = ok (.Number first stop)) :
    ∃ text, source = .number text ∧
      String.fromUTF8? ((strBytes value.text).extract first.val stop.val) = some text := by
  cases reading with
  | number stored textRead grammar =>
    have same := Result.ok_injective (stored.symm.trans item)
    cases same
    exact ⟨_, rfl, textRead⟩
  | null stored | array stored _ _ | object stored _ _ =>
    rw [stored] at item
    cases Result.ok_injective item
  | bool stored =>
    rw [as_bool_item stored] at item
    cases Result.ok_injective item
  | string stored _ =>
    obtain ⟨_, _, _, stored⟩ := as_str_item stored
    rw [stored] at item
    cases Result.ok_injective item

/-- Every successful natural accessor returns exactly the mathematical natural number in the source JSON. -/
theorem as_natural_reads {value source number}
    (reading : JsonValueReads value source)
    (called : json.Value.as_natural value = ok (.Ok number)) :
    source.nat = some (NaturalValue number) := by
  obtain ⟨digits, extracted, nonempty, numberEq⟩ := as_natural_decimal called
  obtain ⟨digitBytes, first, stop, item, sliced⟩ := natural_digits_bytes extracted
  obtain ⟨text, rfl, sourceRead⟩ := number_item_reads reading item
  have spanRead : StrReads digits text := str_range_reads sliced
    (by simpa only [U32.cast_Usize_val_eq] using sourceRead)
  have ascii : ∀ byte ∈ digits.val, byte.val < 128 := by
    intro byte member
    have digit := digitBytes byte member
    omega
  have spelling := spanRead.functional (strReads_ascii ascii)
  rw [spelling, numberEq]
  exact decimal_bytes_nat nonempty digitBytes

/-- A decimal accumulator cannot decrease while consuming bytes. -/
theorem decimalFold_ge (bytes : List U8) (acc : Nat) :
    acc ≤ bytes.foldl (fun n byte => n * 10 + (byte.val - 48)) acc := by
  induction bytes generalizing acc with
  | nil => exact Nat.le_refl _
  | cons byte bytes ih =>
    exact (by omega : acc ≤ acc * 10 + (byte.val - 48)).trans (ih _)

/-- Digit-only decimal parsing fails only when the complete value exceeds its bound. -/
theorem parseDigits_overflow {bytes : List U8} {bound acc error}
    (digits : ∀ byte ∈ bytes, 48 ≤ byte.val ∧ byte.val ≤ 57)
    (parsed : StdModel.parseDigits 10 bound bytes acc = .Err error) :
    bound < bytes.foldl (fun n byte => n * 10 + (byte.val - 48)) acc := by
  induction bytes generalizing acc with
  | nil => cases parsed
  | cons byte bytes ih =>
    obtain ⟨lower, upper⟩ := digits byte (by simp)
    have small : byte.val - 48 < 10 := by omega
    simp only [StdModel.parseDigits, StdModel.digit, lower, upper, and_self,
      ↓reduceIte, small] at parsed
    split at parsed
    · exact ih (fun b member => digits b (by simp [member])) parsed
    · have tail := decimalFold_ge bytes (acc * 10 + (byte.val - 48))
      simp only [List.foldl_cons]
      omega

/-- A nonempty digit-only unsigned token fails precisely beyond the bound. -/
theorem parseUnsigned_overflow {bytes : Str} {bound error}
    (nonempty : bytes.val ≠ []) (digits : ∀ byte ∈ bytes.val, 48 ≤ byte.val ∧ byte.val ≤ 57)
    (parsed : StdModel.parseUnsigned 10 bound bytes = .Err error) :
    bound < decimalBytes bytes.val := by
  cases shape : bytes.val with
  | nil => exact (nonempty shape).elim
  | cons byte rest =>
    obtain ⟨lower, upper⟩ := digits byte (by simp [shape])
    have noPlus : byte.val ≠ 43 := by omega
    simp only [StdModel.parseUnsigned, shape, noPlus, ↓reduceIte] at parsed
    rw [shape] at digits
    exact parseDigits_overflow digits parsed

/-- The machine-word accessor rejects a natural token only on mathematical overflow. -/
theorem u64_fromStr_overflow {bytes : Str} {error}
    (nonempty : bytes.val ≠ []) (digits : ∀ byte ∈ bytes.val, 48 ≤ byte.val ∧ byte.val ≤ 57)
    (parsed : U64.Insts.CoreStrTraitsFromStrParseIntError.from_str bytes = ok (.Err error)) :
    U64.max < decimalBytes bytes.val := by
  unfold U64.Insts.CoreStrTraitsFromStrParseIntError.from_str at parsed
  cases checked : StdModel.parseUnsigned 10 U64.max bytes with
  | Err failure => exact parseUnsigned_overflow nonempty digits checked
  | Ok value =>
    simp only [checked] at parsed
    split at parsed
    · cases Result.ok_injective parsed
    · simp at parsed

/-- The generated arbitrary-precision path is used only beyond the U64 range. -/
theorem as_natural_big_overflow {value big}
    (called : json.Value.as_natural value = ok (.Ok (.Err big))) : U64.max < big.val := by
  obtain ⟨digits, extracted, nonempty, numberEq⟩ := as_natural_decimal called
  unfold json.Value.as_natural at called
  rw [extracted, bind_ok] at called
  obtain ⟨parsed, parsedCall, called⟩ := bind_eq_ok called
  change U64.Insts.CoreStrTraitsFromStrParseIntError.from_str digits = ok parsed at parsedCall
  cases parsed with
  | Ok word =>
    simp only [core.result.Result.map_err, bind_ok] at called
    cases Result.ok_injective called
  | Err error =>
    have overflow := u64_fromStr_overflow nonempty (natural_digits_bytes extracted).1 parsedCall
    change big.val = decimalBytes digits.val at numberEq
    omega

/-- Every generated big export index is the unique representation beyond the U64 range. -/
theorem index_big_overflow {value big}
    (called : ingest.index value = ok (.Ok (.Big big))) : U64.max < big.val := by
  unfold ingest.index at called
  obtain ⟨result, parsed, called⟩ := bind_eq_ok called
  cases result with
  | Err error => cases Result.ok_injective called
  | Ok natural =>
    cases natural with
    | Ok word => cases Result.ok_injective called
    | Err value =>
      cases core.result.Result.Ok.inj (Result.ok_injective called)
      exact as_natural_big_overflow parsed


/-- Generated export-index decoding preserves the complete mathematical source natural. -/
theorem index_reads {value source index}
    (reading : JsonValueReads value source)
    (called : ingest.index value = ok (.Ok index)) :
    ∃ number, source.nat = some number ∧ IndexValue index number := by
  unfold ingest.index at called
  obtain ⟨result, converted, called⟩ := bind_eq_ok called
  cases result with
  | Err error => cases Result.ok_injective called
  | Ok natural =>
    have sourceRead := as_natural_reads reading converted
    cases natural with
    | Ok word =>
      cases core.result.Result.Ok.inj (Result.ok_injective called)
      exact ⟨word.val, sourceRead, .small⟩
    | Err big =>
      cases core.result.Result.Ok.inj (Result.ok_injective called)
      exact ⟨big.val, sourceRead, .big rfl (as_natural_big_overflow converted)⟩

end
end Kernel.Proof.Reader
