import Proof.Reader.ExprDecoded
import Proof.Reader.JsonAccessors

open Aeneas Aeneas.Std Result WP Proof.Fixpoint
namespace Kernel.Proof.Reader
open Spec
noncomputable section

/-- The generated natural-literal digit scan validates every byte in its source string. -/
theorem literal_digits_source {bytes iter rest}
    (started : core.str.Str.bytes bytes = ok iter)
    (scanned : core.str.iter.Bytes.Insts.CoreIterTraitsIteratorIteratorU8.all
      ingest.expression.closure_3.Insts.CoreOpsFunctionFnMutTupleU8Bool iter () = ok (true, rest)) :
    ∀ byte ∈ bytes.val, 48 ≤ byte.val ∧ byte.val ≤ 57 := by
  cases Result.ok_injective started
  unfold core.str.iter.Bytes.Insts.CoreIterTraitsIteratorIteratorU8.all at scanned
  obtain ⟨⟨answer, next⟩, loop, scanned⟩ := bind_eq_ok scanned
  cases Result.ok_injective scanned
  simpa only [List.drop_zero] using natural_digits_loop _ _ _ loop

/-- A successfully parsed decimal natural literal retains the complete original mathematical value. -/
theorem literal_decimal_source {bytes : Str} {text number iter rest}
    (reading : StrReads bytes text)
    (started : core.str.Str.bytes bytes = ok iter)
    (scanned : core.str.iter.Bytes.Insts.CoreIterTraitsIteratorIteratorU8.all
      ingest.expression.closure_3.Insts.CoreOpsFunctionFnMutTupleU8Bool iter () = ok (true, rest))
    (parsed : core.str.Str.parse
      num_bigint.biguint.BigUint.Insts.CoreStrTraitsFromStrParseBigIntError bytes = ok (.Ok number)) :
    ExprRecordDecoded "natVal" (.string text) (.Nat number) := by
  have digits := literal_digits_source started scanned
  have value := biguint_fromStr_decimal digits parsed
  have spelling := reading.functional (strReads_ascii (by
    intro byte member
    have digit := digits byte member
    omega))
  have natural := decimal_bytes_nat value.2 digits
  rw [← spelling] at natural
  have allDigits : text.toList.all (fun c => '0' ≤ c && c ≤ '9') = true := by
    change (if text.toList.all (fun c => '0' ≤ c && c ≤ '9') then text.toNat? else none) = _ at natural
    split at natural
    · assumption
    · cases natural
  have parsedValue : text.toNat? = some number.val := by
    rw [value.1]
    simpa only [RecordJson.nat, allDigits, ↓reduceIte] using natural
  exact .nat allDigits parsedValue

/-- A successful literal scan retains its result without discarding the iterator state. -/
theorem literal_decimal_source_result {bytes : Str} {text number iter scan}
    (reading : StrReads bytes text)
    (started : core.str.Str.bytes bytes = ok iter)
    (scanned : core.str.iter.Bytes.Insts.CoreIterTraitsIteratorIteratorU8.all
      ingest.expression.closure_3.Insts.CoreOpsFunctionFnMutTupleU8Bool iter () = ok scan)
    (positive : scan.1 = true)
    (parsed : core.str.Str.parse
      num_bigint.biguint.BigUint.Insts.CoreStrTraitsFromStrParseBigIntError bytes = ok (.Ok number)) :
    ExprRecordDecoded "natVal" (.string text) (.Nat number) :=
  literal_decimal_source reading started (by simpa only [← positive, Prod.mk.eta] using scanned) parsed

end
end Kernel.Proof.Reader
