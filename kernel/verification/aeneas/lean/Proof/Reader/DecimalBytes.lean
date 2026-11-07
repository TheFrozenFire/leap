import Proof.Reader.SwarBytes

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Reader

noncomputable section

/-- A decimal suffix appends its digits to an existing accumulator. -/
theorem decimalBytes_fold (bytes : List U8) (initial : Nat) :
    bytes.foldl (fun value byte => value * 10 + (byte.val - 48)) initial =
      initial * 10 ^ bytes.length + decimalBytes bytes := by
  induction bytes generalizing initial with
  | nil => simp [decimalBytes]
  | cons byte bytes ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    have hz := ih (byte.val - 48)
    simp only [decimalBytes, List.foldl_cons, Nat.zero_mul, Nat.zero_add] at hz ⊢
    rw [hz, Nat.pow_succ]
    ring

/-- Concatenated decimal strings concatenate their positional values. -/
theorem decimalBytes_append (left right : List U8) :
    decimalBytes (left ++ right) = decimalBytes left * 10 ^ right.length + decimalBytes right := by
  simp only [decimalBytes, List.foldl_append]
  exact decimalBytes_fold right _

/-- A complete source word's reduced value reads its requested original byte interval. -/
theorem swar_word_value {bytes : Slice U8} {start : Usize} {word : U64} {run : Usize} {value : U64}
    (hw : ingest.swar_natural.closure.Insts.CoreOpsFunctionFnTupleUsizeOptionU64.call
      bytes start = ok (some word))
    (hr : ingest.digit_run word = ok run)
    (hne : 0 < run.val) (hv : ingest.digits_value word run = ok value) :
    value.val = decimalBytes (bytes.val.slice start.val (start.val + run.val)) ∧
      ∀ byte ∈ bytes.val.slice start.val (start.val + run.val), 48 ≤ byte.val ∧ byte.val ≤ 57 := by
  obtain ⟨a, hb, ha, rfl⟩ := swar_word_result hw
  obtain ⟨hv, hd⟩ := digits_value_source hr hne hv
  have hlen := (digit_run_array_digits hr).1
  have he : a.val.take run.val = bytes.val.slice start.val (start.val + run.val) := by
    rw [ha]
    simp only [List.slice, List.take_drop, List.take_take]
    congr 2
    omega
  simpa only [he] using And.intro hv hd

/-- A decimal byte string fits strictly below the next decimal power. -/
theorem decimalBytes_bound {bytes : List U8}
    (hd : ∀ byte ∈ bytes, 48 ≤ byte.val ∧ byte.val ≤ 57) :
    decimalBytes bytes < 10 ^ bytes.length := by
  induction bytes with
  | nil => simp [decimalBytes]
  | cons byte bytes ih =>
    have hb := hd byte (by simp)
    have ht := ih (fun b hm => hd b (by simp [hm]))
    have hsmall : byte.val - 48 ≤ 9 := by omega
    have hmul := Nat.mul_le_mul_right (10 ^ bytes.length) hsmall
    simp only [decimalBytes, List.foldl_cons, Nat.zero_mul, Nat.zero_add]
    rw [decimalBytes_fold, List.length_cons, Nat.pow_succ]
    omega

end
end Kernel.Proof.Reader
