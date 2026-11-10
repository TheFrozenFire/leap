import Proof.Reader.JsonLiterals
import Proof.Reader.NameStrings
import Proof.Native.FixedLiterals

open Aeneas Aeneas.Std Result Proof.Fixpoint
namespace Kernel.Proof.Native

/-- The exact ASCII suffix selected by the native dispatch table. -/
def operationSuffix : nbe.NatOp → String
  | .Add => "add" | .Sub => "sub" | .Mul => "mul" | .Pow => "pow"
  | .Div => "div" | .Mod => "mod" | .Gcd => "gcd" | .Beq => "beq"
  | .Ble => "ble" | .Land => "land" | .Lor => "lor" | .Xor => "xor"
  | .ShiftLeft => "shiftLeft" | .ShiftRight => "shiftRight"

set_option linter.unusedSimpArgs false

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- A successful native dispatch fixes the complete display bytes. -/
theorem nat_op_bytes {name_ : Str} {op : nbe.NatOp}
    (h : nbe.nat_op name_ = ok (some op)) :
    name_.val = (toStr "Nat.").val ++ (toStr (operationSuffix op)).val := by
  have natBytes : (toStr "Nat.").val = [78#u8, 97#u8, 116#u8, 46#u8] := by cbv
  unfold nbe.nat_op at h
  obtain ⟨bytes, hbytes, h⟩ := bind_eq_ok h
  cases Result.ok_injective hbytes
  obtain ⟨pre, hp, h⟩ := bind_eq_ok h
  have hpre : pre.val = [78#u8, 97#u8, 116#u8, 46#u8] := by
    exact (congrArg (fun s : Slice U8 => s.val) (Result.ok_injective hp)).symm
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b with
  | false => simp at h
  | true =>
    obtain ⟨bound, preBytes⟩ := Reader.json_starts_with hb
    rw [hpre] at bound preBytes
    simp only [List.length_cons, List.length_nil] at preBytes
    simp only [core.str.Str.len, bind_ok] at h
    obtain ⟨suffix, hs, h⟩ := bind_eq_ok h
    have suffixBytes : suffix.val = name_.val.drop 4 := by
      simp only [Str.Insts.CoreOpsIndexIndex.index,
        core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index] at hs
      unfold StdModel.strGet at hs
      split at hs
      · simp only [bind_ok] at hs
        cases Result.ok_injective hs
        simp [Slice.len, natBytes]
      · simp at hs
    have whole : ∀ s, suffix = toStr s → name_.val = (toStr "Nat.").val ++ (toStr s).val := by
      intro s he
      have := List.take_append_drop 4 name_.val
      rw [preBytes, ← suffixBytes, he] at this
      simpa only [natBytes] using this.symm
    simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok] at h
    by_cases he0 : suffix = toStr "add"
    · simp only [he0, decide_true, decide_false, ite_true, ite_false] at h
      cases Option.some.inj (Result.ok_injective h)
      exact whole _ he0
    simp only [he0, decide_true, decide_false, ite_true, ite_false] at h
    by_cases he1 : suffix = toStr "sub"
    · simp only [he1, decide_true, decide_false, ite_true, ite_false] at h
      cases Option.some.inj (Result.ok_injective h)
      exact whole _ he1
    simp only [he1, decide_true, decide_false, ite_true, ite_false] at h
    by_cases he2 : suffix = toStr "mul"
    · simp only [he2, decide_true, decide_false, ite_true, ite_false] at h
      cases Option.some.inj (Result.ok_injective h)
      exact whole _ he2
    simp only [he2, decide_true, decide_false, ite_true, ite_false] at h
    by_cases he3 : suffix = toStr "pow"
    · simp only [he3, decide_true, decide_false, ite_true, ite_false] at h
      cases Option.some.inj (Result.ok_injective h)
      exact whole _ he3
    simp only [he3, decide_true, decide_false, ite_true, ite_false] at h
    by_cases he4 : suffix = toStr "div"
    · simp only [he4, decide_true, decide_false, ite_true, ite_false] at h
      cases Option.some.inj (Result.ok_injective h)
      exact whole _ he4
    simp only [he4, decide_true, decide_false, ite_true, ite_false] at h
    by_cases he5 : suffix = toStr "mod"
    · simp only [he5, decide_true, decide_false, ite_true, ite_false] at h
      cases Option.some.inj (Result.ok_injective h)
      exact whole _ he5
    simp only [he5, decide_true, decide_false, ite_true, ite_false] at h
    by_cases he6 : suffix = toStr "gcd"
    · simp only [he6, decide_true, decide_false, ite_true, ite_false] at h
      cases Option.some.inj (Result.ok_injective h)
      exact whole _ he6
    simp only [he6, decide_true, decide_false, ite_true, ite_false] at h
    by_cases he7 : suffix = toStr "beq"
    · simp only [he7, decide_true, decide_false, ite_true, ite_false] at h
      cases Option.some.inj (Result.ok_injective h)
      exact whole _ he7
    simp only [he7, decide_true, decide_false, ite_true, ite_false] at h
    by_cases he8 : suffix = toStr "ble"
    · simp only [he8, decide_true, decide_false, ite_true, ite_false] at h
      cases Option.some.inj (Result.ok_injective h)
      exact whole _ he8
    simp only [he8, decide_true, decide_false, ite_true, ite_false] at h
    by_cases he9 : suffix = toStr "land"
    · simp only [he9, decide_true, decide_false, ite_true, ite_false] at h
      cases Option.some.inj (Result.ok_injective h)
      exact whole _ he9
    simp only [he9, decide_true, decide_false, ite_true, ite_false] at h
    by_cases he10 : suffix = toStr "lor"
    · simp only [he10, decide_true, decide_false, ite_true, ite_false] at h
      cases Option.some.inj (Result.ok_injective h)
      exact whole _ he10
    simp only [he10, decide_true, decide_false, ite_true, ite_false] at h
    by_cases he11 : suffix = toStr "xor"
    · simp only [he11, decide_true, decide_false, ite_true, ite_false] at h
      cases Option.some.inj (Result.ok_injective h)
      exact whole _ he11
    simp only [he11, decide_true, decide_false, ite_true, ite_false] at h
    by_cases he12 : suffix = toStr "shiftLeft"
    · simp only [he12, decide_true, decide_false, ite_true, ite_false] at h
      cases Option.some.inj (Result.ok_injective h)
      exact whole _ he12
    simp only [he12, decide_true, decide_false, ite_true, ite_false] at h
    by_cases he13 : suffix = toStr "shiftRight"
    · simp only [he13, decide_true, decide_false, ite_true, ite_false] at h
      cases Option.some.inj (Result.ok_injective h)
      exact whole _ he13
    simp only [he13, decide_true, decide_false, ite_true, ite_false] at h
    simp at h

/-- The complete ASCII display of a native operation. -/
def operationDisplay (op : nbe.NatOp) : String := "Nat." ++ operationSuffix op

/-- Successful dispatch selects exactly one complete operation display. -/
theorem nat_op_display {name_ : Str} {op : nbe.NatOp}
    (h : nbe.nat_op name_ = ok (some op)) : name_ = toStr (operationDisplay op) := by
  apply Slice.ext
  rw [nat_op_bytes h]
  cases op <;> cbv

/-- The finite native dispatch literals read as their specified UTF-8 text. -/
theorem operationDisplay_reads (op : nbe.NatOp) :
    Spec.StrReads (toStr (operationDisplay op)) (operationDisplay op) := by
  cases op <;> apply Reader.str_of_string_reads <;>
    exact FixedEval.runtime_string_eq _ (by rw [U32.max_eq]; decide)

end Kernel.Proof.Native
