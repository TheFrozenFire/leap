import Proof.Reader.DeclFieldSource

open Aeneas Aeneas.Std Result WP Proof.Fixpoint
namespace Kernel.Proof.Reader
open Spec
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- A successful regular-height conversion preserves the original natural value. -/
theorem regular_height_source {wide : Usize} {height : U32}
    (converted : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from wide = ok (.Ok height)) :
    height.val = wide.val := by
  simp only [core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from, core.num.tryFromUScalar] at converted
  split at converted
  · rename_i bound
    have value := UScalar.cast_inBounds_spec .U32 wide bound
    simp only [bind_ok, Result.ok.injEq, core.result.Result.Ok.injEq] at converted
    rw [← converted]
    simpa only [lift, spec_ok] using value
  · simp at converted

/-- A successful optional string comparison identifies the complete decoded JSON string. -/
theorem optional_string_eq_source {value source result optional viewed key text}
    (reading : JsonValueReads value source) (keyRead : StrReads key text)
    (parsed : json.Value.as_str value = ok result)
    (optionalCall : core.result.Result.ok result = ok optional)
    (viewedCall : core.option.Option.as_deref
      (alloc.borrow.Cow.Insts.CoreOpsDerefDeref Str.Insts.AllocBorrowToOwnedString) optional = ok viewed)
    (compared : core.option.Option.Insts.CoreCmpPartialEqOption.eq
      (core.cmp.PartialEqShared Str.Insts.CoreCmpPartialEqStr) viewed (some key) = ok true) :
    source = .string text := by
  cases result with
  | Err error =>
    cases Result.ok_injective optionalCall
    cases Result.ok_injective viewedCall
    cases Result.ok_injective compared
  | Ok cow =>
    cases Result.ok_injective optionalCall
    unfold core.option.Option.as_deref at viewedCall
    obtain ⟨bytes, dereferenced, viewedCall⟩ := bind_eq_ok viewedCall
    cases Result.ok_injective viewedCall
    obtain ⟨decoded, rfl, cowRead⟩ := as_str_source reading parsed
    have textRead := cow_deref_reads cowRead dereferenced
    have same := str_eq_reads textRead keyRead compared
    have equal : decoded = text := by simpa using same.symm
    exact congrArg RecordJson.string equal

end
end Kernel.Proof.Reader
