import Proof.Reader.SignatureSource

open Aeneas Aeneas.Std Result WP Proof.Fixpoint
namespace Kernel.Proof.Reader
open Spec
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- Required Boolean fields retain their complete source flags. -/
theorem flag_field_source {value source key text flag}
    (reading : JsonValueReads value source) (keyRead : StrReads key text)
    (called : parse.flag value key = ok (.Ok flag)) : source.flag text = some flag := by
  unfold parse.flag at called
  obtain ⟨result, accessed, called⟩ := bind_eq_ok called
  cases result with
  | Err error => cases Result.ok_injective called
  | Ok child =>
    obtain ⟨fields, part, rfl, partAt, partRead⟩ := field_source reading keyRead accessed
    obtain ⟨result, parsed, called⟩ := bind_eq_ok called
    have resultEq := map_err_success called
    rw [resultEq] at parsed
    have flagRead := (as_bool_reads_iff partRead).mp parsed
    simp only [RecordJson.flag, partAt, Option.bind_eq_bind', Option.bind_some, flagRead, RecordJson.boolean]

/-- Required unsigned fields retain the source natural number through both checked conversions. -/
theorem uint_field_source {value source key text number}
    (reading : JsonValueReads value source) (keyRead : StrReads key text)
    (called : parse.uint value key = ok (.Ok number)) : source.num text = some number.val := by
  unfold parse.uint at called
  obtain ⟨result, accessed, called⟩ := bind_eq_ok called
  cases result with
  | Err error => cases Result.ok_injective called
  | Ok child =>
    obtain ⟨fields, part, rfl, partAt, partRead⟩ := field_source reading keyRead accessed
    obtain ⟨result, parsed, called⟩ := bind_eq_ok called
    obtain ⟨mapped, mapping, called⟩ := bind_eq_ok called
    cases mapped with
    | Err error =>
      obtain ⟨_, _, called⟩ := bind_eq_ok called
      cases Result.ok_injective called
    | Ok wide =>
      have resultEq := map_err_success mapping
      rw [resultEq] at parsed
      have natural := as_u64_source partRead parsed
      obtain ⟨converted, conversion, called⟩ := bind_eq_ok called
      obtain ⟨mapped, mapping, called⟩ := bind_eq_ok called
      have resultEq := map_err_success called
      rw [resultEq] at mapping
      cases converted with
      | Err error => cases Result.ok_injective mapping
      | Ok small =>
        simp only [core.result.Result.map,
          parse.uint.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Usize.call_once, bind_ok] at mapping
        have numberEq := core.result.Result.Ok.inj (Result.ok_injective mapping)
        have smallEq := declaration_height_value conversion rfl
        rw [← numberEq, U32.cast_Usize_val_eq, smallEq]
        simpa only [RecordJson.num, partAt, Option.bind_eq_bind', Option.bind_some] using natural

end
end Kernel.Proof.Reader
