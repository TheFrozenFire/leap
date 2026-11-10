import Proof.Reader.SourceObjects
import Proof.Reader.StringSource

open Aeneas Aeneas.Std Result WP Proof.Fixpoint
namespace Kernel.Proof.Reader
open Spec
noncomputable section

/-- A successful unsigned accessor returns exactly the source natural number. -/
theorem as_u64_source {value source number}
    (reading : JsonValueReads value source)
    (called : json.Value.as_u64 value = ok (.Ok number)) : source.nat = some number.val := by
  unfold json.Value.as_u64 at called
  obtain ⟨digits, extracted, called⟩ := bind_eq_ok called
  cases digits with
  | Err error => cases Result.ok_injective called
  | Ok bytes =>
    obtain ⟨result, parsed, called⟩ := bind_eq_ok called
    cases result with
    | Err error =>
      unfold core.result.Result.map_err at called
      obtain ⟨_, _, called⟩ := bind_eq_ok called
      cases Result.ok_injective called
    | Ok natural =>
      cases Result.ok_injective called
      have asNatural : json.Value.as_natural value = ok (.Ok (.Ok number)) := by
        unfold json.Value.as_natural
        simp only [extracted, bind_ok, parsed, core.result.Result.map_err]
      exact as_natural_reads reading asNatural

/-- Required field access retains the complete source object and child. -/
theorem field_source {value source key text child}
    (reading : JsonValueReads value source) (keyRead : StrReads key text)
    (called : value.field key = ok (.Ok child)) :
    ∃ fields part, source = .object fields ∧ source.field text = some part ∧ JsonValueReads child part := by
  obtain ⟨fields, rfl⟩ := get_some_object reading (field_iff_get.mp called)
  obtain ⟨part, fieldAt, childRead⟩ := field_object_reads reading keyRead called
  exact ⟨fields, part, rfl, fieldAt, childRead⟩

/-- Dereferencing a decoded JSON string preserves its complete mathematical text. -/
theorem cow_deref_reads {cow text bytes}
    (reading : CowStringReads cow text)
    (called : alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref
      Str.Insts.AllocBorrowToOwnedString cow = ok bytes) : StrReads bytes text := by
  cases cow with
  | Borrowed raw => cases Result.ok_injective called; exact reading
  | Owned value => cases reading; exact str_of_string_reads called

/-- String equality compares the complete decoded mathematical strings. -/
theorem str_eq_reads {left right : Str} {text needle : String} {answer}
    (reading : StrReads left text) (keyRead : StrReads right needle)
    (called : Str.Insts.CoreCmpPartialEqStr.eq left right = ok answer) :
    answer = (text == needle) := by
  cases Result.ok_injective called
  by_cases equal : text = needle
  · subst needle
    rw [strReads_injective reading keyRead]
    simp
  · have different : left ≠ right := by
      rintro rfl
      exact equal (reading.functional keyRead)
    simp [different, equal]

/-- Required index fields retain their source number and complete generated index reading. -/
theorem index_field_source {value fields key text index}
    (reading : JsonValueReads value (.object fields)) (keyRead : StrReads key text)
    (called : ingest.index_field value key = ok (.Ok index)) :
    ∃ number, (RecordJson.object fields).num text = some number ∧ IndexValue index number := by
  unfold ingest.index_field at called
  obtain ⟨result, found, called⟩ := bind_eq_ok called
  cases result with
  | Err error => cases Result.ok_injective called
  | Ok child =>
    obtain ⟨source, fieldAt, childRead⟩ := field_object_reads reading keyRead found
    obtain ⟨number, natural, indexRead⟩ := index_reads childRead called
    exact ⟨number, by simp [RecordJson.num, fieldAt, natural], indexRead⟩

/-- Successful index-field access identifies its source object and exact mathematical index. -/
theorem index_field_source_object {value source key text index}
    (reading : JsonValueReads value source) (keyRead : StrReads key text)
    (called : ingest.index_field value key = ok (.Ok index)) :
    ∃ fields number, source = .object fields ∧ source.num text = some number ∧ IndexValue index number := by
  have object : ∃ fields, source = .object fields := by
    unfold ingest.index_field at called
    obtain ⟨result, found, called⟩ := bind_eq_ok called
    cases result with
    | Err error => cases Result.ok_injective called
    | Ok child => exact get_some_object reading (field_iff_get.mp found)
  obtain ⟨fields, rfl⟩ := object
  obtain ⟨number, fieldAt, indexRead⟩ := index_field_source reading keyRead called
  exact ⟨fields, number, rfl, fieldAt, indexRead⟩

end
end Kernel.Proof.Reader
