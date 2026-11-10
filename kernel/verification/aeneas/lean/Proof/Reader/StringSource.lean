import Proof.Reader.JsonObjectSource

open Aeneas Aeneas.Std Result
namespace Kernel.Proof.Reader
open Spec
noncomputable section

/-- Successful string access retains exactly the mathematical source string. -/
theorem as_str_source {value source cow}
    (reading : JsonValueReads value source)
    (called : json.Value.as_str value = ok (.Ok cow)) :
    ∃ text, source = .string text ∧ CowStringReads cow text := by
  obtain ⟨first, stop, escaped, item⟩ := as_str_item called
  cases reading with
  | string accessor textRead =>
    rw [called] at accessor
    cases Result.ok_injective accessor
    exact ⟨_, rfl, textRead⟩
  | bool accessor =>
    have stored := as_bool_item accessor
    rw [stored] at item
    cases Result.ok_injective item
  | _ =>
    rw [‹json.Value.item _ = ok _›] at item
    cases Result.ok_injective item

/-- Owning a JSON string preserves its complete decoded UTF-8 text. -/
theorem box_cow_reads {cow text bytes}
    (reading : CowStringReads cow text)
    (called : core.convert.IntoFrom.into BoxStr.Insts.CoreConvertFromCow0StrString cow = ok bytes) :
    StrReads bytes text := by
  cases cow with
  | Borrowed raw =>
    cases Result.ok_injective called
    exact reading
  | Owned value =>
    dsimp only [CowStringReads] at reading
    subst text
    exact str_of_string_reads called

end
end Kernel.Proof.Reader
