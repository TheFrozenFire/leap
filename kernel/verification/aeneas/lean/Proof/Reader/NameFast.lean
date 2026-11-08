import Proof.Reader.NameInvariant
import Proof.Reader.NameEnvironment
import Proof.Reader.FastComposition

open Aeneas Aeneas.Std Result Proof.Fixpoint
namespace Kernel.Proof.Reader
open Spec
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option synthInstance.maxSize 65536
set_option linter.unusedTactic false

variable {P : env.Environment → Prop} [NameInvariant P]

/-- Fast universe-list parsing returns the original reader whenever it returns a reader state. -/
theorem fast_line_loop_input : ∀ (before : parse.Input) cursor tag constant us a a1 a2 s s1 s2 s3 result,
    parse.Input.fast_line_loop before cursor tag constant us a a1 a2 s s1 s2 s3 = ok result →
    match result with
    | .inl (_,after) => after = before
    | .inr _ => True := by
  partial_induct parse.Input.fast_line_loop
  intro loop ih before cursor tag constant us a a1 a2 s s1 s2 s3 result h
  dsimp! only at h
  repeat' dependency_step h
  all_goals first
  | (cases Result.ok_injective h; first | rfl | trivial)
  | exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- Every successful fast record preserves the name interner independently of export-table resolution. -/
theorem fast_line_names_coherent {before after : parse.Input} {rest len}
    (hw : P before.env)
    (h : parse.Input.fast_line before rest = ok (some len,after)) : P after.env := by
  unfold parse.Input.fast_line at h
  repeat' (first
    | (guard_cursor_call h env.Environment.str_name
       have step := bind_eq_ok h
       clear h
       obtain ⟨⟨id, environment⟩, hi, h⟩ := step
       obtain ⟨text, hs⟩ := plain_string_readable (pair_result_some (by assumption) (by assumption))
       have hw' := NameInvariant.strName (h := hi) hw hs)
    | (guard_cursor_call h env.Environment.num_name
       have step := bind_eq_ok h
       clear h
       obtain ⟨⟨id, environment⟩, hi, h⟩ := step
       have hw' := NameInvariant.numName hw hi)
    | (guard_cursor_call h parse.Input.fast_line_loop
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hl, h⟩ := step
       have hf := fast_line_loop_input _ _ _ _ _ _ _ _ _ _ _ _ _ hl
       rcases result with ⟨optional, state⟩ | ⟨cursor, levels⟩
       all_goals dsimp only at hf
       all_goals try rw [hf] at h)
    | dependency_step h)
  all_goals
    cases Result.ok_injective h <;> first | exact hw | exact hw'

end
end Kernel.Proof.Reader
