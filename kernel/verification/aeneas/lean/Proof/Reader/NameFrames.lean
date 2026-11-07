import Proof.Reader.NameRecords
import Proof.Reader.DeclarationCapture

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- Universe-record construction leaves the reader's name interner unchanged. -/
theorem level_record_env_frame {before after : parse.Input} {ix record result}
    (h : parse.Input.level_record before ix record = ok (result, after)) : after.env = before.env := by
  unfold parse.Input.level_record at h
  repeat' (first
    | (cases Result.ok_injective h; rfl)
    | dependency_step h)

/-- Resolving a constant's universe argument list preserves the entire reader state. -/
theorem expr_record_loop_input (before : parse.Input) : ∀ iter levels out,
    parse.Input.expr_record_loop iter before levels = ok out →
    match out with
    | .inl (after, _) => after = before
    | .inr (_, after) => after = before := by
  partial_induct parse.Input.expr_record_loop
  intro loop ih iter levels out h
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
  have step := bind_eq_ok h
  clear h
  obtain ⟨⟨next, rest⟩, _, h⟩ := step
  cases next with
  | none => cases Result.ok_injective h; rfl
  | some ix =>
    have step := bind_eq_ok h
    clear h
    obtain ⟨result, _, h⟩ := step
    cases result with
    | Err error => cases Result.ok_injective h; rfl
    | Ok id =>
      have step := bind_eq_ok h
      clear h
      obtain ⟨levels', _, h⟩ := step
      exact ih rest levels' out h

/-- Expression records preserve structural and display name arenas and both intern maps. -/
theorem expr_record_env_frame {before after : parse.Input} {ix record result}
    (h : parse.Input.expr_record before ix record = ok (result, after)) : after.env = before.env := by
  unfold parse.Input.expr_record at h
  repeat' (first
    | (cases Result.ok_injective h; rfl)
    | dependency_step h)

  all_goals
    have hf := expr_record_loop_input before _ _ _ (by assumption)
    dsimp only at hf
    cases Result.ok_injective h
    simpa only [] using congrArg parse.Input.env hf

/-- Every universe-record result preserves canonical name handles. -/
theorem level_record_names_coherent {before after : parse.Input} {ix record result}
    (hw : NamesCoherent before.env)
    (h : parse.Input.level_record before ix record = ok (result, after)) : NamesCoherent after.env :=
  level_record_env_frame h ▸ hw

/-- Every expression-record result preserves canonical name handles. -/
theorem expr_record_names_coherent {before after : parse.Input} {ix record result}
    (hw : NamesCoherent before.env)
    (h : parse.Input.expr_record before ix record = ok (result, after)) : NamesCoherent after.env :=
  expr_record_env_frame h ▸ hw

end
end Kernel.Proof.Reader
