import Proof.Reader.NamePackageGeneration
import Proof.Reader.NameFast
import Proof.Reader.NameSnapshots

open Aeneas Aeneas.Std Result Proof.Fixpoint
namespace Kernel.Proof.Reader
open Spec
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- A returning constant helper preserves names on its successful result. -/
theorem constant_result_names_coherent {before : parse.Input} {value constant result}
    (hw : NamesCoherent before.env)
    (h : parse.Input.constant before value constant = ok result) :
    result.1 = .Ok () → NamesCoherent result.2.env := by
  intro hs
  rcases result with ⟨status, after⟩
  dsimp only at hs ⊢
  subst status
  exact constant_names_coherent hw h

/-- The declaration dispatcher loop preserves names for every successful constructor match. -/
theorem record_loop_names_coherent (v : json.Value) (before : parse.Input) (d : json.Document) (i : U32) : ∀ iter after,
    parse.Input.record_loop v iter before d i = ok (.inr (.Ok (), after)) →
    NamesCoherent before.env → NamesCoherent after.env := by
  partial_induct parse.Input.record_loop
  intro loop ih iter after h hw
  dsimp! only at h
  repeat' (first
    | (guard_cursor_call h parse.Input.constant
       have step := bind_eq_ok h
       clear h
       obtain ⟨⟨status,state⟩, hc, h⟩ := step
       have hf := constant_result_names_coherent hw hc)
    | dependency_step h)
  all_goals first
  | (cases Result.ok_injective h <;> exact hf rfl)
  | exact ih _ _ h hw

/-- Successful declaration records, including inductive and quotient packages, retain canonical structural names. -/
theorem record_names_coherent {before after : parse.Input} {value : json.Value}
    (hw : NamesCoherent before.env)
    (h : parse.Input.record before value = ok (.Ok (),after)) : NamesCoherent after.env := by
  unfold parse.Input.record at h
  repeat' (first
    | (guard_cursor_call h inductive.add
       have step := bind_eq_ok h
       clear h
       obtain ⟨⟨status,state⟩, hc, h⟩ := step
       have hf := inductive_add_names_coherent hc (by name_assumption)
       dsimp only at hf)
    | (guard_cursor_call h quotient.add
       have step := bind_eq_ok h
       clear h
       obtain ⟨⟨status,state⟩, hc, h⟩ := step
       have hf := quotient_add_names_coherent hc (by name_assumption)
       dsimp only at hf)
    | (guard_cursor_call h parse.Input.record_loop
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hc, h⟩ := step
       rcases result with ⟨⟩ | ⟨status,state⟩)
    | dependency_step h)
  all_goals first
  | (cases Result.ok_injective h <;> first | assumption | name_assumption)
  | (cases Result.ok_injective h <;>
     exact record_loop_names_coherent _ _ _ _ _ _ (by assumption) hw)

/-- Valid structural components of a decoded term record. -/
def RecordNamesReadable (record : ingest.Record) : Prop :=
  ∀ ix arg part, record = .Name ix arg part → NamePartReadable part

/-- Successful decoded records preserve the name interner through term dispatch, declaration checking and term rewinding. -/
private theorem commit_inner_names_coherent {before after : parse.Input} {record : ingest.Record}
    (hw : NamesCoherent before.env) (hr : RecordNamesReadable record)
    (h : parse.Input.commit_inner before record = ok (.Ok (),after)) : NamesCoherent after.env := by
  unfold parse.Input.commit_inner at h
  obtain ⟨⟨status,state⟩, hc, h⟩ := bind_eq_ok h
  cases status with
  | Err error => simp at h
  | Ok value =>
    have hw' := commit_term_names_coherent hw hr hc
    cases value with
    | none => cases Result.ok_injective h; exact hw'
    | some value =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨result,state'⟩, hr, h⟩ := bind_eq_ok h
      cases result with
      | Err error => simp at h
      | Ok success =>
        cases success
        have hw'' := record_names_coherent hw' hr
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact hw''

/-- Transaction status checks retain canonical names around a successful decoded record. -/
theorem commit_names_coherent {before after : parse.Input} {record : ingest.Record}
    (hw : NamesCoherent before.env) (hr : RecordNamesReadable record)
    (h : parse.Input.commit before record = ok (.Ok (), after)) : NamesCoherent after.env := by
  unfold parse.Input.commit at h
  obtain ⟨ready, _, h⟩ := bind_eq_ok h
  cases ready with
  | Err error => simp at h
  | Ok unit =>
    obtain ⟨⟨verdict, middle⟩, call, h⟩ := bind_eq_ok h
    cases verdict <;> simp [parse.transaction.Input.transaction_result, core.result.Result.is_err, bind_ok] at h
    cases h
    exact commit_inner_names_coherent hw hr call

/-- Actual successful reader operations. Decoded string components carry their UTF-8 representation proof. -/
inductive NameReaderStep : parse.Input → parse.Input → Prop where
  | commit {before after record} : RecordNamesReadable record →
      parse.Input.commit before record = ok (.Ok (),after) → NameReaderStep before after
  | record {before after value} : parse.Input.record before value = ok (.Ok (),after) → NameReaderStep before after
  | fast {before after rest len} : parse.Input.fast_line before rest = ok (some len,after) → NameReaderStep before after
  | declaration {before after decl value theoremFlag} :
      parse.Input.declaration before decl value theoremFlag = ok (.Ok (),after) → NameReaderStep before after
  | submit {before after} : parse.Input.submit before = ok (.Ok (),after) → NameReaderStep before after
  | finish {before after result} : parse.Input.finish before = ok (result,after) → NameReaderStep before after

/-- Reader states obtained from initialization by any finite sequence of successful reader operations. -/
inductive NameReaderReachable : parse.Input → Prop where
  | initial {threads input} : parse.Input.new threads = ok input → NameReaderReachable input
  | step {before after} : NameReaderReachable before → NameReaderStep before after → NameReaderReachable after

/-- Every successful reader operation preserves name-arena, structural-interner and display-map coherence. -/
theorem NameReaderStep.names_coherent {before after} (h : NameReaderStep before after)
    (hw : NamesCoherent before.env) : NamesCoherent after.env := by
  cases h with
  | commit hr h => exact commit_names_coherent hw hr h
  | record h => exact record_names_coherent hw h
  | fast h => exact fast_line_names_coherent hw h
  | declaration h => exact declaration_names_coherent hw h
  | submit h => exact submit_names_coherent hw h
  | finish h => exact finish_env_frame h ▸ hw

/-- All reachable reader states have coherent names, independently of table coverage or source-index freshness. -/
theorem NameReaderReachable.names_coherent {input} (h : NameReaderReachable input) : NamesCoherent input.env := by
  induction h with
  | initial hi => exact input_new_names_coherent hi
  | step _ hs ih => exact hs.names_coherent ih

/-- Structural name handles read injectively at every reachable reader state. -/
theorem NameReaderReachable.names_injective {input} (h : NameReaderReachable input) :
    Levels.NamesInjective input.env.name_keys := h.names_coherent.namesInjective

end
end Kernel.Proof.Reader
