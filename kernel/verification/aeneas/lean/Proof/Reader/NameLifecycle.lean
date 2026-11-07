import Proof.Reader.NameFrames
import Proof.Terms.Arena

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- Declaration insertion changes only declaration storage and preserves canonical names. -/
theorem environment_insert_names_coherent {before after : env.Environment} {decl result}
    (hw : NamesCoherent before)
    (h : env.Environment.insert before decl = ok (result, after)) : NamesCoherent after := by
  unfold env.Environment.insert at h
  repeat' dependency_step h
  all_goals
    cases Result.ok_injective h
    exact hw.congr rfl rfl (fun _ => rfl) (fun _ => rfl)

/-- A worker snapshot leaves the parser's name interner intact, including all frozen arena slots. -/
theorem snapshot_names_coherent {before snapshot after : env.Environment}
    (hw : NamesCoherent before)
    (h : env.Environment.snapshot_for_checking before = ok (snapshot, after)) : NamesCoherent after := by
  unfold env.Environment.snapshot_for_checking at h
  obtain ⟨⟨_, names⟩, hn, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, keys⟩, hk, h⟩ := bind_eq_ok h
  repeat' dependency_step h
  all_goals
    cases Result.ok_injective h
    exact hw.congr (Terms.arena_freeze hk) (Terms.arena_freeze hn) (fun _ => rfl) (fun _ => rfl)

/-- Joining workers preserves the complete reader environment. -/
theorem finish_env_frame {before after : parse.Input} {result}
    (h : parse.Input.finish before = ok (result, after)) : after.env = before.env := by
  rw [Shell.finish_spec] at h
  unfold Shell.finishModel at h
  repeat' dependency_step h
  all_goals cases Result.ok_injective h; rfl

/-- Batch preparation preserves the parser's canonical structural names. -/
theorem prepare_names_coherent {before : parse.Input} {batch : Shell.Batch}
    (hw : NamesCoherent before.env) (h : Shell.prepare before = ok batch) :
    NamesCoherent batch.input.env := by
  unfold Shell.prepare at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨snapshot, environment⟩, he, h⟩ := bind_eq_ok h
  have hw' := snapshot_names_coherent hw he
  repeat' dependency_step h
  all_goals
    cases Result.ok_injective h
    exact hw'

/-- Successful batch submission retains the parser's coherent interner. Worker views need no interning map. -/
theorem submit_names_coherent {before after : parse.Input}
    (hw : NamesCoherent before.env)
    (h : parse.Input.submit before = ok (.Ok (), after)) : NamesCoherent after.env := by
  obtain ⟨spawn, hspawn, hsubmit⟩ := Shell.submit_spec
  rw [hsubmit] at h
  unfold Shell.submitModel at h
  obtain ⟨⟨result, state⟩, hf, h⟩ := bind_eq_ok h
  have hw' : NamesCoherent state.env := finish_env_frame hf ▸ hw
  cases result with
  | Err error => simp at h
  | Ok success =>
    cases success
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    split at h
    · cases Result.ok_injective h; exact hw'
    · obtain ⟨batch, hb, h⟩ := bind_eq_ok h
      have hwb := prepare_names_coherent hw' hb
      rcases hspawn batch with ⟨handles, _, hs⟩ | ⟨error, state, hs⟩
      · rw [hs] at h
        cases Result.ok_injective h
        exact hwb
      · rw [hs] at h
        simp at h

/-- The success component of a returned submission preserves the parser's interner. -/
theorem submit_result_names_coherent {before : parse.Input} {result : core.result.Result Unit error_ast.Error × parse.Input}
    (hw : NamesCoherent before.env) (h : parse.Input.submit before = ok result) :
    result.1 = .Ok () → NamesCoherent result.2.env := by
  intro hs
  cases result with
  | mk status after =>
    dsimp only at hs ⊢
    subst status
    exact submit_names_coherent hw h

/-- Every successful plain declaration record preserves canonical structural names, including batch submission. -/
theorem declaration_names_coherent {before after : parse.Input} {decl value theoremFlag}
    (hw : NamesCoherent before.env)
    (h : parse.Input.declaration before decl value theoremFlag = ok (.Ok (), after)) :
    NamesCoherent after.env := by
  unfold parse.Input.declaration at h
  repeat' (first
    | dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    | simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at h
    | (simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h; done)
    | (guard_cursor_call h parse.Input.check_dependencies
       have step := bind_eq_ok h
       clear h
       obtain ⟨⟨result, state⟩, hc, h⟩ := step
       rw [check_dependencies_frame hc] at h)
    | (guard_cursor_call h env.Environment.insert
       have step := bind_eq_ok h
       clear h
       obtain ⟨⟨result, environment⟩, hi, h⟩ := step
       have hw' := environment_insert_names_coherent hw hi)
    | (guard_cursor_call h parse.Input.submit
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hs, h⟩ := step
       have hws := submit_result_names_coherent (h := hs) (by assumption))
    | dependency_step h)
  all_goals
    have he := Result.ok_injective h
    have henv := congrArg (fun pair => pair.2.env) he
    rw [← henv]
    first
    | assumption
    | (apply hws
       first
       | exact congrArg Prod.fst he
       | (have hs : ∃ u : Unit, result.1 = .Ok u := ⟨_, by assumption⟩
          obtain ⟨⟨⟩, hs⟩ := hs
          exact hs))

/-- Every successful ordinary constant record preserves structural interning, including immediate batch submission. -/
theorem constant_names_coherent {before after : parse.Input} {value constant}
    (hw : NamesCoherent before.env)
    (h : parse.Input.constant before value constant = ok (.Ok (), after)) :
    NamesCoherent after.env := by
  unfold parse.Input.constant at h
  repeat' (first
    | exact declaration_names_coherent hw h
    | (simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h; done)
    | dependency_step h)

end
end Kernel.Proof.Reader
