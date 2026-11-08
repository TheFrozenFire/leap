import Proof.Reader.NameRendering
import Proof.Reader.NameFrames
import Proof.Reader.NameDecoder

open Aeneas Aeneas.Std Result Proof.Fixpoint
namespace Kernel.Proof.Reader
open Spec
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- A successful name record preserves exact display rendering. -/
theorem name_record_names_rendered {before after : parse.Input}
    {ix arg : ingest.Index} {part : ingest.NamePart}
    (hw : NamesCoherent before.env) (rendered : NamesRendered before.env)
    (hp : NamePartReadable part)
    (h : parse.Input.name_record before ix arg part = ok (.Ok (), after)) :
    NamesRendered after.env := by
  unfold parse.Input.name_record at h
  obtain ⟨duplicate, _, h⟩ := bind_eq_ok h
  cases duplicate with
  | true =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp at h
  | false =>
    obtain ⟨result, hlookup, h⟩ := bind_eq_ok h
    cases result with
    | Err error => simp at h
    | Ok parent =>
      cases part with
      | Str text =>
        obtain ⟨decoded, hs⟩ := hp
        obtain ⟨⟨id, environment⟩, hi, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact str_name_rendered hw rendered hs hi
      | Num value =>
        obtain ⟨⟨id, environment⟩, hi, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact num_name_rendered hw rendered hi

/-- Successful term dispatch preserves the structural display-rendering equation. -/
theorem commit_term_names_rendered {before after : parse.Input}
    {record : ingest.Record} {value : Option json.Value}
    (hw : NamesCoherent before.env) (rendered : NamesRendered before.env)
    (hp : ∀ ix arg part, record = .Name ix arg part → NamePartReadable part)
    (h : parse.Input.commit_term before record = ok (.Ok value, after)) :
    NamesRendered after.env := by
  cases record with
  | Name ix arg part =>
    unfold parse.Input.commit_term at h
    obtain ⟨⟨result, state⟩, hn, h⟩ := bind_eq_ok h
    cases result with
    | Err error => simp at h
    | Ok success =>
      cases success
      cases Result.ok_injective h
      exact name_record_names_rendered hw rendered (hp _ _ _ rfl) hn
  | Level ix level =>
    unfold parse.Input.commit_term at h
    obtain ⟨⟨result, state⟩, hl, h⟩ := bind_eq_ok h
    cases result with
    | Err error => simp at h
    | Ok success =>
      cases Result.ok_injective h
      exact level_record_env_frame hl ▸ rendered
  | Expr ix expr =>
    unfold parse.Input.commit_term at h
    obtain ⟨⟨result, state⟩, he, h⟩ := bind_eq_ok h
    cases result with
    | Err error => simp at h
    | Ok success =>
      cases Result.ok_injective h
      exact expr_record_env_frame he ▸ rendered
  | Other v =>
    cases Result.ok_injective h
    exact rendered

/-- Reader initialization establishes exact rendering of every occupied name slot. -/
theorem input_new_names_rendered {threads initial}
    (h : parse.Input.new threads = ok initial) : NamesRendered initial.env := by
  unfold parse.Input.new at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, he, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact environment_new_names_rendered he

end
end Kernel.Proof.Reader

