import Proof.Reader.NameRendering
import Proof.Reader.NameFrames
import Proof.Native.LoaderNames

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

namespace Kernel.Proof.Native
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
/-- A successful native-loader record preserves the reader's name-interner
rendering. Name fragments come from the validated UTF-8 source line; private
declaration and group updates do not modify the reader's name arenas. -/
theorem reference_record_names_rendered {before after : native.Reference}
    {doc doc' : json.Document} {line : Str}
    (hw : Reader.NamesCoherent before.input.env) (rendered : Reader.NamesRendered before.input.env) (hs : Reader.StrReadable line)
    (h : native.Reference.record before doc line = ok (after, doc')) :
    Reader.NamesRendered after.input.env := by
  unfold native.Reference.record at h
  obtain ⟨⟨status, parsed⟩, hd, h⟩ := bind_eq_ok h
  cases status with
  | Err error =>
    package_decompose h
    all_goals simp_all
  | Ok record =>
    obtain ⟨⟨status, input⟩, hc, h⟩ := bind_eq_ok h
    cases status with
    | Err error =>
      simp only [core.result.Result.expect] at h
      package_decompose h
      all_goals simp_all
    | Ok value =>
      have hi := Reader.commit_term_names_rendered hw rendered
        (fun ix arg part he => Reader.decode_name_readable hs (he ▸ hd)) hc
      dsimp! only at h
      simp only [bind_ok] at h
      cases value with
      | none =>
        cases Result.ok_injective h
        exact hi
      | some v =>
        package_decompose h
        all_goals exact hi


/-- Every successful native-load record preserves the structural display equation. -/
theorem ReferenceLoadTrace.names_rendered {text : Str} {bytes : Slice U8}
    {before doc start after} (h : ReferenceLoadTrace text bytes before doc start after)
    (hs : Reader.StrReadable text) (hw : Reader.NamesCoherent before.input.env)
    (rendered : Reader.NamesRendered before.input.env) : Reader.NamesRendered after.input.env := by
  induction h with
  | done _ => exact rendered
  | step _ hline hrecord _ _ ih =>
    exact ih (reference_record_names_coherent hw (referenceLine_readable hs hline) hrecord)
      (reference_record_names_rendered hw rendered (referenceLine_readable hs hline) hrecord)

/-- Successful loading of any valid source preserves exact rendering, independent
of Arc ownership choices and private hash-map layouts. -/
theorem reference_load_names_rendered {text : Str} {out : native.Reference}
    (hs : Reader.StrReadable text) (h : native.Reference.load text = ok out) :
    Reader.NamesRendered out.input.env := by
  obtain ⟨threads, input, declarations, groups, doc, bytes, _, hi, _, _, _, _, ht⟩ :=
    reference_load_trace h
  exact ht.names_rendered hs (Reader.input_new_names_coherent hi) (Reader.input_new_names_rendered hi)

end Kernel.Proof.Native
