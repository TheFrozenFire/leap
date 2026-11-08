import Proof.Reader.RenderingRecords
import Proof.Native.LoaderNames

open Aeneas Aeneas.Std Result Proof.Fixpoint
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
