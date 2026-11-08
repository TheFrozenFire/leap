import Proof.Native.LoaderTrace
import Proof.Native.PinnedReading
import Proof.Reader.NameDecoder

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Native

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- A successful native-loader record preserves the reader's name-interner
coherence. Name fragments come from the validated UTF-8 source line; private
declaration and group updates do not modify the reader's name arenas. -/
theorem reference_record_names_coherent {before after : native.Reference}
    {doc doc' : json.Document} {line : Str}
    (hw : Reader.NamesCoherent before.input.env) (hs : Reader.StrReadable line)
    (h : native.Reference.record before doc line = ok (after, doc')) :
    Reader.NamesCoherent after.input.env := by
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
      have hi := Reader.commit_term_names_coherent hw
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

/-- Every extracted native-loader line is a valid string slice of its source. -/
theorem referenceLine_readable {text : Str} {bytes : Slice U8} {start line stop}
    (hs : Reader.StrReadable text) (h : referenceLine text bytes start = ok (line, stop)) :
    Reader.StrReadable line := by
  unfold referenceLine at h
  package_decompose h
  all_goals apply Reader.str_index_readable hs; assumption

/-- The native loader preserves name coherence along its exact record trace. -/
theorem ReferenceLoadTrace.names_coherent {text : Str} {bytes : Slice U8}
    {before doc start after} (h : ReferenceLoadTrace text bytes before doc start after)
    (hs : Reader.StrReadable text) (hw : Reader.NamesCoherent before.input.env) :
    Reader.NamesCoherent after.input.env := by
  induction h with
  | done _ => exact hw
  | step _ hline hrecord _ _ ih =>
    exact ih (reference_record_names_coherent hw (referenceLine_readable hs hline) hrecord)

/-- Any successful native reference load of a valid source string has coherent
name arenas and interners, independently of private declaration-map layout. -/
theorem reference_load_names_coherent {text : Str} {out : native.Reference}
    (hs : Reader.StrReadable text) (h : native.Reference.load text = ok out) :
    Reader.NamesCoherent out.input.env := by
  obtain ⟨threads, input, declarations, groups, doc, bytes, _, hi, _, _, _, _, ht⟩ :=
    reference_load_trace h
  exact ht.names_coherent hs (Reader.input_new_names_coherent hi)

/-- Each embedded version source is a literal UTF-8 string from the binary's
immutable reference table. -/
theorem ReferenceVersion.source_readable (version : ReferenceVersion) :
    Reader.StrReadable version.source := by
  cases version <;> unfold ReferenceVersion.source ReferenceVersion.slot native.REFERENCES
  all_goals exact Reader.literal_readable _

/-- A version's successful fixed loader witness has the reader's structural
name coherence, without a separate fixed-data coherence assumption. -/
theorem VersionReading.names_coherent {version : ReferenceVersion} (pins : VersionReading version) :
    Reader.NamesCoherent pins.reference.input.env :=
  reference_load_names_coherent version.source_readable pins.loaded

end Kernel.Proof.Native
