import Proof.Native.LoaderTrace
import Proof.Native.FixedDocument

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Native

/-- Exact successful record updates checked against the common empty scratch
document. The returned document is retained in each transition's evidence;
independence of incoming scratch state permits composition. -/
inductive FixedRecordTrace : List Str → native.Reference → native.Reference → Prop where
  | nil {reference} : FixedRecordTrace [] reference reference
  | cons {line lines before after doc out} :
      native.Reference.record before FixedData.document line = ok (after, doc) →
      FixedRecordTrace lines after out → FixedRecordTrace (line :: lines) before out

/-- Independently checked record chunks compose in their exact source order. -/
theorem FixedRecordTrace.append {left right before middle after}
    (hl : FixedRecordTrace left before middle) (hr : FixedRecordTrace right middle after) :
    FixedRecordTrace (left ++ right) before after := by
  induction hl with
  | nil => exact hr
  | cons h _ ih => exact .cons h (ih hr)

/-- The fixed source's line extraction and offsets, separate from the loader's
private-map updates. Every byte boundary is checked against `referenceLine`,
and completion requires the generated loop's exact terminal condition. -/
inductive FixedLineLayout (text : Str) (bytes : Slice U8) : List Str → Usize → Prop where
  | nil {start} : ¬ start < Slice.len bytes → FixedLineLayout text bytes [] start
  | cons {line lines start stop next} :
      start < Slice.len bytes → referenceLine text bytes start = ok (line, stop) →
      stop + 1#usize = ok next → FixedLineLayout text bytes lines next →
      FixedLineLayout text bytes (line :: lines) start

/-- Checked line data and checked record chunks establish an execution of the
actual generated loader for every incoming JSON scratch document. -/
theorem FixedLineLayout.realizes {text bytes lines start before after}
    (layout : FixedLineLayout text bytes lines start)
    (records : FixedRecordTrace lines before after) (doc : json.Document) :
    native.Reference.load_loop text before doc bytes start = ok after := by
  induction layout generalizing before after doc with
  | nil h =>
    cases records
    rw [reference_load_loop_step]
    simp only [h, ↓reduceIte]
  | cons hstart hline hnext _ ih =>
    cases records with
    | cons hrecord tail =>
      rw [reference_load_loop_step]
      simp only [hstart, ↓reduceIte, hline, bind_ok]
      dsimp! only
      rw [record_document_independent _ doc FixedData.document, hrecord]
      simp only [bind_ok, hnext]
      exact ih tail _

/-- A fixed source certificate starts at the generated initial private maps,
uses the exact source bytes, and proves the top-level loader result. -/
theorem fixed_load_of_records {text bytes lines after} {input : parse.Input}
    (hinput : parse.Input.new FixedData.threads = ok input)
    (hbytes : core.str.Str.as_bytes text = ok bytes)
    (layout : FixedLineLayout text bytes lines 0#usize)
    (records : FixedRecordTrace lines (FixedData.initial input) after) :
    native.Reference.load text = ok after := by
  rw [FixedData.load_initial, hinput, bind_ok, hbytes, bind_ok]
  exact layout.realizes records FixedData.document

end Kernel.Proof.Native
