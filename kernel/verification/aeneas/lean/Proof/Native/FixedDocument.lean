import Proof.Native.FixedInitial

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Native

/-- JSON parsing clears all scratch vectors before reading the source. Its
complete result is independent of the incoming document, including errors. -/
theorem parse_document_independent (a b : json.Document) (text : Str) :
    json.Document.parse a text = json.Document.parse b text := by
  simp only [json.Document.parse, alloc.vec.Vec.clear, bind_ok]

/-- Source decoding depends on the source bytes and not the incoming scratch
document. The returned document is the parser's exact freshly built state. -/
theorem decode_document_independent (a b : json.Document) (text : Str) :
    ingest.decode a text = ingest.decode b text := by
  unfold ingest.decode
  rw [parse_document_independent a b]

/-- Every native loader record can be checked against the common empty
scratch document. The equality preserves both returned reference and document. -/
theorem record_document_independent (reference : native.Reference) (a b : json.Document)
    (text : Str) : native.Reference.record reference a text = native.Reference.record reference b text := by
  unfold native.Reference.record
  rw [decode_document_independent a b]

end Kernel.Proof.Native
