import Proof.Reader.NaturalJson
import Proof.Reader.Cursor

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Reader

open Spec

noncomputable section

/-- A cursor transition consumes exactly the UTF-8 encoding of a bounded character span. -/
structure CursorEncoding (before after : ingest.Exact) (chars : List Char) : Prop where
  bytes : after.bytes = before.bytes
  monotone : before.at.val ≤ after.at.val
  bound : after.at.val ≤ before.bytes.val.length
  encoding : before.bytes.val.slice before.at.val after.at.val = jsonUtf8 chars

/-- An empty cursor transition consumes the empty spelling. -/
theorem CursorEncoding.refl (cursor : ingest.Exact) (hb : cursor.at.val ≤ cursor.bytes.val.length) :
    CursorEncoding cursor cursor [] := by
  exact ⟨rfl, by omega, hb, by simp [List.slice]⟩

/-- Adjacent cursor transitions concatenate their complete source spellings. -/
theorem CursorEncoding.trans {a b c : ingest.Exact} {left right : List Char}
    (hl : CursorEncoding a b left) (hr : CursorEncoding b c right) :
    CursorEncoding a c (left ++ right) := by
  refine ⟨hr.bytes.trans hl.bytes, hl.monotone.trans hr.monotone, ?_, ?_⟩
  · simpa only [hl.bytes] using hr.bound
  · rw [json_interval_join a.bytes hl.monotone hr.monotone, hl.encoding,
      ← hl.bytes, hr.encoding, jsonUtf8_append]

/-- Literal recognition exposes its full exact source spelling. -/
theorem literal_encoding {before after : ingest.Exact} {word : Slice U8} {chars : List Char}
    (hw : word.val = jsonUtf8 chars)
    (h : ingest.Exact.literal before word = ok (some (), after)) :
    CursorEncoding before after chars := by
  obtain ⟨hb, hs, he, _, hc⟩ := literal_result h
  exact ⟨hb, hs, he, hc.trans hw⟩

/-- Every successful numeric cursor supplies its exact JSON spelling and mathematical natural. -/
theorem natural_encoding {before after : ingest.Exact} {value : U64}
    (h : ingest.Exact.natural before = ok (some value, after)) :
    ∃ text, CursorEncoding before after text.toList ∧
      JsonText text.toList (.number text) ∧ (RecordJson.number text).nat = some value.val := by
  obtain ⟨len, hbytes, hat, hr, hpos, _⟩ := natural_source h
  obtain ⟨text, henc, hjson, hn⟩ := natural_json h
  refine ⟨text, ⟨hbytes, by omega, ?_, henc⟩, hjson, hn⟩
  have hb := hr.1
  simp only [List.length_drop] at hb
  omega

end
end Kernel.Proof.Reader
