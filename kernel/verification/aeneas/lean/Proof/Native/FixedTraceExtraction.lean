import Proof.Native.SourceLayout

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Native

/-- A successful generated loop follows every record of its checked fixed
layout. Each transition is stated with the common empty scratch document;
its returned document is retained by the exact transition equality. -/
theorem FixedLineLayout.records_of_result {text bytes lines start before after}
    (layout : FixedLineLayout text bytes lines start) (doc : json.Document)
    (h : native.Reference.load_loop text before doc bytes start = ok after) :
    FixedRecordTrace lines before after := by
  induction layout generalizing before after doc with
  | nil hstop =>
    rw [reference_load_loop_step] at h
    simp only [hstop, ↓reduceIte] at h
    cases Result.ok_injective h
    exact .nil
  | cons hstart hline hnext _ ih =>
    rw [reference_load_loop_step] at h
    simp only [hstart, ↓reduceIte, hline, bind_ok] at h
    dsimp! only at h
    obtain ⟨⟨next, parsed⟩, hrecord, h⟩ := Proof.Fixpoint.bind_eq_ok h
    simp only [hnext, bind_ok] at h
    exact .cons ((record_document_independent _ FixedData.document doc _).trans hrecord)
      (ih parsed h)

/-- Fixed line certificates characterize successful generated loading by
exact record transitions, without asking a client to re-evaluate the scanner. -/
theorem FixedLineLayout.result_iff {text bytes lines start before after}
    (layout : FixedLineLayout text bytes lines start) (doc : json.Document) :
    native.Reference.load_loop text before doc bytes start = ok after ↔
      FixedRecordTrace lines before after :=
  ⟨layout.records_of_result doc, fun records => layout.realizes records doc⟩

/-- The source tree's checked printable records supply the generated loader's
complete line layout at the source's original zero byte offset. -/
theorem fixed_tree_layout {tree : SourceTree} (h : tree.printable = true)
    (hb : tree.byteCount ≤ 4294967294) :
    FixedLineLayout (toStr tree.text) (toStr tree.text) tree.rustLines 0#usize := by
  have hb' : tree.byteCount ≤ 4294967295 := by omega
  have hsize : (toStr tree.text).val.length < Usize.max := by
    have hfit : tree.text.toByteArray.size ≤ U32.max := by
      apply FixedEval.string_bound _ tree.byteCount hb'
      exact (ascii_string_size (tree.printable_ascii h)).trans tree.characters_length
    have hcount : (toStr tree.text).val.length = tree.byteCount := by
      rw [SourceTree.text, bounded_literal_bytes hfit,
        ascii_utf8_length (tree.printable_ascii h)]
      exact tree.characters_length
    rw [hcount]
    have hmax := FixedEval.portable_bound (n := 4294967295) (by decide)
    omega
  have layout := fixed_layout _ _ hsize (tree.rustLines_valid h hb')
    (tree.rustLines_bytes h hb')
  have hbytes : Slice.from (toStr tree.text).val (toStr tree.text).property =
      ((toStr tree.text : Str) : Slice U8) := (Slice.eq_iff _ _).mpr (by simp only [Slice.from_val])
  rw [hbytes] at layout
  exact layout

/-- A successful embedded load has exactly the checked source's record
transitions. This permits private-map and reading certificates to reason from
authorization's actual successful execution without computing scratch states. -/
theorem fixed_records_of_load {version : ReferenceVersion} (source : FixedSource version)
    (h : source.tree.printable = true) (hb : source.tree.byteCount ≤ 4294967294)
    {after : native.Reference} (loaded : native.Reference.load version.source = ok after) :
    ∃ input, parse.Input.new FixedData.threads = ok input ∧
      FixedRecordTrace source.tree.rustLines (FixedData.initial input) after := by
  rw [source.exactBytes, FixedData.load_initial] at loaded
  obtain ⟨input, hinput, loaded⟩ := Proof.Fixpoint.bind_eq_ok loaded
  refine ⟨input, hinput, ?_⟩
  obtain ⟨bytes, hbytes, loaded⟩ := Proof.Fixpoint.bind_eq_ok loaded
  have he : ((toStr source.tree.text : Str) : Slice U8) = bytes :=
    Result.ok_injective hbytes
  subst bytes
  apply (fixed_tree_layout h hb).records_of_result FixedData.document
  exact loaded

/-- The complete checked source certificate reduces embedded loading exactly
to record updates. It retains the actual generated declaration and group maps. -/
theorem fixed_load_iff_records {version : ReferenceVersion} (source : FixedSource version)
    (h : source.tree.printable = true) (hb : source.tree.byteCount ≤ 4294967294)
    {after : native.Reference} :
    native.Reference.load version.source = ok after ↔
      ∃ input, parse.Input.new FixedData.threads = ok input ∧
        FixedRecordTrace source.tree.rustLines (FixedData.initial input) after :=
  ⟨fixed_records_of_load source h hb, fun ⟨_, hinput, records⟩ =>
    fixed_load_of_tree source h hb hinput records⟩

end Kernel.Proof.Native
