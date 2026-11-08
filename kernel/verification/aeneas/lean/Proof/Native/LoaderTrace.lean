import Proof.Native.PackageTrace

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Native

/-- The generated loader's exact line extraction, including CRLF stripping
only before an encountered newline and preservation of the final line. The
second component is the original line end before stripping. -/
noncomputable def referenceLine (text : Str) (bytes : Slice U8) (start : Usize) : Result (Str × Usize) := do
  let stop ← native.line_end bytes start
  let choice : Sum Unit Str ←
    if stop < Slice.len bytes then do
      let choice' ←
        if stop > start then do
          let previous ← stop - 1#usize
          let byte ← Slice.index_usize bytes previous
          if byte = 13#u8 then do
            let line ← Str.Insts.CoreOpsIndexIndex.index
              core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr text
              {start, «end» := previous}
            ok (Sum.inr line)
          else ok (Sum.inl ())
        else ok (Sum.inl ())
      match choice' with
      | .inl _ => ok (.inl ())
      | .inr _ => ok choice'
    else ok (Sum.inl ())
  let line ←
    match choice with
    | .inl _ =>
      Str.Insts.CoreOpsIndexIndex.index
        core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr text {start, «end» := stop}
    | .inr line => ok line
  ok (line, stop)

/-- Exact finite record transitions of the generated native reference loader.
Every step retains the source slice, parser-document state and line boundary;
the terminal state is reached only beyond the source byte length. -/
inductive ReferenceLoadTrace (text : Str) (bytes : Slice U8) :
    native.Reference → json.Document → Usize → native.Reference → Prop where
  | done {reference doc start} : ¬ start < Slice.len bytes →
      ReferenceLoadTrace text bytes reference doc start reference
  | step {before doc start line stop after doc' next out} :
      start < Slice.len bytes → referenceLine text bytes start = ok (line, stop) →
      native.Reference.record before doc line = ok (after, doc') →
      stop + 1#usize = ok next →
      ReferenceLoadTrace text bytes after doc' next out →
      ReferenceLoadTrace text bytes before doc start out

/-- Every returning generated loader loop has an exact finite trace of its
source-line extractions and successful private-map record updates. -/
theorem reference_load_loop_trace (text : Str) (bytes : Slice U8) :
    ∀ reference doc start out,
      native.Reference.load_loop text reference doc bytes start = ok out →
      ReferenceLoadTrace text bytes reference doc start out := by
  partial_induct native.Reference.load_loop
  intro rec ih reference doc start out h
  dsimp only at h
  split at h
  · rename_i hstart
    have factored : (do
        let (line, stop) ← referenceLine text bytes start
        let (after, doc') ← native.Reference.record reference doc line
        let next ← stop + 1#usize
        rec after doc' next) = ok out := by
      simp only [referenceLine, Aeneas.Std.bind_assoc, bind_ok]
      dsimp! only
      exact h
    obtain ⟨⟨line, stop⟩, hl, h⟩ := bind_eq_ok factored
    obtain ⟨⟨after, doc'⟩, hr, h⟩ := bind_eq_ok h
    obtain ⟨next, hn, h⟩ := bind_eq_ok h
    exact .step hstart hl hr hn (ih _ _ _ _ h)
  · cases Result.ok_injective h
    exact .done (by assumption)

/-- The generated loop factors through the exact line operation used by its
finite certificates. -/
theorem reference_load_loop_step (text : Str) (reference : native.Reference)
    (doc : json.Document) (bytes : Slice U8) (start : Usize) :
    native.Reference.load_loop text reference doc bytes start =
      (if start < Slice.len bytes then do
        let (line, stop) ← referenceLine text bytes start
        let (after, doc') ← native.Reference.record reference doc line
        let next ← stop + 1#usize
        native.Reference.load_loop text after doc' bytes next
      else ok reference) := by
  rw [native.Reference.load_loop]
  simp only [referenceLine, Aeneas.Std.bind_assoc, bind_ok]
  dsimp! only
  rfl

/-- A checked finite record trace proves the generated loop's successful
result, so fixed certificates establish execution rather than only describe
an execution already assumed to return. -/
theorem ReferenceLoadTrace.realizes {text : Str} {bytes : Slice U8}
    {before doc start after} (h : ReferenceLoadTrace text bytes before doc start after) :
    native.Reference.load_loop text before doc bytes start = ok after := by
  induction h with
  | done h =>
    rw [reference_load_loop_step]
    simp only [h, ↓reduceIte]
  | step hstart hline hrecord hnext _ ih =>
    rw [reference_load_loop_step]
    simp only [hstart, ↓reduceIte, hline, bind_ok]
    dsimp! only
    simp only [hrecord, bind_ok, hnext]
    exact ih

/-- A successful top-level load starts from the generated fresh input and
empty private maps and follows the exact byte slices of the supplied source.
This is the refinement interface for checked fixed-source layout data. -/
theorem reference_load_trace {text : Str} {out : native.Reference}
    (h : native.Reference.load text = ok out) :
    ∃ threads input declarations groups doc bytes,
      core.num.nonzero.NonZeroUsizeNonZeroUsizeInner.MIN = ok threads ∧
      parse.Input.new threads = ok input ∧
      std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
        U32 env.Decl rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = ok declarations ∧
      std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
        U32 (alloc.vec.Vec U32) rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = ok groups ∧
      json.Document.Insts.CoreDefaultDefault.default = ok doc ∧
      core.str.Str.as_bytes text = ok bytes ∧
      ReferenceLoadTrace text bytes ⟨input, declarations, groups⟩ doc 0#usize out := by
  unfold native.Reference.load at h
  obtain ⟨threads, ht, h⟩ := bind_eq_ok h
  obtain ⟨input, hi, h⟩ := bind_eq_ok h
  obtain ⟨declarations, hd, h⟩ := bind_eq_ok h
  obtain ⟨groups, hg, h⟩ := bind_eq_ok h
  obtain ⟨doc, hj, h⟩ := bind_eq_ok h
  obtain ⟨bytes, hb, h⟩ := bind_eq_ok h
  exact ⟨threads, input, declarations, groups, doc, bytes, ht, hi, hd, hg, hj, hb,
    reference_load_loop_trace text bytes _ _ _ _ h⟩

end Kernel.Proof.Native
