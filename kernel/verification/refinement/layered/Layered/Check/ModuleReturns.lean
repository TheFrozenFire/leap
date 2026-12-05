import LeapRefinement.EndStatement.ModuleGraph
import Layered.Check.ModulePayloadReads
import Layered.Check.ModuleSectionWrites

/-! # Artifact bind and decoder witnesses at returned calls -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel
open Leap.EndStatement ModuleWire

namespace Layered.Check.ModuleCodec

/-- The guarded commit runs the writer at the receiver and compound handle
selected from the call's pre-state. -/
theorem writer_binds_at_return {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} (run : ModuleExec I p) (w : Product p) :
    ∃ before after pair module sec,
      w.before = some before ∧ w.after = some after ∧
      p[w.event].pre.pairs w.value.pair = some pair ∧ w.value.arg.AtABI module ∧
      parse.Input.ensure_publishes before = .ok (.Ok ()) ∧
      w.value.bytes = bytesAtReturn sec.bytes ∧ w.value.digest = digestAtReturn sec.hash ∧
      Nonempty (WriterBinds I.dictionary I.hasher before after pair module (abiProvenance w.value.tag) sec) := by
  obtain ⟨before, after, pair, module, sec, pre, post, pairAt, argAt, guard, written, bytes, digest, _, _⟩ :=
    w.commit_at run
  exact ⟨before, after, pair, module, sec, pre, post, pairAt, argAt, guard, bytes, digest, writer_binds written⟩

/-- The import witnesses use the bytes at the event and the actual mutable
receiver returned after closing the two temporary marks. -/
theorem reader_binds_at_return {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} (run : ModuleExec I p) (a : Acq p) :
    ∃ before after module fits tag,
      a.before = some before ∧ a.after = some after ∧ a.value.arg.AtABI module ∧
      a.value.tag = provenanceAtReturn tag ∧
      Nonempty (ReaderBinds I.dictionary I.hasher before after module (abiBytes a.value.bytes fits)
        (abiDigest a.value.expected) tag) := by
  obtain ⟨before, after, module, fits, tag, pre, post, argAt, read, tagAt⟩ := a.import_at run
  exact ⟨before, after, module, fits, tag, pre, post, argAt, tagAt, reader_binds read⟩

theorem receiver_decodes_at_return {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} (run : ModuleExec I p) (a : Acq p) :
    ∃ records : SectionRecords, decodeSection a.value.bytes = some records := by
  obtain ⟨_, _, _, fits, _, _, _, _, _, ⟨call⟩⟩ := reader_binds_at_return run a
  have bytesAt : (abiBytes a.value.bytes fits).val.map (fun b => UInt8.ofNat b.val) =
      a.value.bytes := by
    rw [abiBytes, abiSlice, Slice.from_val, List.map_map]
    conv_rhs => rw [← List.map_id a.value.bytes]
    apply List.map_congr_left
    intro byte _
    change UInt8.ofNat byte.toNat = byte
    exact UInt8.ofNat_toNat
  simpa only [bytesAt] using call.decoded_section

end Layered.Check.ModuleCodec
