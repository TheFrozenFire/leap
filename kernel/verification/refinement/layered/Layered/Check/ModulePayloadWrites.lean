import Layered.Check.ModuleDeclarationReads
import Layered.Check.ModuleDirectoryWrites

/-! # Payload names and declaration headers emitted by the artifact writer -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (slice_index_val usize_wrapping_succ_val)
open Leap.EndStatement.ModuleWire

namespace Layered.Check.ModuleCodec

private abbrev Writer := parse.artifact.wire.Writer
private abbrev Encoder := parse.artifact.arena.Encoder
private abbrev WireOperand := parse.artifact.wire.Row

/-- Each vector entry records its selected name or declaration and the actual
encoder used to write its reference. -/
inductive PayloadNameWrites (declarations : Bool) :
    Writer → Encoder → List U32 → List WireOperand → Writer → Encoder → Prop
  | nil {writer encoder} : PayloadNameWrites declarations writer encoder [] [] writer encoder
  | cons {writer encoder key keys row records middle next final output}
      (selected : (if declarations then encoder.declaration key else encoder.name key) =
        ok (.Ok row, next))
      (written : writer.row row = ok middle)
      (rest : PayloadNameWrites declarations middle next keys records final output) :
    PayloadNameWrites declarations writer encoder (key :: keys) (row :: records) final output

private abbrev NameWriteReturn :=
  (core.result.Result Unit (error_ast.Error error.Diagnostic) × Writer × Encoder) ⊕ (Writer × Encoder)

private def nameWriteResult (declarations : Bool) (writer : Writer)
    (encoder : Encoder) (keys : List U32) : NameWriteReturn → Prop
  | .inl (.Err _, _, _) => True
  | .inl (.Ok _, _, _) => False
  | .inr (final, output) => ∃ records, PayloadNameWrites declarations writer encoder keys records final output

local macro "open_name_write " h:ident : tactic => `(tactic|
  (try dsimp! only at $h:ident
   try simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at $h:ident
   try dsimp! only at $h:ident))

private theorem write_names_loop_fields (keys : Slice U32) :
    ∀ writer encoder declarations i saved returned,
      parse.artifact.decls.write_names_loop keys writer encoder declarations i saved = ok returned →
      nameWriteResult declarations writer encoder (keys.val.drop i.val) returned := by
  partial_induct parse.artifact.decls.write_names_loop
  intro loop ih writer encoder declarations i saved returned call
  dsimp only at call
  split at call
  · rename_i more
    obtain ⟨key, indexed, call⟩ := bind_eq_ok call
    have indexed := slice_index_val indexed
    obtain ⟨selection, selected, call⟩ := bind_eq_ok call
    have selectedFields : ∀ after row, selection = .inl (after, row) →
        (if declarations then encoder.declaration key else encoder.name key) = ok (.Ok row, after) := by
      intro after row same
      rw [same] at selected
      split at selected <;> rename_i mode
      all_goals
        obtain ⟨⟨status, next⟩, lookup, selected⟩ := bind_eq_ok selected
        cases status with
        | Err _ => cases Result.ok_injective selected
        | Ok actual =>
          have equal := Sum.inl.inj (Result.ok_injective selected)
          cases equal
          simpa [mode] using lookup
    cases selection with
    | inr stopped =>
      rcases stopped with ⟨status, _⟩
      cases status with
      | Err _ =>
        open_name_write call
        cases Result.ok_injective call
        trivial
      | Ok _ =>
        exfalso
        split at selected
        all_goals
          obtain ⟨⟨status, after⟩, _, selected⟩ := bind_eq_ok selected
          cases status <;> cases Result.ok_injective selected
    | inl pair =>
      rcases pair with ⟨next, row⟩
      open_name_write call
      obtain ⟨middle, written, call⟩ := bind_eq_ok call
      have following := ih middle next declarations (i.wrapping_add 1#usize) saved returned call
      cases returned with
      | inl stopped =>
        rcases stopped with ⟨status, _, _⟩
        cases status <;> exact following
      | inr accepted =>
        rcases accepted with ⟨final, output⟩
        obtain ⟨within, picked⟩ := indexed
        have step := usize_wrapping_succ_val i within keys.property
        obtain ⟨records, rest⟩ := following
        rw [step] at rest
        unfold nameWriteResult
        rw [List.drop_eq_getElem_cons within, ← picked]
        exact ⟨row :: records, .cons (selectedFields next row rfl) written rest⟩
  · rename_i done
    cases Result.ok_injective call
    have past : keys.val.length ≤ i.val := by simpa only [Slice.len_val] using Nat.le_of_not_gt done
    unfold nameWriteResult
    rw [List.drop_eq_nil_of_le past]
    exact ⟨[], .nil⟩

private theorem PayloadNameWrites.decoded {declarations writer encoder keys records final output}
    (trace : PayloadNameWrites declarations writer encoder keys records final output) :
    ∃ emitted : WireBytes,
      writerBytes final = writerBytes writer ++ emitted ∧
      emitted.length = 8 * keys.length ∧
      ∀ suffix, reads (readMany keys.length readRow) (emitted ++ suffix) (records.map wireRow) suffix := by
  induction trace with
  | nil => exact ⟨[], by simp, rfl, fun _ => rfl⟩
  | @cons writer encoder key keys row records middle next final output _ written _ ih =>
    obtain ⟨rest, restEq, restLen, decodeRest⟩ := ih
    let rowBytes := (writerBytes middle).drop (writerBytes writer).length
    have rowEq : writerBytes middle = writerBytes writer ++ rowBytes := by
      simp only [rowBytes, writerBytes, write_row_bytes written, List.map_append, List.drop_left]
    refine ⟨rowBytes ++ rest, ?_, ?_, ?_⟩
    · simp only [restEq, rowEq, List.append_assoc]
    · have rowLen : rowBytes.length = 8 := by simp [rowBytes, writerBytes, write_row_bytes written]
      simp only [List.length_append, List.length_cons, rowLen, restLen]
      omega
    · intro suffix
      have rowRead := readRow_of_raw (writer_row_fields written (rest ++ suffix))
      have tailRead := decodeRest suffix
      simp only [reads] at rowRead tailRead
      simp [reads, readMany, Bind.bind, StateT.bind, Pure.pure, StateT.pure, List.append_assoc,
        rowBytes, rowRead, tailRead]

/-- The counted name vector uses the exact input list and the qualifying mode
selected by the writer. -/
theorem write_payload_names {writer final : Writer} {encoder output : Encoder}
    {keys : Slice U32} {declarations : Bool}
    (call : parse.artifact.decls.write_names writer keys encoder declarations = ok (.Ok (), final, output)) :
    ∃ (counted : Writer) (records : List WireOperand) (emitted : WireBytes),
      writer.count (Slice.len keys) = ok (.Ok (), counted) ∧
      PayloadNameWrites declarations counted encoder keys.val records final output ∧
      writerBytes final = writerBytes writer ++ emitted ∧
      ∀ suffix, reads (readVec 8 readRow) (emitted ++ suffix) (records.map wireRow) suffix := by
  unfold parse.artifact.decls.write_names at call
  obtain ⟨⟨status, counted⟩, countAt, call⟩ := bind_eq_ok call
  cases status with
  | Err _ => cases Result.ok_injective call
  | Ok _ =>
    obtain ⟨returned, loop, call⟩ := bind_eq_ok call
    have observed := write_names_loop_fields keys counted encoder declarations 0#usize encoder.input returned loop
    cases returned with
    | inl stopped =>
      cases Result.ok_injective call
      exact observed.elim
    | inr succeeded =>
      rcases succeeded with ⟨final', output'⟩
      cases Result.ok_injective call
      obtain ⟨records, trace⟩ := observed
      simp only [show (0#usize).val = 0 from rfl, List.drop_zero] at trace
      obtain ⟨rest, restEq, restLen, decodeRest⟩ := trace.decoded
      obtain ⟨word, narrowed, wordAt⟩ := written_count_word countAt
      let prefixBytes := (writerBytes counted).drop (writerBytes writer).length
      have countEq : writerBytes counted = writerBytes writer ++ prefixBytes := by
        simp only [prefixBytes, writerBytes, write_u32_bytes wordAt, List.map_append, List.drop_left]
      have wordValue : word.val = keys.val.length := by
        simpa only [Slice.len_val] using index32_value narrowed
      refine ⟨counted, records, prefixBytes ++ rest, countAt, trace, by simp only [restEq, countEq, List.append_assoc], ?_⟩
      intro suffix
      have wordRead := writer_u32_fields wordAt (rest ++ suffix)
      have restRead := decodeRest suffix
      simp only [reads, wordValue] at wordRead restRead
      have enough : keys.val.length ≤ (rest.length + suffix.length) / 8 := by
        rw [restLen]
        omega
      simp [reads, readVec, readCount, Bind.bind, StateT.bind, List.append_assoc,
        prefixBytes, wordRead, restRead, enough, guard]

/-- A successful payload write emits both flags, the ordered parameter
operands and the materialized type reference before its kind and identity. -/
theorem write_declaration_header {encoder final : Encoder} {writer output : Writer} {row : env.Decl}
    (call : parse.artifact.decls.write_decl encoder writer row = ok (.Ok (), final, output)) :
    ∃ (unsafeEnd partialEnd namesEnd typeEnd : Writer) (namesEncoder typeEncoder : Encoder)
      (params : List WireOperand) (typeRef : WireOperand) (counted : Writer),
      writer.flag row.unsafe_ = ok unsafeEnd ∧
      unsafeEnd.flag row.«partial» = ok partialEnd ∧
      partialEnd.count (alloc.vec.Vec.len row.params) = ok (.Ok (), counted) ∧
      PayloadNameWrites false counted encoder row.params.val params namesEnd namesEncoder ∧
      namesEncoder.term row.ty = ok (.Ok typeRef, typeEncoder) ∧
      namesEnd.row typeRef = ok typeEnd ∧
      ∃ (emitted : WireBytes), writerBytes typeEnd = writerBytes writer ++ emitted ∧
        ∀ suffix, reads readPayloadHeader (emitted ++ suffix)
          (row.unsafe_, row.«partial», params.map wireRow, wireRow typeRef) suffix := by
  unfold parse.artifact.decls.write_decl at call
  obtain ⟨unsafeEnd, unsafeAt, call⟩ := bind_eq_ok call
  obtain ⟨partialEnd, partialAt, call⟩ := bind_eq_ok call
  obtain ⟨⟨status, namesEnd, namesEncoder⟩, namesAt, call⟩ := bind_eq_ok call
  cases status with
  | Err _ => cases Result.ok_injective call
  | Ok _ =>
    open_name_write call
    obtain ⟨⟨status, typeEncoder⟩, encoded, call⟩ := bind_eq_ok call
    cases status with
    | Err _ => cases Result.ok_injective call
    | Ok typeRef =>
      open_name_write call
      obtain ⟨typeEnd, typeAt, _⟩ := bind_eq_ok call
      obtain ⟨counted, params, nameBytes, countAt, names, nameOutput, nameRead⟩ := write_payload_names namesAt
      have countEq : (Slice.len row.params.deref) = alloc.vec.Vec.len row.params := by
        apply UScalar.eq_of_val_eq
        simp [alloc.vec.Vec.deref, Slice.from_val]
      rw [countEq] at countAt
      have names := by simpa only [alloc.vec.Vec.deref, Slice.from_val] using names
      let typeBytes := (writerBytes typeEnd).drop (writerBytes namesEnd).length
      have typeOutput : writerBytes typeEnd = writerBytes namesEnd ++ typeBytes := by
        simp only [typeBytes, writerBytes, write_row_bytes typeAt, List.map_append, List.drop_left]
      let flags : WireBytes := [if row.unsafe_ then 1 else 0, if row.«partial» then 1 else 0]
      refine ⟨unsafeEnd, partialEnd, namesEnd, typeEnd, namesEncoder, typeEncoder, params, typeRef,
        counted, unsafeAt, partialAt, countAt, names, encoded, typeAt, flags ++ nameBytes ++ typeBytes, ?_, ?_⟩
      · rw [typeOutput, nameOutput, writer_flag_bytes partialAt, writer_flag_bytes unsafeAt]
        simp only [flags, List.append_assoc, List.singleton_append]
      · intro suffix
        have tyRead := readRow_of_raw (writer_row_fields typeAt suffix)
        have paramsRead := nameRead (typeBytes ++ suffix)
        simp only [reads] at tyRead paramsRead
        simp only [typeBytes] at paramsRead
        cases unsafeValue : row.unsafe_ <;> cases partialValue : row.«partial» <;>
          simp [reads, readPayloadHeader, readFlag, readByte, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
            flags, unsafeValue, partialValue, List.append_assoc, paramsRead, tyRead, typeBytes]

end Layered.Check.ModuleCodec
