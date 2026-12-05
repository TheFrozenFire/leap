import Layered.Check.ModuleNatural
import Layered.Check.ModuleTableRows

/-! # Independent decoding of the reader's structural table prefixes -/

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement.ModuleWire

namespace Layered.Check.ModuleCodec

private def wireRow (row : parse.artifact.wire.Row) : WireRow :=
  ⟨UInt32.ofNat row.slot.val, UInt32.ofNat row.index.val⟩

private theorem readRow_of_raw {bytes tail : WireBytes} {row : parse.artifact.wire.Row}
    (read : reads readRawRow bytes (row.slot.val, row.index.val) tail) :
    readRow bytes = some (wireRow row, tail) := by
  simp only [reads] at read
  simp [readRow, wireRow, Bind.bind, StateT.bind, Pure.pure, StateT.pure, read]

private theorem ReadNameFields.decoded {rows imported input tag start appended id tail}
    {reader : parse.artifact.wire.Reader}
    (tagRead : reader.byte = ok (.Ok tag, start))
    (fields : ReadNameFields rows imported input tag start appended id tail) :
    ∃ record, reads readName (remainingBytes reader) record (remainingBytes tail) := by
  have tagBytes := reader_byte_fields tagRead
  simp only [reads] at tagBytes
  cases fields with
  | root =>
    exact ⟨.root, by simp [reads, readName, Bind.bind, StateT.bind, Pure.pure, StateT.pure, tagBytes]⟩
  | @str _ _ _ row _ _ _ _ read _ text _ =>
    obtain ⟨value, _, textBytes⟩ := reader_text_fields text
    simp only [reads] at textBytes
    exact ⟨.str (wireRow row) value, by simp [reads, readName, Bind.bind, StateT.bind, Pure.pure, StateT.pure, tagBytes,
        readRow_of_raw (reader_row_fields read), textBytes]⟩
  | @num _ _ _ row _ _ _ _ read _ number _ =>
    obtain ⟨words, numberBytes, _⟩ := reader_nat_fields number
    simp only [reads] at numberBytes
    exact ⟨.num (wireRow row) (words.val.map UScalar.val), by simp [reads, readName, Bind.bind, StateT.bind, Pure.pure, StateT.pure, tagBytes,
        readRow_of_raw (reader_row_fields read), numberBytes]⟩

private theorem ReadLevelFields.decoded {rows imported tag start node flag tail}
    {reader : parse.artifact.wire.Reader}
    (tagRead : reader.byte = ok (.Ok tag, start))
    (fields : ReadLevelFields rows imported tag start node flag tail) :
    ∃ record, reads readLevel (remainingBytes reader) record (remainingBytes tail) := by
  have tagBytes := reader_byte_fields tagRead
  simp only [reads] at tagBytes
  cases fields with
  | zero =>
    exact ⟨.zero, by simp [reads, readLevel, Bind.bind, StateT.bind, Pure.pure, StateT.pure, tagBytes]⟩
  | @param _ _ row _ read _ =>
    exact ⟨.param (wireRow row), by simp [reads, readLevel, Bind.bind, StateT.bind, Pure.pure, StateT.pure, tagBytes,
        readRow_of_raw (reader_row_fields read)]⟩
  | succ read =>
    obtain ⟨ref, operand, _⟩ := reader_level_fields read
    exact ⟨.succ (wireRow ref), by simp [reads, readLevel, Bind.bind, StateT.bind, Pure.pure, StateT.pure, tagBytes,
        readRow_of_raw operand]⟩
  | binary valid readLeft readRight =>
    obtain ⟨left, leftBytes, _⟩ := reader_level_fields readLeft
    obtain ⟨right, rightBytes, _⟩ := reader_level_fields readRight
    rcases valid with rfl | rfl
    · exact ⟨.max (wireRow left) (wireRow right), by
        simp [reads, readLevel, Bind.bind, StateT.bind, Pure.pure, StateT.pure, tagBytes, readRow_of_raw leftBytes,
          readRow_of_raw rightBytes]⟩
    · exact ⟨.imax (wireRow left) (wireRow right), by
        simp [reads, readLevel, Bind.bind, StateT.bind, Pure.pure, StateT.pure, tagBytes, readRow_of_raw leftBytes,
          readRow_of_raw rightBytes]⟩

theorem NameRowReads.decoded {imported input reader rows names final tail result}
    (trace : NameRowReads imported input reader rows names final tail result) :
    ∃ records, reads (readMany names.length readName) (remainingBytes reader)
      records (remainingBytes tail) := by
  induction trace with
  | nil => exact ⟨[], rfl⟩
  | cons tag fields _ _ ih =>
    obtain ⟨record, here⟩ := fields.decoded tag
    obtain ⟨records, rest⟩ := ih
    simp only [reads] at here rest
    exact ⟨record :: records, by
      simp only [reads, List.length_cons, readMany, Bind.bind, StateT.bind, Pure.pure, StateT.pure, here,
        rest, Option.bind_some]⟩

theorem LevelRowReads.decoded {imported input reader rows entries final tail result}
    (trace : LevelRowReads imported input reader rows entries final tail result) :
    ∃ records, reads (readMany entries.length readLevel) (remainingBytes reader)
      records (remainingBytes tail) := by
  induction trace with
  | nil => exact ⟨[], rfl⟩
  | cons tag fields _ _ _ _ ih =>
    obtain ⟨record, here⟩ := fields.decoded tag
    obtain ⟨records, rest⟩ := ih
    simp only [reads] at here rest
    exact ⟨record :: records, by
      simp only [reads, List.length_cons, readMany, Bind.bind, StateT.bind, Pure.pure, StateT.pure, here,
        rest, Option.bind_some]⟩

/-- The structural table pass consumes two counted prefixes of the independent
decoder, ending at the declaration directory. -/
theorem read_tables_decoded {input final : parse.Input}
    {reader tail : parse.artifact.wire.Reader} {rows result : parse.artifact.arena.Rows}
    {imported : Slice parse.artifact.InstalledRows}
    (call : parse.artifact.arena.read_tables input reader imported rows =
      ok (.Ok (), final, tail, result)) :
    ∃ names levels middle,
      reads (readVec 1 readName) (remainingBytes reader) names (remainingBytes middle) ∧
      reads (readVec 1 readLevel) (remainingBytes middle) levels (remainingBytes tail) := by
  obtain ⟨nameCount, nameStart, _, _, middle, _, levelCount, levelStart, _, countedNames, nameLength, nameRun,
    countedLevels, levelLength, levelRun⟩ := read_tables_rows call
  obtain ⟨names, readNames⟩ := nameRun.decoded
  obtain ⟨levels, readLevels⟩ := levelRun.decoded
  have nameCountRead := reader_count_fields (by scalar_tac : 0 < (1#usize).val) countedNames
  have levelCountRead := reader_count_fields (by scalar_tac : 0 < (1#usize).val) countedLevels
  change readCount 1 (remainingBytes reader) = some (nameCount.val, remainingBytes nameStart) at nameCountRead
  change readCount 1 (remainingBytes middle) = some (levelCount.val, remainingBytes levelStart) at levelCountRead
  simp only [reads, nameLength] at readNames
  simp only [reads, levelLength] at readLevels
  exact ⟨names, levels, middle, by
    simp only [reads, readVec, Bind.bind, StateT.bind, nameCountRead, Option.bind_some, readNames], by
    simp only [reads, readVec, Bind.bind, StateT.bind, levelCountRead, Option.bind_some, readLevels]⟩

end Layered.Check.ModuleCodec
