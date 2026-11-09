import Proof.Reader.JsonObjectSource
import Proof.Reader.LevelDecoder
import Proof.Reader.GeneralIndexUpdates

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader
open Spec
noncomputable section

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- Successful universe-record installation resolves every source argument before normalizing its value. -/
theorem level_record_success_source {before after tables tag part record index}
    (tablesRead : RecordTablesRead before tables) (decoded : LevelRecordDecoded tag part record)
    (called : parse.Input.level_record before index record = ok (.Ok (), after)) :
    ∃ source, readRecordLevel tables tag part = some source := by
  cases decoded with
  | succ natural argRead =>
    unfold parse.Input.level_record at called
    repeat' dependency_step called
    all_goals cases Result.ok_injective called
    obtain ⟨source, value, sourceAt, _, _⟩ := level_index_reads tablesRead argRead (by assumption)
    exact ⟨.succ source, by simp [readRecordLevel, natural, sourceAt]⟩
  | param natural argRead =>
    unfold parse.Input.level_record at called
    repeat' dependency_step called
    all_goals cases Result.ok_injective called
    obtain ⟨source, sourceAt, _⟩ := name_index_reads tablesRead argRead (by assumption)
    exact ⟨.param source, by simp [readRecordLevel, natural, sourceAt]⟩
  | max shape aNat bNat aRead bRead =>
    unfold parse.Input.level_record at called
    repeat' dependency_step called
    all_goals cases Result.ok_injective called
    obtain ⟨sourceA, valueA, sourceAtA, _, _⟩ := level_index_reads tablesRead aRead (by assumption)
    obtain ⟨sourceB, valueB, sourceAtB, _, _⟩ := level_index_reads tablesRead bRead (by assumption)
    exact ⟨.max sourceA sourceB, by simp [readRecordLevel, shape, aNat, bNat, sourceAtA, sourceAtB]⟩
  | imax shape aNat bNat aRead bRead =>
    unfold parse.Input.level_record at called
    repeat' dependency_step called
    all_goals cases Result.ok_injective called
    obtain ⟨sourceA, valueA, sourceAtA, _, _⟩ := level_index_reads tablesRead aRead (by assumption)
    obtain ⟨sourceB, valueB, sourceAtB, _, _⟩ := level_index_reads tablesRead bRead (by assumption)
    exact ⟨.imax sourceA sourceB, by simp [readRecordLevel, shape, aNat, bNat, sourceAtA, sourceAtB]⟩


/-- A successful universe-record commit has passed its generated freshness check. -/
theorem level_record_contains_false {before after index record}
    (called : parse.Input.level_record before index record = ok (.Ok (), after)) :
    parse.IndexMap.contains_key before.levels index = ok false := by
  unfold parse.Input.level_record at called
  obtain ⟨duplicate, checked, called⟩ := bind_eq_ok called
  cases duplicate with
  | false => exact checked
  | true =>
    obtain ⟨_, _, called⟩ := bind_eq_ok called
    cases Result.ok_injective called

/-- The actual decoder and record installer establish the complete source universe step. -/
theorem decoded_level_record_step {before after tables doc parsed decodedDoc line value fields index record}
    (tablesRead : RecordTablesRead before tables)
    (wellformed : Levels.UniversesWF before.env.name_keys before.t.u)
    (parsedCall : json.Document.parse doc line = ok (.Ok value, parsed))
    (reading : JsonValueReads value (.object fields))
    (decoded : ingest.decode doc line = ok (.Ok (.Level index record), decodedDoc))
    (committed : parse.Input.level_record before index record = ok (.Ok (), after)) :
    ∃ next, RecordStep tables (.object fields) next none ∧ RecordTablesRead after next ∧
      Levels.UniversesWF after.env.name_keys after.t.u := by
  obtain ⟨number, tag, part, shape, indexAt, indexRead, partAt, constructorRead⟩ :=
    decode_level_source parsedCall reading decoded
  have fresh := level_contains_false_source tablesRead indexRead (level_record_contains_false committed)
  obtain ⟨source, resolved⟩ := level_record_success_source tablesRead constructorRead committed
  exact level_record_order_tables tablesRead wellformed indexRead fresh constructorRead shape indexAt partAt resolved committed


/-- A decoded universe constructor has a complete mathematical object reading. -/
theorem decode_level_object {doc parsed decodedDoc line value source index record}
    (parsedCall : json.Document.parse doc line = ok (.Ok value, parsed))
    (reading : JsonValueReads value source)
    (decoded : ingest.decode doc line = ok (.Ok (.Level index record), decodedDoc)) :
    ∃ fields, source = .object fields := by
  classical
  by_contra notObject
  have nonobject : ∀ fields, source ≠ .object fields := by
    intro fields equal
    exact notObject ⟨fields, equal⟩
  unfold ingest.decode at decoded
  rw [parsedCall, bind_ok] at decoded
  simp only [ingest.decode.closure.Insts.CoreOpsFunctionFnTupleShared3StrOptionValue.call] at decoded
  repeat' first
    | (guard_cursor_call decoded json.Value.get
       obtain ⟨found, looked, decoded⟩ := bind_eq_ok decoded
       have empty := get_nonobject_none reading nonobject looked
       subst found)
    | dsimp! (config := {zeta := true, iota := true, proj := true}) only at decoded
    | simp only [core.option.Option.or, core.option.Option.is_some, bind_ok] at decoded
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at decoded
  cases Result.ok_injective decoded

/-- Successful JSON parsing, decoding and universe installation retain the exact source line and its record-order step. -/
theorem level_record_line {before after tables doc parsed decodedDoc line value index record text}
    (tablesRead : RecordTablesRead before tables)
    (wellformed : Levels.UniversesWF before.env.name_keys before.t.u)
    (utf8 : StrReads line text) (newline : 10#u8 ∉ line.val)
    (capacity : line.val.length ≤ Isize.max.toNat)
    (parsedCall : json.Document.parse doc line = ok (.Ok value, parsed))
    (decoded : ingest.decode doc line = ok (.Ok (.Level index record), decodedDoc))
    (committed : parse.Input.level_record before index record = ok (.Ok (), after)) :
    ∃ source next, RecordLine line.val source ∧ RecordStep tables source next none ∧
      RecordTablesRead after next ∧ Levels.UniversesWF after.env.name_keys after.t.u := by
  obtain ⟨_, _, source, reading, grammar⟩ := json_parse_sound utf8 newline capacity parsedCall
  obtain ⟨fields, rfl⟩ := decode_level_object parsedCall reading decoded
  obtain ⟨next, step, tables, valid⟩ := decoded_level_record_step tablesRead wellformed parsedCall reading decoded committed
  exact ⟨.object fields, next, ⟨text, utf8, grammar⟩, step, tables, valid⟩


end
end Kernel.Proof.Reader
