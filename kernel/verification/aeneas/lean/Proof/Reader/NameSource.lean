import Proof.Reader.NameDecoderSource
import Proof.Reader.NameRecords
import Proof.Reader.GeneralIndexUpdates
import Proof.Reader.TermReachability

open Aeneas Aeneas.Std Result WP Proof.Fixpoint
namespace Kernel.Proof.Reader
open Spec
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- Successful name installation has passed the generated new-index check. -/
theorem name_record_contains_false {before after index parent component}
    (called : parse.Input.name_record before index parent component = ok (.Ok (), after)) :
    parse.IndexMap.contains_key before.names index = ok false := by
  unfold parse.Input.name_record at called
  obtain ⟨duplicate, checked, called⟩ := bind_eq_ok called
  cases duplicate with
  | false => exact checked
  | true =>
    obtain ⟨_, _, called⟩ := bind_eq_ok called
    cases Result.ok_injective called

/-- New-key rejection certifies freshness in the complete mathematical name table. -/
theorem name_contains_false_source {before tables index number}
    (tablesRead : RecordTablesRead before tables) (indexRead : IndexValue index number)
    (called : parse.IndexMap.contains_key before.names index = ok false) : tables.names number = none := by
  cases present : tables.names number with
  | none => rfl
  | some source =>
    obtain ⟨handle, resolved, _⟩ := (tablesRead.names number source).mp present
    exact (index_contains_false_resolves indexRead called handle resolved).elim

/-- Successful name installation resolves its prefix before extending the name arena. -/
theorem name_record_prefix_source {before after tables index parent component number}
    (tablesRead : RecordTablesRead before tables) (parentRead : IndexValue parent number)
    (called : parse.Input.name_record before index parent component = ok (.Ok (), after)) :
    ∃ source, tables.names number = some source := by
  unfold parse.Input.name_record at called
  obtain ⟨duplicate, _, called⟩ := bind_eq_ok called
  cases duplicate with
  | true => obtain ⟨_, _, called⟩ := bind_eq_ok called; cases Result.ok_injective called
  | false =>
    obtain ⟨result, found, called⟩ := bind_eq_ok called
    cases result with
    | Err error => cases Result.ok_injective called
    | Ok value =>
      obtain ⟨source, sourceAt, _⟩ := name_index_reads tablesRead parentRead found
      exact ⟨source, sourceAt⟩

/-- The generated name decoder and installer retain the exact source name step and complete name tables. -/
theorem decoded_name_record_step {before after tables doc parsed decodedDoc line value fields index parent component}
    (tablesRead : RecordTablesRead before tables) (coherent : NamesCoherent before.env)
    (parsedCall : json.Document.parse doc line = ok (.Ok value, parsed))
    (reading : JsonValueReads value (.object fields))
    (decoded : ingest.decode doc line = ok (.Ok (.Name index parent component), decodedDoc))
    (committed : parse.Input.name_record before index parent component = ok (.Ok (), after)) :
    ∃ next, RecordStep tables (.object fields) next none ∧ RecordTablesRead after next ∧
      NamesCoherent after.env ∧ ArenaExtends before.env.name_keys after.env.name_keys := by
  obtain ⟨number, tag, part, shape, numberAt, indexRead, partAt, constructorRead⟩ :=
    decode_name_source parsedCall reading decoded
  have fresh := name_contains_false_source tablesRead indexRead (name_record_contains_false committed)
  cases constructorRead with
  | str exactPart prefixNat prefixRead textAt textRead =>
    obtain ⟨prefixName, prefixAt⟩ := name_record_prefix_source tablesRead prefixRead committed
    obtain ⟨nextRead, coherent, arena⟩ := str_record_tables tablesRead coherent indexRead fresh prefixRead prefixAt textRead committed
    refine ⟨_, .name shape numberAt partAt fresh (.inl ⟨rfl, exactPart, ?_, _, textAt, rfl⟩), nextRead, coherent, arena⟩
    simp [RecordTables.name, prefixNat, prefixAt]
  | num exactPart prefixNat prefixRead componentAt componentRead =>
    obtain ⟨prefixName, prefixAt⟩ := name_record_prefix_source tablesRead prefixRead committed
    obtain ⟨nextRead, coherent, arena⟩ := num_record_tables tablesRead coherent indexRead fresh prefixRead prefixAt componentRead committed
    refine ⟨_, .name shape numberAt partAt fresh (.inr ⟨rfl, exactPart, ?_, _, componentAt, rfl⟩), nextRead, coherent, arena⟩
    simp [RecordTables.name, prefixNat, prefixAt]

/-- A decoded name constructor has a complete mathematical object reading. -/
theorem decode_name_object {doc parsed decodedDoc line value source index parent component}
    (parsedCall : json.Document.parse doc line = ok (.Ok value, parsed))
    (reading : JsonValueReads value source)
    (decoded : ingest.decode doc line = ok (.Ok (.Name index parent component), decodedDoc)) :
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


/-- Successful generated name decoding and installation retain the complete source line and ordered name-table update. -/
theorem name_record_line {before after tables doc parsed decodedDoc line value index parent component text}
    (tablesRead : RecordTablesRead before tables) (coherent : NamesCoherent before.env)
    (utf8 : StrReads line text) (newline : 10#u8 ∉ line.val)
    (capacity : line.val.length ≤ Isize.max.toNat)
    (parsedCall : json.Document.parse doc line = ok (.Ok value, parsed))
    (decoded : ingest.decode doc line = ok (.Ok (.Name index parent component), decodedDoc))
    (committed : parse.Input.name_record before index parent component = ok (.Ok (), after)) :
    ∃ source next, RecordLine line.val source ∧ RecordStep tables source next none ∧
      RecordTablesRead after next ∧ NamesCoherent after.env ∧
      ArenaExtends before.env.name_keys after.env.name_keys := by
  obtain ⟨_, _, source, reading, grammar⟩ := json_parse_sound utf8 newline capacity parsedCall
  obtain ⟨fields, rfl⟩ := decode_name_object parsedCall reading decoded
  obtain ⟨next, step, tables, coherent, growth⟩ :=
    decoded_name_record_step tablesRead coherent parsedCall reading decoded committed
  exact ⟨.object fields, next, ⟨text, utf8, grammar⟩, step, tables, coherent, growth⟩


end
end Kernel.Proof.Reader
