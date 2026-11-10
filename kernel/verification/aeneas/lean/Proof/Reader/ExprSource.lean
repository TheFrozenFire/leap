import Proof.Reader.ExprDecoder
import Proof.Reader.ExprSourceResolution
import Proof.Reader.ExprReachability
import Proof.Reader.NameFrames
import Proof.Reader.GeneralIndexUpdates

open Aeneas Aeneas.Std Result WP Proof.Fixpoint
namespace Kernel.Proof.Reader
open Spec
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- Successful expression installation has passed its generated new-index check. -/
theorem expr_record_contains_false {before after index record}
    (called : parse.Input.expr_record before index record = ok (.Ok (), after)) :
    parse.IndexMap.contains_key before.exprs index = ok false := by
  unfold parse.Input.expr_record at called
  obtain ⟨duplicate, checked, called⟩ := bind_eq_ok called
  cases duplicate with
  | false => exact checked
  | true =>
    obtain ⟨_, _, called⟩ := bind_eq_ok called
    cases Result.ok_injective called

/-- Generated new-key rejection certifies source-expression freshness without representation aliases. -/
theorem expr_contains_false_source {before tables index number}
    (tablesRead : RecordTablesRead before tables) (indexRead : IndexValue index number)
    (called : parse.IndexMap.contains_key before.exprs index = ok false) : tables.exprs number = none := by
  cases present : tables.exprs number with
  | none => rfl
  | some source =>
    obtain ⟨handle, _, resolved, _⟩ := tablesRead.exprs number source present
    exact (index_contains_false_resolves indexRead called handle resolved).elim

/-- Generated expression decoding and installation retain the complete source step and reachable reader storage. -/
theorem decoded_expr_record_step {before after tables doc parsed decodedDoc line value fields index record}
    (tablesRead : RecordTablesRead before tables)
    (reachable : Terms.StoreReachable before.env noLocals before.t)
    (coherent : NamesCoherent before.env)
    (parsedCall : json.Document.parse doc line = ok (.Ok value, parsed))
    (reading : JsonValueReads value (.object fields))
    (decoded : ingest.decode doc line = ok (.Ok (.Expr index record), decodedDoc))
    (committed : parse.Input.expr_record before index record = ok (.Ok (), after)) :
    ∃ next, RecordStep tables (.object fields) next none ∧ RecordTablesRead after next ∧
      NamesCoherent after.env ∧ Terms.StoreReachable after.env noLocals after.t := by
  obtain ⟨number, tag, part, shape, indexAt, indexRead, partAt, constructorRead⟩ :=
    decode_expr_source parsedCall reading decoded
  have fresh := expr_contains_false_source tablesRead indexRead (expr_record_contains_false committed)
  obtain ⟨source, resolved, sourceRead⟩ := expr_record_success_source tablesRead constructorRead committed
  exact ⟨_, .expr shape indexAt partAt fresh resolved,
    expr_record_tables tablesRead (reachable.invariant coherent.namesInjective).terms.nodes indexRead fresh sourceRead committed,
    expr_record_names_coherent coherent committed, expr_record_reachable tablesRead reachable sourceRead committed⟩

/-- A successful expression-record decoder has a complete source-object reading. -/
theorem decode_expr_object {doc parsed decodedDoc line value source index record}
    (parsedCall : json.Document.parse doc line = ok (.Ok value, parsed))
    (reading : JsonValueReads value source)
    (decoded : ingest.decode doc line = ok (.Ok (.Expr index record), decodedDoc)) :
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

/-- Successful JSON parsing, expression decoding and installation preserve the original line and exact ordered expression-table update. -/
theorem expr_record_line {before after tables doc parsed decodedDoc line value index record text}
    (tablesRead : RecordTablesRead before tables)
    (reachable : Terms.StoreReachable before.env noLocals before.t)
    (coherent : NamesCoherent before.env)
    (utf8 : StrReads line text) (newline : 10#u8 ∉ line.val)
    (capacity : line.val.length ≤ Isize.max.toNat)
    (parsedCall : json.Document.parse doc line = ok (.Ok value, parsed))
    (decoded : ingest.decode doc line = ok (.Ok (.Expr index record), decodedDoc))
    (committed : parse.Input.expr_record before index record = ok (.Ok (), after)) :
    ∃ source next, RecordLine line.val source ∧ RecordStep tables source next none ∧
      RecordTablesRead after next ∧ NamesCoherent after.env ∧ Terms.StoreReachable after.env noLocals after.t := by
  obtain ⟨_, _, source, reading, grammar⟩ := json_parse_sound utf8 newline capacity parsedCall
  obtain ⟨fields, rfl⟩ := decode_expr_object parsedCall reading decoded
  obtain ⟨next, step, tables, coherent, reachable⟩ :=
    decoded_expr_record_step tablesRead reachable coherent parsedCall reading decoded committed
  exact ⟨.object fields, next, ⟨text, utf8, grammar⟩, step, tables, coherent, reachable⟩

end
end Kernel.Proof.Reader
