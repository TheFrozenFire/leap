import Proof.Reader.ExpressionDecoderSource
import Proof.Reader.LevelDecoder

open Aeneas Aeneas.Std Result WP Proof.Fixpoint
namespace Kernel.Proof.Reader
open Spec
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

/-- Every recognized expression constructor differs from the record's export-index key. -/
theorem ExprRecordDecoded.tag_ne_index {tag part record} (decoded : ExprRecordDecoded tag part record) : tag ≠ "ie" := by
  cases decoded <;> try decide
  split <;> decide

private theorem expr_index_access {value : json.Value} {named level expr : Option json.Value} {chosen : json.Value} {kind : I32}
    (accessed : value.get (toStr "ie") = ok expr)
    (kindCall : (if named.isSome then ok (0#i32 : I32) else if level.isSome then ok 1#i32 else ok 2#i32) = ok kind)
    (notName : kind ≠ 0#i32) (notLevel : kind ≠ 1#i32)
    (selected : ((named.or level).or expr) = some chosen) :
    value.get (toStr "ie") = ok (some chosen) := by
  cases named <;> cases level <;> simp_all [Option.or]

/-- The generated expression-record decoder retains its exact source index and duplicate-free outer object. -/
theorem decode_expr_source {doc parsed after line value fields index record}
    (parsedCall : json.Document.parse doc line = ok (.Ok value, parsed))
    (reading : JsonValueReads value (.object fields))
    (called : ingest.decode doc line = ok (.Ok (.Expr index record), after)) :
    ∃ number tag part, (RecordJson.object fields).exact ["ie", tag] = some () ∧
      (RecordJson.object fields).num "ie" = some number ∧ IndexValue index number ∧
      (RecordJson.object fields).field tag = some part ∧ ExprRecordDecoded tag part record := by
  unfold ingest.decode at called
  rw [parsedCall, bind_ok] at called
  simp only [ingest.decode.closure.Insts.CoreOpsFunctionFnTupleShared3StrOptionValue.call,
    core.option.Option.or, core.option.Option.is_some, bind_ok, lift] at called
  repeat' dependency_step called
  all_goals try cases Result.ok_injective called
  all_goals try (solve | exfalso; simp_all)
  all_goals
    obtain ⟨indexSource, indexAt, indexRead⟩ := object_get_source reading
      (source_key_reads (key := "ie") (by rw [U32.max_eq]; decide))
      (by solve_by_elim (maxDepth := 14) only [*, expr_index_access])
    obtain ⟨number, numberRead, indexRead⟩ := index_reads indexRead (by assumption)
    obtain ⟨tag, part, partAt, decoded⟩ := expression_decoder_source reading (by assumption)
    have sourceNumber : (RecordJson.object fields).num "ie" = some number := by
      simp only [RecordJson.num, indexAt]
      exact numberRead
    have lengthRead := len_reads reading
    obtain ⟨count, counted, countEq⟩ : ∃ count, json.Value.len value = ok count ∧ count.val = 2 :=
      ⟨_, by assumption, by scalar_tac⟩
    rw [counted] at lengthRead
    simp only [spec_ok] at lengthRead
    have length : fields.length = 2 := by omega
    have shape : (RecordJson.object fields).exact ["ie", tag] = some () := by
      apply object_exact_of_keys (by simpa using length) (by simp [decoded.tag_ne_index, ne_comm])
      intro key member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · rw [indexAt]; rfl
      · rw [partAt]; rfl
    exact ⟨number, tag, part, shape, sourceNumber, indexRead, partAt, decoded⟩

end
end Kernel.Proof.Reader
