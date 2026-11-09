import Proof.Reader.FieldSource
import Proof.Reader.SourceObjects
import Proof.Reader.JsonAccessors

open Aeneas Aeneas.Std Result WP Proof.Fixpoint
namespace Kernel.Proof.Reader
open Spec
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- The generated binder helper retains every source field and validates its erased binder information. -/
theorem binder_decoder_source {value source lambda record}
    (reading : JsonValueReads value source)
    (called : ingest.expression.closure.Insts.CoreOpsFunctionFnPairValueBoolResultExprRecordError.call
      () (value, lambda) = ok (.Ok record)) :
    ∃ fields nm domain body ni di bi info,
      source = .object fields ∧ source.exact ["name", "type", "body", "binderInfo"] = some () ∧
      source.num "name" = some ni ∧ IndexValue nm ni ∧
      source.num "type" = some di ∧ IndexValue domain di ∧
      source.num "body" = some bi ∧ IndexValue body bi ∧
      source.text "binderInfo" = some info ∧
      info ∈ ["default", "implicit", "strictImplicit", "instImplicit"] ∧
      record = .Binder nm lambda domain body := by
  unfold ingest.expression.closure.Insts.CoreOpsFunctionFnPairValueBoolResultExprRecordError.call at called
  repeat' dependency_step called
  all_goals try cases Result.ok_injective called
  all_goals try contradiction
  all_goals
    have preserved := exactly_value (by assumption)
    subst_vars
    obtain ⟨fields, part, rfl, infoAt, infoRead⟩ := field_source reading
      (source_key_reads (key := "binderInfo") (by rw [U32.max_eq]; decide)) (by assumption)
    obtain ⟨info, rfl, cowRead⟩ := as_str_source infoRead (by assumption)
    have bytesRead := cow_deref_reads cowRead (by assumption)
    obtain ⟨_, shape⟩ := exactly_object_reads reading
      (keys := (Array.make 4#usize [toStr "name", toStr "type", toStr "body", toStr "binderInfo"] (by decide)).to_slice)
      (texts := ["name", "type", "body", "binderInfo"])
      (by change List.Forall₂ StrReads [toStr "name", toStr "type", toStr "body", toStr "binderInfo"]
            ["name", "type", "body", "binderInfo"]
          exact .cons (source_key_reads (by rw [U32.max_eq]; decide))
            (.cons (source_key_reads (by rw [U32.max_eq]; decide))
              (.cons (source_key_reads (by rw [U32.max_eq]; decide))
                (.cons (source_key_reads (by rw [U32.max_eq]; decide)) .nil))))
      (by decide) (by assumption)
    obtain ⟨ni, nameAt, nameRead⟩ := index_field_source reading
      (source_key_reads (key := "name") (by rw [U32.max_eq]; decide)) (by assumption)
    obtain ⟨di, domainAt, domainRead⟩ := index_field_source reading
      (source_key_reads (key := "type") (by rw [U32.max_eq]; decide)) (by assumption)
    obtain ⟨bi, bodyAt, bodyRead⟩ := index_field_source reading
      (source_key_reads (key := "body") (by rw [U32.max_eq]; decide)) (by assumption)
    refine ⟨fields, _, _, _, ni, di, bi, info, rfl, shape, nameAt, nameRead,
      domainAt, domainRead, bodyAt, bodyRead, ?_, ?_, rfl⟩
    · simp [RecordJson.text, infoAt, RecordJson.str]
    · first
      | (have equal := str_eq_reads (answer := true) bytesRead
           (source_key_reads (key := "default") (by rw [U32.max_eq]; decide)) (by assumption)
         have same : info = "default" := by simpa using equal.symm
         simp [same])
      | (have equal := str_eq_reads (answer := true) bytesRead
           (source_key_reads (key := "implicit") (by rw [U32.max_eq]; decide)) (by assumption)
         have same : info = "implicit" := by simpa using equal.symm
         simp [same])
      | (have equal := str_eq_reads (answer := true) bytesRead
           (source_key_reads (key := "strictImplicit") (by rw [U32.max_eq]; decide)) (by assumption)
         have same : info = "strictImplicit" := by simpa using equal.symm
         simp [same])
      | (have equal := str_eq_reads (answer := true) bytesRead
           (source_key_reads (key := "instImplicit") (by rw [U32.max_eq]; decide)) (by assumption)
         have same : info = "instImplicit" := by simpa using equal.symm
         simp [same])

end
end Kernel.Proof.Reader
