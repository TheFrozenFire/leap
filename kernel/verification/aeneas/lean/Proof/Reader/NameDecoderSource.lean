import Proof.Reader.JsonAccessors
import Proof.Reader.NameDecoder
import Proof.Reader.SourceObjects
import Proof.Reader.StringSource

open Aeneas Aeneas.Std Result WP Proof.Fixpoint
namespace Kernel.Proof.Reader
open Spec
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private theorem name_index_access {value : json.Value} {named level expr : Option json.Value} {chosen : json.Value}
    (accessed : value.get (toStr "in") = ok named)
    (kind : (if named.isSome then ok (0#i32 : I32) else if level.isSome then ok 1#i32 else ok 2#i32) = ok 0#i32)
    (selected : ((named.or level).or expr) = some chosen) :
    value.get (toStr "in") = ok (some chosen) := by
  cases named with
  | none => cases level <;> simp_all
  | some raw => simpa [Option.or] using accessed.trans (congrArg ok (by simpa [Option.or] using selected))

private theorem source_field {value source key text child}
    (reading : JsonValueReads value source) (keyRead : StrReads key text)
    (called : value.field key = ok (.Ok child)) :
    ∃ fields part, source = .object fields ∧ source.field text = some part ∧ JsonValueReads child part := by
  obtain ⟨fields, rfl⟩ := get_some_object reading (field_iff_get.mp called)
  obtain ⟨part, fieldAt, childRead⟩ := field_object_reads reading keyRead called
  exact ⟨fields, part, rfl, fieldAt, childRead⟩

/-- A decoded name component retains both its prefix index and its complete original component. -/
inductive NameRecordDecoded : String → RecordJson → ingest.Index → ingest.NamePart → Prop
  | str {part pre arg text bytes} : part.exact ["pre", "str"] = some () →
      part.num "pre" = some pre → IndexValue arg pre → part.text "str" = some text →
      StrReads bytes text → NameRecordDecoded "str" part arg (.Str bytes)
  | num {part pre arg number value} : part.exact ["pre", "i"] = some () →
      part.num "pre" = some pre → IndexValue arg pre → part.num "i" = some number →
      NatReads value number → NameRecordDecoded "num" part arg (.Num value)

/-- Name decoding preserves the source index, prefix index, and exact component spelling. -/
theorem decode_name_source {doc parsed after line value fields index parent component}
    (parsedCall : json.Document.parse doc line = ok (.Ok value, parsed))
    (reading : JsonValueReads value (.object fields))
    (called : ingest.decode doc line = ok (.Ok (.Name index parent component), after)) :
    ∃ number tag part, (RecordJson.object fields).exact ["in", tag] = some () ∧
      (RecordJson.object fields).num "in" = some number ∧ IndexValue index number ∧
      (RecordJson.object fields).field tag = some part ∧ NameRecordDecoded tag part parent component := by
  unfold ingest.decode at called
  rw [parsedCall, bind_ok] at called
  simp only [ingest.decode.closure.Insts.CoreOpsFunctionFnTupleShared3StrOptionValue.call,
        core.option.Option.or, core.option.Option.is_some, bind_ok, lift] at called
  repeat' dependency_step called
  all_goals try cases Result.ok_injective called
  all_goals try (solve |
    (exfalso; exact (show (1#i32 : I32) ≠ (0#32#iscalar : I32) by decide) (by assumption)) |
    (exfalso; exact (show (2#i32 : I32) ≠ (0#32#iscalar : I32) by decide) (by assumption)) |
    (exfalso; simp_all))
  all_goals
    obtain ⟨indexSource, indexField, indexRead⟩ := object_get_source reading
      (source_key_reads (key := "in") (by rw [U32.max_eq]; decide)) (by solve_by_elim (maxDepth := 14) only [*, name_index_access])
    obtain ⟨number, numberRead, indexRead⟩ := index_reads indexRead (by assumption)
    have sourceNumber : (RecordJson.object fields).num "in" = some number := by
      unfold RecordJson.num
      rw [indexField]
      exact numberRead
    have lengthRead := len_reads reading
    obtain ⟨count, counted, countEq⟩ : ∃ count, json.Value.len value = ok count ∧ count.val = 2 :=
      ⟨_, by assumption, by scalar_tac⟩
    rw [counted] at lengthRead
    simp only [spec_ok] at lengthRead
    have length : fields.length = 2 := by omega
    have exactShape (tag : String) (part : RecordJson) (different : tag ≠ "in")
        (partField : (RecordJson.object fields).field tag = some part) :
        (RecordJson.object fields).exact ["in", tag] = some () := by
      apply object_exact_of_keys (by simpa using length) (by simp [different, ne_comm])
      intro key member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · rw [indexField]; rfl
      · rw [partField]; rfl

  all_goals try
    (obtain ⟨part, partField, partRead⟩ := object_get_source reading
       (source_key_reads (key := "num") (by rw [U32.max_eq]; decide)) (by assumption)
     have preserved := exactly_value (by assumption)
     subst_vars
     obtain ⟨partFields, pre, partEq, preAt, preRead⟩ := source_field partRead
       (source_key_reads (key := "pre") (by rw [U32.max_eq]; decide)) (by assumption)
     subst part
     obtain ⟨preNumber, preNat, preIndex⟩ := index_reads preRead (by assumption)
     obtain ⟨numSource, numAt, numRead⟩ := field_object_reads partRead
       (source_key_reads (key := "i") (by rw [U32.max_eq]; decide)) (by assumption)
     have natural := as_natural_reads numRead (by assumption)
     obtain ⟨_, shape⟩ := exactly_object_reads (keys := (Array.make 2#usize [toStr "pre", toStr "i"] (by decide)).to_slice) partRead
       (by change List.Forall₂ StrReads [toStr "pre", toStr "i"] ["pre", "i"];
           exact .cons (source_key_reads (key := "pre") (by rw [U32.max_eq]; decide))
             (.cons (source_key_reads (key := "i") (by rw [U32.max_eq]; decide)) .nil)) (by simp) (by assumption)
     have sourcePre : (RecordJson.object partFields).num "pre" = some preNumber := by
       simpa [RecordJson.num, preAt] using preNat
     have sourceNum := natural
     have numField : (RecordJson.object partFields).num "i" = numSource.nat := by
       simp [RecordJson.num, numAt]
     rw [← numField] at sourceNum
     refine ⟨number, "num", .object partFields, exactShape _ _ (by decide) partField,
       sourceNumber, indexRead, partField, .num shape sourcePre preIndex sourceNum ?_⟩
     first
     | rfl
     | (unfold NatReads
        have converted := (show num_bigint.biguint.BigUint.Insts.CoreConvertFromU64.from _ = ok _ from by assumption)
        rw [num_bigint.biguint.BigUint.Insts.CoreConvertFromU64.from_spec] at converted
        cases Result.ok_injective converted
        rfl))
  all_goals
    (obtain ⟨part, partField, partRead⟩ := object_get_source reading
       (source_key_reads (key := "str") (by rw [U32.max_eq]; decide)) (by assumption)
     have preserved := exactly_value (by assumption)
     subst_vars
     obtain ⟨partFields, pre, partEq, preAt, preRead⟩ := source_field partRead
       (source_key_reads (key := "pre") (by rw [U32.max_eq]; decide)) (by assumption)
     subst part
     obtain ⟨preNumber, preNat, preIndex⟩ := index_reads preRead (by assumption)
     obtain ⟨strSource, strAt, strRead⟩ := field_object_reads partRead
       (source_key_reads (key := "str") (by rw [U32.max_eq]; decide)) (by assumption)
     obtain ⟨text, rfl, textRead⟩ := as_str_source strRead (by assumption)
     have bytesRead := box_cow_reads textRead (by assumption)
     obtain ⟨_, shape⟩ := exactly_object_reads (keys := (Array.make 2#usize [toStr "pre", toStr "str"] (by decide)).to_slice) partRead
       (by change List.Forall₂ StrReads [toStr "pre", toStr "str"] ["pre", "str"];
           exact .cons (source_key_reads (key := "pre") (by rw [U32.max_eq]; decide))
             (.cons (source_key_reads (key := "str") (by rw [U32.max_eq]; decide)) .nil)) (by simp) (by assumption)
     exact ⟨number, "str", .object partFields, exactShape _ _ (by decide) partField,
       sourceNumber, indexRead, partField, .str shape (by simpa [RecordJson.num, preAt] using preNat)
       preIndex (by simp [RecordJson.text, strAt, RecordJson.str]) bytesRead⟩)

end
end Kernel.Proof.Reader
