import Proof.Reader.JsonArrays
import Proof.Reader.JsonObjectShape
import Proof.Reader.RecordResolution
import Proof.Native.FixedLiterals

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader
open Spec
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private theorem level_key_reads {key : String}
    (small : key.toByteArray.size ≤ U32.max) : StrReads (toStr key) key :=
  str_of_string_reads (Native.FixedEval.runtime_string_eq key small)

/-- A present executable field has the same complete mathematical child reading. -/
private theorem get_some_source {value fields key text child}
    (reading : JsonValueReads value (.object fields)) (keyRead : StrReads key text)
    (called : json.Value.get value key = ok (some child)) :
    ∃ source, (RecordJson.object fields).field text = some source ∧ JsonValueReads child source := by
  have found := get_object_reads reading keyRead called
  cases fieldAt : (RecordJson.object fields).field text with
  | none => rw [fieldAt] at found; exact found.elim
  | some source => exact ⟨source, rfl, by simpa only [FieldResultReads, fieldAt] using found⟩

private theorem object_exact_of_keys {fields : List (String × RecordJson)} {keys : List String}
    (length : fields.length = keys.length) (unique : keys.Nodup)
    (present : ∀ key ∈ keys, ((RecordJson.object fields).field key).isSome) :
    (RecordJson.object fields).exact keys = some () := by
  have subset : keys ⊆ fields.map Prod.fst := by
    intro key member
    obtain ⟨source, found⟩ := Option.isSome_iff_exists.mp (present key member)
    simp only [RecordJson.field, Option.map_eq_some_iff] at found
    obtain ⟨field, searched, _⟩ := found
    have matched := List.find?_some searched
    exact List.mem_map.mpr ⟨field, List.mem_of_find?_eq_some searched, by simpa using matched⟩
  have lower := unique.length_le_of_subset
    (show keys ⊆ (fields.map Prod.fst).dedup from fun _ member => by simpa using subset member)
  have upper := (fields.map Prod.fst).dedup_sublist.length_le
  have namesUnique : (fields.map Prod.fst).Nodup :=
    List.nodup_iff_length_dedup_eq.mpr (by simp only [List.length_map] at lower upper ⊢; omega)
  exact ite_eq_left ⟨length, namesUnique, subset⟩

/-- A successfully decoded universe record retains its source constructor and both source indices. -/
theorem decode_level_source {doc parsed after line value fields index record}
    (parsedCall : json.Document.parse doc line = ok (.Ok value, parsed))
    (reading : JsonValueReads value (.object fields))
    (called : ingest.decode doc line = ok (.Ok (.Level index record), after)) :
    ∃ number tag part, (RecordJson.object fields).exact ["il", tag] = some () ∧
      (RecordJson.object fields).num "il" = some number ∧ IndexValue index number ∧
      (RecordJson.object fields).field tag = some part ∧ LevelRecordDecoded tag part record := by
  unfold ingest.decode at called
  rw [parsedCall, bind_ok] at called
  simp only [ingest.decode.closure.Insts.CoreOpsFunctionFnTupleShared3StrOptionValue.call,
        core.option.Option.or, core.option.Option.is_some, bind_ok, lift] at called
  repeat' dependency_step called
  all_goals try cases Result.ok_injective called
  all_goals try (solve |
    (exfalso; exact (show (0#i32 : I32) ≠ (1#32#iscalar : I32) by decide) (by assumption)) |
    (exfalso; exact (show (2#i32 : I32) ≠ (1#32#iscalar : I32) by decide) (by assumption)) |
    (exfalso; simp_all))
  all_goals
    obtain ⟨indexSource, indexField, indexRead⟩ := get_some_source reading
      (level_key_reads (key := "il") (by rw [U32.max_eq]; decide)) (by assumption)
    obtain ⟨number, numberRead, indexRead⟩ := index_reads indexRead (by assumption)
    have sourceNumber : (RecordJson.object fields).num "il" = some number := by
      unfold RecordJson.num
      rw [indexField]
      exact numberRead
    have lengthRead := len_reads reading
    obtain ⟨count, counted, countEq⟩ : ∃ count, json.Value.len value = ok count ∧ count.val = 2 :=
      ⟨_, by assumption, by scalar_tac⟩
    rw [counted] at lengthRead
    simp only [spec_ok] at lengthRead
    have length : fields.length = 2 := by omega
    have exactShape (tag : String) (part : RecordJson) (different : tag ≠ "il")
        (partField : (RecordJson.object fields).field tag = some part) :
        (RecordJson.object fields).exact ["il", tag] = some () := by
      apply object_exact_of_keys (by simpa using length) (by simp [different, ne_comm])
      intro key member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · rw [indexField]; rfl
      · rw [partField]; rfl
  all_goals first
    | (obtain ⟨part, partField, partRead⟩ := get_some_source reading
         (level_key_reads (key := "succ") (by rw [U32.max_eq]; decide)) (by assumption)
       obtain ⟨argument, argumentNat, argumentRead⟩ := index_reads partRead (by assumption)
       exact ⟨number, "succ", part, exactShape "succ" part (by decide) partField, sourceNumber, indexRead, partField,
         .succ argumentNat argumentRead⟩)
    | (obtain ⟨part, partField, partRead⟩ := get_some_source reading
         (level_key_reads (key := "param") (by rw [U32.max_eq]; decide)) (by assumption)
       obtain ⟨argument, argumentNat, argumentRead⟩ := index_reads partRead (by assumption)
       exact ⟨number, "param", part, exactShape "param" part (by decide) partField, sourceNumber, indexRead, partField,
         .param argumentNat argumentRead⟩)
    | (obtain ⟨part, partField, partRead⟩ := get_some_source reading
         (level_key_reads (key := "max") (by rw [U32.max_eq]; decide)) (by assumption)
       obtain ⟨a, b, ai, bi, shape, aNat, bNat, aRead, bRead⟩ := pair_reads partRead (by assumption)
       exact ⟨number, "max", part, exactShape "max" part (by decide) partField, sourceNumber, indexRead, partField,
         .max shape aNat bNat aRead bRead⟩)
    | (obtain ⟨part, partField, partRead⟩ := get_some_source reading
         (level_key_reads (key := "imax") (by rw [U32.max_eq]; decide)) (by assumption)
       obtain ⟨a, b, ai, bi, shape, aNat, bNat, aRead, bRead⟩ := pair_reads partRead (by assumption)
       exact ⟨number, "imax", part, exactShape "imax" part (by decide) partField, sourceNumber, indexRead, partField,
         .imax shape aNat bNat aRead bRead⟩)

end
end Kernel.Proof.Reader
