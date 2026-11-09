import Proof.Reader.JsonArrays
import Proof.Reader.JsonObjectShape
import Proof.Native.FixedLiterals

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader
open Spec
noncomputable section

/-- A runtime JSON key has its structural UTF-8 spelling. -/
theorem source_key_reads {key : String}
    (small : key.toByteArray.size ≤ U32.max) : StrReads (toStr key) key :=
  str_of_string_reads (Native.FixedEval.runtime_string_eq key small)

/-- A present executable field has the same complete mathematical child reading. -/
theorem object_get_source {value fields key text child}
    (reading : JsonValueReads value (.object fields)) (keyRead : StrReads key text)
    (called : json.Value.get value key = ok (some child)) :
    ∃ source, (RecordJson.object fields).field text = some source ∧ JsonValueReads child source := by
  have found := get_object_reads reading keyRead called
  cases fieldAt : (RecordJson.object fields).field text with
  | none => rw [fieldAt] at found; exact found.elim
  | some source => exact ⟨source, rfl, by simpa only [FieldResultReads, fieldAt] using found⟩

/-- Exact object membership and cardinality determine its duplicate-free member shape. -/
theorem object_exact_of_keys {fields : List (String × RecordJson)} {keys : List String}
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

end
end Kernel.Proof.Reader
