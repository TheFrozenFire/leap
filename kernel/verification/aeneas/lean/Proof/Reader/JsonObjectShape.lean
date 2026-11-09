import Proof.Reader.JsonMembers

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Reader
open Spec
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- Successful exact-shape scanning finds every requested field in the complete object. -/
theorem exactly_loop_present (fields : List (String × RecordJson)) : ∀ iter value out keys,
    StdModel.any (core.iter.traits.iterator.IteratorSliceIter Str)
      ingest.exactly.closure.Insts.CoreOpsFunctionFnMutTupleShared0Shared1StrBool iter value = ok (false, out) →
    JsonValueReads value (.object fields) →
    List.Forall₂ StrReads (iter.slice.val.drop iter.i) keys →
    ∀ key ∈ keys, ((RecordJson.object fields).field key).isSome := by
  partial_induct StdModel.any
  intro loop ih iter value out keys called reading keyRead
  dsimp! only at called
  obtain ⟨⟨item, next⟩, stepped, called⟩ := bind_eq_ok called
  unfold core.slice.iter.IteratorSliceIter.next at stepped
  split at stepped
  · rename_i bound
    cases Result.ok_injective stepped
    have drop : iter.slice.val.drop iter.i = iter.slice[iter.i] :: iter.slice.val.drop (iter.i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using bound)]
      rfl
    rw [drop] at keyRead
    cases keyRead with
    | @cons _ key _ keys head tail =>
      obtain ⟨⟨answer, nextValue⟩, tested, called⟩ := bind_eq_ok called
      simp only [ingest.exactly.closure.Insts.CoreOpsFunctionFnMutTupleShared0Shared1StrBool.call_mut] at tested
      obtain ⟨found, accessed, tested⟩ := bind_eq_ok tested
      cases Result.ok_injective tested
      have accessedRead := get_object_reads reading head accessed
      dsimp! only at called
      split at called
      · cases Result.ok_injective called
      · rename_i no
        have present : ((RecordJson.object fields).field key).isSome := by
          cases found with
          | none => simp [core.option.Option.is_none] at no
          | some child =>
            cases source : (RecordJson.object fields).field key with
            | none => rw [source] at accessedRead; exact accessedRead.elim
            | some source => rfl
        intro key member
        rcases List.mem_cons.mp member with rfl | member
        · exact present
        · exact ih _ _ _ _ called reading tail key member
  · rename_i done
    cases Result.ok_injective stepped
    have empty : iter.slice.val.drop iter.i = [] := List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt done)
    rw [empty] at keyRead
    cases keyRead
    simp

/-- Exact object validation retains the original value and establishes the declarative duplicate-free shape. -/
theorem exactly_object_reads {value fields keys texts out}
    (reading : JsonValueReads value (.object fields))
    (keyRead : List.Forall₂ StrReads keys.val texts) (unique : texts.Nodup)
    (called : ingest.exactly value keys = ok (.Ok out)) :
    out = value ∧ (RecordJson.object fields).exact texts = some () := by
  have lengthRead := len_reads reading
  unfold ingest.exactly at called
  obtain ⟨count, counted, called⟩ := bind_eq_ok called
  dsimp! only at called
  rw [counted] at lengthRead
  simp only [WP.spec_ok] at lengthRead
  split at called
  · repeat' dependency_step called
    all_goals cases Result.ok_injective called
  · rename_i sameLength
    simp only [core.slice.Slice.iter, bind_ok] at called
    obtain ⟨⟨missing, rest⟩, scanned, called⟩ := bind_eq_ok called
    dsimp! only at called
    split at called
    · repeat' dependency_step called
      all_goals cases Result.ok_injective called
    · rename_i complete
      have missingFalse : missing = false := by cases missing <;> simp_all
      subst missing
      have present := exactly_loop_present fields _ _ _ _ scanned reading
        (by simpa only [List.drop_zero] using keyRead)
      cases Result.ok_injective called
      refine ⟨rfl, ?_⟩
      have lengthEq : fields.length = texts.length := by
        have numeric : count.val = keys.val.length := by simpa using sameLength
        exact lengthRead.symm.trans (numeric.trans keyRead.length_eq)
      have subset : texts ⊆ fields.map Prod.fst := by
        intro key member
        obtain ⟨source, found⟩ := Option.isSome_iff_exists.mp (present key member)
        simp only [RecordJson.field, Option.map_eq_some_iff] at found
        obtain ⟨field, searched, _⟩ := found
        have matched := List.find?_some searched
        exact List.mem_map.mpr ⟨field, List.mem_of_find?_eq_some searched, by simpa using matched⟩
      have lower := unique.length_le_of_subset
        (show texts ⊆ (fields.map Prod.fst).dedup from fun _ member => by simpa using subset member)
      have upper := (fields.map Prod.fst).dedup_sublist.length_le
      have namesUnique : (fields.map Prod.fst).Nodup :=
        List.nodup_iff_length_dedup_eq.mpr (by simp only [List.length_map] at lower upper ⊢; omega)
      have included : ∀ key ∈ texts, key ∈ fields.map Prod.fst := fun _ member => subset member
      change (if fields.length = texts.length ∧ (fields.map Prod.fst).Nodup ∧
        ∀ key ∈ texts, key ∈ fields.map Prod.fst then some () else none) = some ()
      rw [ite_eq_left ⟨lengthEq, namesUnique, included⟩]

end
end Kernel.Proof.Reader
