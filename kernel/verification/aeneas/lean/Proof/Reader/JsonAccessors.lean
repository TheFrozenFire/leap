module

public import Proof.Reader.JsonDeterminism

@[expose] public section

open Aeneas Aeneas.Std Result WP

namespace Kernel.Proof.Reader

open Spec

noncomputable section

/-- Stored item lookup is equivalent to lookup at the value's actual arena handle. -/
theorem itemAt_iff {v : json.Value} {item : json.Item} :
    ItemAt v item ↔ json.Value.item v = ok item := by
  constructor
  · exact item_eq
  · intro h
    have hc : (UScalar.cast .Usize v.index).val = v.index.val := by scalar_tac
    simp only [json.Value.item, lift, bind_ok, alloc.vec.Vec.index_slice_index,
      alloc.vec.Vec.index_usize, hc] at h
    split at h <;> simp_all [ItemAt]

/-- Object recognition agrees with the complete mathematical reading. -/
@[step] theorem is_object_reads {v : json.Value} {j : RecordJson} (h : JsonValueReads v j) :
    json.Value.is_object v ⦃ result => result = (match j with | .object _ => true | _ => false) ⦄ := by
  cases h with
  | null hi => simp [json.Value.is_object, hi]
  | bool hi => simp [json.Value.is_object, as_bool_item hi]
  | number hi _ _ => simp [json.Value.is_object, hi]
  | string hi _ =>
    obtain ⟨_, _, _, hi⟩ := as_str_item hi
    simp [json.Value.is_object, hi]
  | array hi _ _ => simp [json.Value.is_object, hi]
  | object hi _ _ => simp [json.Value.is_object, hi]

/-- Container length counts every mathematical member or element, and is zero for scalars. -/
@[step] theorem len_reads {v : json.Value} {j : RecordJson} (h : JsonValueReads v j) :
    json.Value.len v ⦃ result => result.val =
      (match j with | .array xs => xs.length | .object fs => fs.length | _ => 0) ⦄ := by
  cases h with
  | null hi => simp [json.Value.len, hi]
  | bool hi => simp [json.Value.len, as_bool_item hi]
  | number hi _ _ => simp [json.Value.len, hi]
  | string hi _ =>
    obtain ⟨_, _, _, hi⟩ := as_str_item hi
    simp [json.Value.len, hi]
  | array hi hl _ | object hi hl _ =>
    simp only [json.Value.len, hi, bind_ok, spec_ok]
    scalar_tac

/-- Boolean access succeeds exactly for the Boolean in the mathematical value. -/
theorem as_bool_reads_iff {v : json.Value} {j : RecordJson} {b : Bool}
    (h : JsonValueReads v j) : json.Value.as_bool v = ok (.Ok b) ↔ j = .bool b := by
  constructor
  · intro hb
    exact jsonValueReads_functional h (.bool hb)
  · rintro rfl
    cases h
    assumption

/-- String access returns the decoded mathematical string, independently of borrowing or allocation. -/
theorem as_str_reads {v : json.Value} {text : String} {cow : alloc.borrow.Cow Str String}
    (h : JsonValueReads v (.string text)) (hs : json.Value.as_str v = ok (.Ok cow)) :
    CowStringReads cow text := by
  cases h with
  | string hi ht =>
    rw [hs] at hi
    cases core.result.Result.Ok.inj (Result.ok_injective hi)
    exact ht

/-- An array iterator reads exactly its remaining links; its end is determined by their count. -/
def ElementsRead (it : json.Elements) (xs : List RecordJson) : Prop :=
  JsonArrayReads it.array it.next.val xs ∧ it.end.val = it.next.val + xs.length

/-- A successful generated array accessor agrees with every mathematical element, with no separate arithmetic precondition. -/
theorem elements_ok_reads {v : json.Value} {xs : List RecordJson} {it : json.Elements}
    (h : JsonValueReads v (.array xs)) (he : json.Value.elements v = ok (.Ok it)) :
    ElementsRead it xs := by
  cases h with
  | array hi hl hr =>
    rename_i first len
    unfold json.Value.elements at he
    rw [hi, bind_ok] at he
    simp only [lift, bind_ok] at he
    obtain ⟨stop, hstop, he⟩ := Shell.bind_eq_ok he
    have hs := UScalar.add_equiv first len
    rw [hstop] at hs
    simp only [Result.match.ok] at hs
    cases core.result.Result.Ok.inj (Result.ok_injective he)
    refine ⟨?_, ?_⟩
    · have hcast : (UScalar.cast .Usize first).val = first.val := by scalar_tac
      simpa only [hcast] using hr
    · scalar_tac

/-- Array access initializes an iterator for every element of the mathematical array. -/
@[step] theorem elements_reads {v : json.Value} {xs : List RecordJson}
    (h : JsonValueReads v (.array xs))
    (hb : ∀ first len, json.Value.item v = ok (.Array first len) → first.val + len.val ≤ U32.max) :
    json.Value.elements v ⦃ result => ∃ it, result = .Ok it ∧ ElementsRead it xs ⦄ := by
  cases h with
  | array hi hl hr =>
    apply spec_mono (elements_spec (itemAt_iff.mpr hi) (hb _ _ hi))
    rintro _ ⟨it, rfl, harr, hnext, hend⟩
    refine ⟨it, rfl, ?_, ?_⟩
    · simpa only [harr, hnext] using hr
    · omega

/-- Each generated iterator step yields precisely the mathematical head and retains the complete tail; the empty array yields no value. -/
@[step] theorem elements_next_reads {it : json.Elements} {xs : List RecordJson}
    (h : ElementsRead it xs) :
    json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.next it ⦃ result =>
      ElementsRead result.2 xs.tail ∧
        (match result.1, xs with
         | none, [] => True
         | some v, j :: _ => JsonValueReads v j
         | _, _ => False) ⦄ := by
  obtain ⟨hr, hend⟩ := h
  cases hr with
  | nil =>
    have he : it.next = it.end := by scalar_tac
    simp [elements_done it he, ElementsRead, JsonArrayReads.nil, hend]
  | cons hlink hv hs =>
    have hbound : it.next.val < it.end.val := by simp only [List.length_cons] at hend; omega
    apply spec_mono (elements_next_spec hlink hbound)
    rintro _ ⟨next, rfl, harr, he, hn⟩
    simp only [List.tail_cons]
    refine ⟨⟨?_, ?_⟩, hv⟩
    · simpa only [harr, hn] using hs
    · rw [he, hn]
      simp only [List.length_cons] at hend
      omega

end

end Kernel.Proof.Reader
