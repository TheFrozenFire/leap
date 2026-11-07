module

public import Proof.Spec.History

@[expose] public section

open Aeneas Aeneas.Std Result WP

namespace Kernel.Proof.Reader

open Spec

noncomputable section

/-- A value's item is read from the actual document arena. -/
def ItemAt (v : json.Value) (item : json.Item) : Prop :=
  v.doc.items.val[v.index.val]? = some item

/-- A successful generated item lookup agrees with the document arena. -/
theorem item_eq {v : json.Value} {item : json.Item} (h : ItemAt v item) :
    json.Value.item v = ok item := by
  unfold json.Value.item
  have hb : v.index.val ≤ UScalar.cMax .Usize := by
    have hi := List.getElem?_eq_some_iff.mp h
    have hs := v.doc.items.property
    scalar_tac
  have hc : (UScalar.cast .Usize v.index).val = v.index.val := by scalar_tac
  simp only [lift, bind_ok, alloc.vec.Vec.index_slice_index,
    alloc.vec.Vec.index_usize, hc]
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp h
  simp [hi, he]

/-- Boolean access reads precisely the Boolean stored in the document. -/
theorem as_bool_eq {v : json.Value} {b : Bool} (h : ItemAt v (.Bool b)) :
    json.Value.as_bool v = ok (.Ok b) := by
  simp [json.Value.as_bool, item_eq h]

/-- A successful field access has exactly the same value as the generated optional lookup. -/
theorem field_iff_get {v : json.Value} {key : Str} {out : json.Value} :
    json.Value.field v key = ok (.Ok out) ↔ json.Value.get v key = ok (some out) := by
  constructor
  · intro h
    unfold json.Value.field at h
    obtain ⟨o, ho, h⟩ := Shell.bind_eq_ok h
    cases o with
    | some x =>
      simp only [core.option.Option.ok_or_else, Result.ok.injEq,
        core.result.Result.Ok.injEq] at h
      simpa [h] using ho
    | none =>
      simp only [core.option.Option.ok_or_else] at h
      obtain ⟨_, _, h⟩ := Shell.bind_eq_ok h
      simp at h
  · intro h
    simp [json.Value.field, h, core.option.Option.ok_or_else]

/-- Retargeting a value preserves the document and input text. -/
theorem at_eq (v : json.Value) (i : U32) :
    json.Value.at v i = ok { v with index := i } := rfl

/-- A finished generated array iterator preserves its state and yields no element. -/
theorem elements_done (it : json.Elements) (h : it.next = it.end) :
    json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.next it = ok (none, it) := by
  simp [json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.next, h]

/-- Array access initializes an iterator over exactly the stored link interval. -/
@[step] theorem elements_spec {v : json.Value} {first len : U32}
    (h : ItemAt v (.Array first len)) (hb : first.val + len.val ≤ U32.max) :
    json.Value.elements v ⦃ result => ∃ it, result = .Ok it ∧ it.array = v ∧
      it.next.val = first.val ∧ it.end.val = first.val + len.val ⦄ := by
  unfold json.Value.elements
  rw [item_eq h, bind_ok]
  simp only [lift, bind_ok]
  step as ⟨stop, hstop⟩
  refine ⟨_, rfl, rfl, ?_, ?_⟩ <;> scalar_tac

/-- A generated array iteration returns the next document link and advances by precisely one. -/
@[step] theorem elements_next_spec {it : json.Elements} {id : U32}
    (hlink : it.array.doc.links.val[it.next.val]? = some id)
    (hbound : it.next.val < it.end.val) :
    json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.next it ⦃ result =>
      ∃ next, result = (some { it.array with index := id }, next) ∧
        next.array = it.array ∧ next.end = it.end ∧ next.next.val = it.next.val + 1 ⦄ := by
  have hne : it.next ≠ it.end := by scalar_tac
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hlink
  unfold json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.next
  rw [ite_eq_right hne]
  step as ⟨entry, hentry⟩
  step as ⟨next, hnext⟩
  simp only [json.Value.at, bind_ok, spec_ok]
  refine ⟨{ it with next := next }, ?_, rfl, rfl, hnext⟩
  simp_all

/-- A leading plus is not a hexadecimal digit of the declarative JSON grammar. -/
theorem plus_not_hex (n : Nat) : ¬ HexDigit '+' n := by
  simp [HexDigit]

/-- A four-character sequence starting with plus cannot be a JSON Unicode escape's hex quad. -/
theorem plus_not_quad (a b c : Char) (n : Nat) : ¬ HexQuad ['+', a, b, c] n := by
  rintro ⟨_, _, _, _, _, _, _, _, he, hx, _⟩
  cases he
  exact plus_not_hex _ hx

end

end Kernel.Proof.Reader
