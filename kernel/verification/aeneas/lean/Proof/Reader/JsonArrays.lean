import Proof.Reader.NaturalAccessors

import Proof.Nbe.Extend

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader
open Spec
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- A successful array accessor identifies the complete mathematical array. -/
theorem elements_source {value source iter}
    (reading : JsonValueReads value source)
    (called : json.Value.elements value = ok (.Ok iter)) :
    ∃ elements, source = .array elements ∧ ElementsRead iter elements := by
  cases reading with
  | array item count children =>
    exact ⟨_, rfl, elements_ok_reads (.array item count children) called⟩
  | null item | number item _ _ | object item _ _ =>
    simp only [json.Value.elements, item, bind_ok] at called
    obtain ⟨_, _, called⟩ := bind_eq_ok called
    cases Result.ok_injective called
  | bool stored =>
    simp only [json.Value.elements, as_bool_item stored, bind_ok] at called
    obtain ⟨_, _, called⟩ := bind_eq_ok called
    cases Result.ok_injective called
  | string stored _ =>
    obtain ⟨_, _, _, item⟩ := as_str_item stored
    simp only [json.Value.elements, item, bind_ok] at called
    obtain ⟨_, _, called⟩ := bind_eq_ok called
    cases Result.ok_injective called

/-- Collecting an array retains every remaining source element in order after the accumulator. -/
theorem elements_collect_loop : ∀ iter acc out elements,
    ElementsRead iter elements →
    alloc.vec.FromIteratorVec.iterToList
      json.Elements.Insts.CoreIterTraitsIteratorIteratorValue iter acc = ok out →
    ∃ tail, out = acc.reverse ++ tail ∧ List.Forall₂ JsonValueReads tail elements := by
  partial_induct alloc.vec.FromIteratorVec.iterToList
  intro loop ih iter acc out elements reading called
  dsimp! only at called
  obtain ⟨⟨item, next⟩, stepped, called⟩ := bind_eq_ok called
  have step := elements_next_reads reading
  rw [stepped] at step
  simp only [spec_ok] at step
  cases elements with
  | nil =>
    cases item with
    | none =>
      cases Result.ok_injective called
      exact ⟨[], by simp, .nil⟩
    | some value => exact step.2.elim
  | cons source sources =>
    cases item with
    | none => exact step.2.elim
    | some value =>
      obtain ⟨tail, shape, tailRead⟩ := ih _ _ _ sources step.1 called
      exact ⟨value :: tail, by simpa only [List.reverse_cons, List.append_assoc,
        List.singleton_append] using shape, .cons step.2 tailRead⟩

/-- The generated vector collector preserves the entire array reading in source order. -/
theorem elements_collect_reads {iter elements out}
    (reading : ElementsRead iter elements)
    (called : core.iter.traits.iterator.Iterator.collect.default
      json.Elements.Insts.CoreIterTraitsIteratorIteratorValue
      (core.iter.traits.collect.FromIteratorVec json.Value) iter = ok out) :
    List.Forall₂ JsonValueReads out.val elements := by
  change alloc.vec.FromIteratorVec.from_iter
    (core.iter.traits.collect.IntoIterator.Blanket
      json.Elements.Insts.CoreIterTraitsIteratorIteratorValue) iter = ok out at called
  unfold alloc.vec.FromIteratorVec.from_iter at called
  simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at called
  obtain ⟨values, collected, called⟩ := bind_eq_ok called
  obtain ⟨tail, shape, tailRead⟩ := elements_collect_loop iter [] values elements reading collected
  split at called
  · cases Result.ok_injective called
    simpa only [alloc.vec.Vec.from_val, List.reverse_nil, List.nil_append] using shape ▸ tailRead
  · simp at called

/-- Pair decoding retains both original mathematical universe indices in order. -/
theorem pair_reads {value source left right}
    (reading : JsonValueReads value source)
    (called : ingest.pair value = ok (.Ok (left, right))) :
    ∃ a b ai bi, source.elements = some [a, b] ∧
      a.nat = some ai ∧ b.nat = some bi ∧ IndexValue left ai ∧ IndexValue right bi := by
  unfold ingest.pair at called
  obtain ⟨iteratorResult, accessed, called⟩ := bind_eq_ok called
  cases iteratorResult with
  | Err error => cases Result.ok_injective called
  | Ok iter =>
    obtain ⟨elements, rfl, elementsRead⟩ := elements_source reading accessed
    obtain ⟨values, collected, called⟩ := bind_eq_ok called
    have valuesRead := elements_collect_reads elementsRead collected
    dsimp! only at called
    split at called
    · obtain ⟨_, _, called⟩ := bind_eq_ok called
      cases Result.ok_injective called
    · rename_i pairLength
      obtain ⟨first, firstCall, called⟩ := bind_eq_ok called
      obtain ⟨firstResult, firstDecoded, called⟩ := bind_eq_ok called
      cases firstResult with
      | Err error => cases Result.ok_injective called
      | Ok firstIndex =>
        obtain ⟨second, secondCall, called⟩ := bind_eq_ok called
        obtain ⟨secondResult, secondDecoded, called⟩ := bind_eq_ok called
        cases secondResult with
        | Err error => cases Result.ok_injective called
        | Ok secondIndex =>
          cases core.result.Result.Ok.inj (Result.ok_injective called)
          have length : values.val.length = 2 := by scalar_tac
          have firstStored := Nbe.vec_index firstCall
          have secondStored := Nbe.vec_index secondCall
          have shape : values.val = [first, second] := by
            cases h : values.val with
            | nil => simp [h] at length
            | cons x xs =>
              cases xs with
              | nil => simp [h] at length
              | cons y ys =>
                have empty : ys = [] := by simpa [h] using length
                subst ys
                simp only [h, UScalar.ofNatCore_val_eq, List.getElem?_cons_zero,
                  List.getElem?_cons_succ, Option.some.injEq] at firstStored secondStored
                subst x; subst y
                rfl
          rw [shape] at valuesRead
          cases valuesRead with
          | cons aRead tail =>
            cases tail with
            | cons bRead tail =>
              cases tail
              obtain ⟨ai, aNat, aiRead⟩ := index_reads aRead firstDecoded
              obtain ⟨bi, bNat, biRead⟩ := index_reads bRead secondDecoded
              exact ⟨_, _, ai, bi, rfl, aNat, bNat, aiRead, biRead⟩

end
end Kernel.Proof.Reader
