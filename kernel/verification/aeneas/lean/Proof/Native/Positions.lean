import Proof.Native.Matching

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Native

/-- A successful primitive-handle position scan returns the first matching
position in the remaining slice, offset by its scalar loop counter. -/
theorem position_loop_eq (pred : core.ops.function.FnMut U32 U32 Bool)
    (hp : ∀ p x, pred.call_mut p x = ok (decide (x = p), p)) :
    ∀ iter p index out,
      StdModel.positionLoop (core.iter.traits.iterator.IteratorSliceIter U32) pred iter p index = ok out →
      out.1.map UScalar.val =
        ((iter.slice.val.drop iter.i).findIdx? (fun x => decide (x = p))).map (· + index.val) := by
  partial_induct StdModel.positionLoop
  intro rec ih iter p index out h
  dsimp only at h
  obtain ⟨⟨item, rest⟩, hn, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hn
  split at hn
  · next hlt =>
    cases Result.ok_injective hn
    try dsimp! (config := {zeta := true, iota := true, proj := true}) at h
    simp only [hp, bind_ok] at h
    try dsimp! (config := {zeta := true, iota := true, proj := true}) at h
    have helem : iter.slice[iter.i]'hlt = iter.slice.val[iter.i]'hlt := rfl
    rw [helem] at h
    rw [List.drop_eq_getElem_cons hlt, List.findIdx?_cons]
    by_cases heq : iter.slice.val[iter.i] = p
    · simp only [heq, decide_true, ite_true] at h ⊢
      cases Result.ok_injective h
      simp
    · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨nextIndex, hi, h⟩ := bind_eq_ok h
      have hv := UScalar.add_equiv index 1#usize
      rw [hi] at hv
      have hv : nextIndex.val = index.val + 1 := by simpa using hv.2.1
      have hr := ih _ _ _ _ h
      rw [hr]
      simp only [Option.map_map, Function.comp_def]
      congr 1
      funext i
      omega
  · next hge =>
    cases Result.ok_injective hn
    try dsimp! (config := {zeta := true, iota := true, proj := true}) at h
    cases Result.ok_injective h
    rw [List.drop_eq_nil_iff.mpr (by simpa using hge)]
    rfl

/-- The parameter position operation is a first-position lookup in its slice. -/
theorem position_eq (pred : core.ops.function.FnMut U32 U32 Bool)
    (hp : ∀ p x, pred.call_mut p x = ok (decide (x = p), p))
    {xs : Slice U32} {p out}
    (h : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position pred
      ⟨xs, 0⟩ p = ok out) :
    out.1.map UScalar.val = xs.val.findIdx? (fun x => decide (x = p)) := by
  simpa using
    position_loop_eq pred hp _ _ 0#usize _ h

/-- The actual declaration's parameter scan reads raw handle positions. -/
theorem actual_position_eq {xs : Slice U32} {p out}
    (h : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
      native.Match.level.closure.Insts.CoreOpsFunctionFnMutTupleShared2U32Bool
      ⟨xs, 0⟩ p = ok out) :
    out.1.map UScalar.val = xs.val.findIdx? (fun x => decide (x = p)) :=
  position_eq _ (by intros; simp [native.Match.level.closure.Insts.CoreOpsFunctionFnMutTupleShared2U32Bool.call_mut, core.cmp.impls.PartialEqU32.eq, lift]) h

/-- The reference declaration's parameter scan reads raw handle positions. -/
theorem reference_position_eq {xs : Slice U32} {p out}
    (h : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
      native.Match.level.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2U32Bool
      ⟨xs, 0⟩ p = ok out) :
    out.1.map UScalar.val = xs.val.findIdx? (fun x => decide (x = p)) :=
  position_eq _ (by intros; simp [native.Match.level.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2U32Bool.call_mut, core.cmp.impls.PartialEqU32.eq, lift]) h

end Kernel.Proof.Native
