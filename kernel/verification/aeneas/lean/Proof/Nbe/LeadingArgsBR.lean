import Proof.Nbe.ReductionLeading

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace Kernel.Proof.Nbe

private abbrev pred := nbe.View.leading_args.closure.Insts.CoreOpsFunctionFnMutTupleShared2ElimBool
private abbrev iterInst := core.iter.traits.iterator.IteratorSliceIter nbe.Elim

private theorem position_loop :
    ∀ iter p index result rest,
      StdModel.positionLoop iterInst pred iter p index = ok (result, rest) →
      ∀ (R : Rd) es, List.Forall₂ (Reads R .elim) (iter.slice.val.drop iter.i) es →
      match result with
      | none => (leadingArgs es).1.length = es.length
      | some j => j.val = index.val + (leadingArgs es).1.length := by
  partial_induct StdModel.positionLoop
  intro rec ih iter p index result rest hc R es hr
  dsimp only at hc
  unfold core.slice.iter.IteratorSliceIter.next at hc
  split at hc
  · next bound =>
    simp only [bind_ok] at hc
    dsimp! at hc
    rw [List.drop_eq_getElem_cons bound] at hr
    generalize heq : iter.slice.val[iter.i] = el at hr hc
    cases hr with
    | cons he hr =>
      cases he with
      | app hv =>
        simp only [nbe.View.leading_args.closure.Insts.CoreOpsFunctionFnMutTupleShared2ElimBool.call_mut,
          bind_ok] at hc
        dsimp! at hc
        obtain ⟨nextIndex, hadd, hc⟩ := bind_eq_ok hc
        have ht := ih _ _ _ _ _ hc R _ hr
        have hi := UScalar.add_equiv index 1#usize
        rw [hadd] at hi
        have hi := hi.2.1
        cases result <;> simp_all [leadingArgs]; omega
      | proj hn =>
        simp only [nbe.View.leading_args.closure.Insts.CoreOpsFunctionFnMutTupleShared2ElimBool.call_mut,
          bind_ok] at hc
        dsimp! at hc
        cases Result.ok_injective hc
        simp [leadingArgs]
  · next bound =>
    simp only [bind_ok] at hc
    dsimp! at hc
    cases Result.ok_injective hc
    have empty : iter.slice.val.drop iter.i = [] := List.drop_eq_nil_of_le (by simpa [Slice.len] using Nat.le_of_not_gt bound)
    rw [empty] at hr
    cases hr
    rfl
end Kernel.Proof.Nbe

namespace Kernel.Proof.Nbe
private theorem split_spec {R : Rd} {G : Ghost} {key o els es}
    (hr : List.Forall₂ (Reads R .elim) els es) (ho : ElimsOrigins G.handles o els)
    (hb : ∀ k, key k → CElim.BelowAll k es) :
    List.Forall₂ (fun el a => ∃ v, el = .App v ∧ ReadsVal R v a ∧ ScopedBy key a ∧
      UsableBy o (G.handles.val v)) (els.take (leadingArgs es).1.length) (leadingArgs es).1 ∧
    List.Forall₂ (Reads R .elim) (els.drop (leadingArgs es).1.length) (leadingArgs es).2 ∧
    ElimsOrigins G.handles o (els.drop (leadingArgs es).1.length) ∧
    (∀ k, key k → CElim.BelowAll k (leadingArgs es).2) := by
  induction hr with
  | nil => exact ⟨.nil, .nil, ho, hb⟩
  | @cons el ce els es he hr ih =>
    cases he with
    | @app v a hv =>
      have ht := ih (fun v hm => ho v (List.mem_cons_of_mem _ hm))
        (fun k hk => (hb k hk).2)
      refine ⟨?_, ht.2⟩
      simp only [leadingArgs, List.length_cons, List.take_succ_cons]
      exact .cons ⟨v, rfl, hv, fun k hk => (hb k hk).1, ho v (by simp)⟩ ht.1
    | proj hn =>
      exact ⟨.nil, .cons (.proj hn) hr, ho, hb⟩

private abbrev mapInst := core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
  (core.iter.traits.iterator.IteratorSliceIter nbe.Elim)
  nbe.View.leading_args.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2ElimV
private abbrev MapIt := core.iter.adapters.map.Map (core.slice.iter.Iter nbe.Elim)
  nbe.View.leading_args.closure_1

private theorem collect_loop {P : nbe.V → CVal → Prop} {els cs}
    (hr : List.Forall₂ (fun el a => ∃ v, el = .App v ∧ P v a) els cs) :
    ∀ (it : MapIt) acc codes vs, it.iter.slice.val.drop it.iter.i = els →
      List.Forall₂ P acc codes →
      alloc.vec.FromIteratorVec.iterToList mapInst it acc = ok vs →
      List.Forall₂ P vs (codes.reverse ++ cs) := by
  induction hr with
  | nil =>
    intro it acc codes vs hit ha hc
    rw [alloc.vec.FromIteratorVec.iterToList.eq_def] at hc
    simp only [mapInst, core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
      StdModel.mapIterator, StdModel.mapNext] at hc
    unfold core.slice.iter.IteratorSliceIter.next at hc
    split at hc
    · next bound =>
      have hd := List.drop_eq_getElem_cons bound
      rw [hit] at hd
      cases hd
    · simp only [bind_ok] at hc
      repeat' (first | dsimp! at hc | simp only [bind_ok] at hc)
      cases Result.ok_injective hc
      simpa using List.rel_reverse ha
  | @cons el a els cs he hr ih =>
    intro it acc codes vs hit ha hc
    obtain ⟨v, rfl, hv⟩ := he
    rw [alloc.vec.FromIteratorVec.iterToList.eq_def] at hc
    simp only [mapInst, core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
      StdModel.mapIterator, StdModel.mapNext] at hc
    unfold core.slice.iter.IteratorSliceIter.next at hc
    split at hc
    · next bound =>
      have heq := (List.drop_eq_getElem_cons bound).symm.trans hit
      have head := (List.cons.inj heq).1
      have tail := (List.cons.inj heq).2
      change it.iter.slice[it.iter.i] = .App v at head
      simp only [bind_ok,
        nbe.View.leading_args.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2ElimV.call_mut] at hc
      rw [head] at hc
      repeat' (first | dsimp! at hc | simp only [bind_ok] at hc)
      have ht := ih _ _ _ vs tail (.cons hv ha) hc
      simpa [List.reverse_cons, List.append_assoc] using ht
    · next bound =>
      have empty := List.drop_eq_nil_of_le (show it.iter.slice.val.length ≤ it.iter.i by simpa [Slice.len] using Nat.le_of_not_gt bound)
      rw [empty] at hit
      contradiction
end Kernel.Proof.Nbe

namespace Kernel.Proof.Nbe.NeedsBR
/-- Leading argument extraction retains the spine's codes, origins and bounds. -/
theorem leadingArgs_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    LeadingArgsSpec W names := by
  intro view G sp es key o args rest hH hr ho hb hc
  unfold nbe.View.leading_args at hc
  obtain ⟨elims, helims, hc⟩ := bind_eq_ok hc
  have he := elims_spec hr helims
  have hor := elims_origins hH hr ho helims
  simp only [smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref,
    core.slice.Slice.iter, bind_ok] at hc
  obtain ⟨⟨op, iter⟩, hpos, hc⟩ := bind_eq_ok hc
  have hp := position_loop _ _ _ _ _ hpos ⟨names, view.s, view.env⟩ es (by simpa [alloc.vec.Vec.val] using he)
  obtain ⟨len, hlen, hc⟩ := bind_eq_ok hc
  have lenval : len.val = elims.data.val.length := by
    simp only [smallvec.SmallVec.len] at hlen
    cases Result.ok_injective hlen
    rfl
  have hs : (core.option.Option.unwrap_or op len).val = (leadingArgs es).1.length := by
    cases op with
    | none => exact lenval.trans (he.length_eq.trans hp.symm)
    | some j => simpa [core.option.Option.unwrap_or] using hp

  simp only [lift, bind_ok] at hc
  obtain ⟨pre, hprefix, hc⟩ := bind_eq_ok hc
  have hpref : pre.val = elims.data.val.take (leadingArgs es).1.length := by
    simp only [smallvec.SmallVec.Insts.CoreOpsIndexIndex.index,
      core.slice.index.SliceIndexRangeToUsizeSlice.index] at hprefix
    split at hprefix
    · cases Result.ok_injective hprefix
      simp [List.slice, alloc.vec.Vec.val, hs]
    · simp at hprefix
  simp only [core.iter.traits.iterator.Iterator.map.default, bind_ok] at hc
  obtain ⟨out, hcollect, hc⟩ := bind_eq_ok hc
  obtain ⟨suffix, hsuffix, hc⟩ := bind_eq_ok hc
  have hsuf : suffix.val = elims.data.val.drop (leadingArgs es).1.length := by
    simp only [smallvec.SmallVec.Insts.CoreOpsIndexIndex.index,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index] at hsuffix
    split at hsuffix
    · cases Result.ok_injective hsuffix
      simp [alloc.vec.Vec.val, hs]
    · simp at hsuffix
  simp only [smallvec.SmallVec.from_slice, bind_ok] at hc
  cases Result.ok_injective hc
  obtain ⟨hargs, hrest, hoRest, hbRest⟩ := split_spec he hor hb
  refine ⟨?_, ?_, ?_, hbRest⟩
  · unfold core.iter.traits.iterator.Iterator.collect.default at hcollect
    dsimp only [smallvec.SmallVec.Insts.CoreIterTraitsCollectFromIterator] at hcollect
    unfold smallvec.SmallVec.Insts.CoreIterTraitsCollectFromIterator.from_iter
      alloc.vec.FromIteratorVec.from_iter at hcollect
    simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok,
      Aeneas.Std.bind_assoc] at hcollect
    obtain ⟨vs, hvs, hcollect⟩ := bind_eq_ok hcollect
    have hva := collect_loop hargs _ [] [] vs (by simpa using hpref) .nil hvs
    split at hcollect
    · obtain ⟨data, hd, hcollect⟩ := bind_eq_ok hcollect
      cases Result.ok_injective hd
      cases Result.ok_injective hcollect
      simpa [ArgsIn] using hva
    · simp at hcollect
  · simpa [alloc.vec.Vec.val, hsuf] using hrest
  · simpa [alloc.vec.Vec.val, hsuf] using hoRest
end Kernel.Proof.Nbe.NeedsBR
