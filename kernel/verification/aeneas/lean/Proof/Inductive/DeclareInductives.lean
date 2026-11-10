import Proof.Inductive.Declare
import Proof.Inductive.ConstructorOrder

open Aeneas Aeneas.Std Result WP Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- An installed type former retains its signature and receives the block's common parameter count, ordered membership and computed recursion flag. -/
def formerDeclaration (np : Usize) (names : alloc.vec.Vec U32) (recursive : Bool)
    (i : inductive.Ind) : env.Decl :=
  { i.d with
    kind := .Inductive np i.indices i.ctors recursive i.reflexive i.nested names
    identity := some (.Inductive i.params i.indices i.ctors i.all i.nested i.recursive i.reflexive i.d.unsafe_) }

private abbrev nameIterator :=
  core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (core.iter.traits.iterator.IteratorSliceIter inductive.Ind)
    inductive.declare_inductives.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndU32

private theorem collect_names_loop :
    ∀ iter acc out, alloc.vec.FromIteratorVec.iterToList nameIterator iter acc = ok out →
      out = acc.reverse ++ (iter.iter.slice.val.drop iter.iter.i).map (·.d.name) := by
  partial_induct alloc.vec.FromIteratorVec.iterToList
  intro rec ih iter acc out h
  dsimp only at h
  unfold core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next
    StdModel.mapIterator StdModel.mapNext at h
  dsimp only at h
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · next hbound =>
    simp only [bind_ok,
      inductive.declare_inductives.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndU32.call_mut] at h
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    simp only [bind_ok] at h
    change rec ⟨{ iter.iter with i := iter.iter.i + 1 }, ()⟩
      (iter.iter.slice.val[iter.iter.i].d.name :: acc) = ok out at h
    have hi := ih _ _ _ h
    rw [List.drop_eq_getElem_cons hbound, List.map_cons]
    simpa [List.reverse_cons, List.append_assoc] using hi
  · simp only [bind_ok] at h
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    simp only [bind_ok] at h
    cases Result.ok_injective h
    have hi : iter.iter.slice.val.length ≤ iter.iter.i := by scalar_tac
    simp [List.drop_eq_nil_iff.mpr hi]

/-- The generated type-former installation loop inserts precisely its remaining declarations with complete final metadata. -/
theorem declare_inductives_loop_spec (inds : Slice inductive.Ind) (first : inductive.Ind)
    (head : Slice.index_usize inds 0#usize = ok first)
    (recursive : Bool) (names : alloc.vec.Vec U32) :
    ∀ iter input after,
      inductive.declare_inductives_loop inds iter input recursive names = ok (.Ok (), after) →
      ∃ e, after = { input with env := e } ∧
        Insertions input.env e
          ((iter.slice.val.drop iter.i).map (formerDeclaration first.params names recursive)) := by
  partial_induct inductive.declare_inductives_loop
  intro rec ih iter input after h
  dsimp only at h
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · next hbound =>
    simp only [bind_ok] at h
    obtain ⟨cloned, hc, h⟩ := bind_eq_ok h
    have he := Reader.declaration_clone_result hc
    subst cloned
    obtain ⟨ctors, hc, h⟩ := bind_eq_ok h
    have he := Reader.vec_clone_result (clone := core.clone.CloneU32) (fun _ => rfl) hc
    subst ctors
    obtain ⟨members, hm, h⟩ := bind_eq_ok h
    have he := Reader.vec_clone_result (clone := core.clone.CloneU32) (fun _ => rfl) hm
    subst members
    simp only [alloc.sync.Arc.new, lift, bind_ok] at h
    rw [head] at h
    simp only [bind_ok] at h
    obtain ⟨all, ha, h⟩ := bind_eq_ok h
    have he := Reader.vec_clone_result (clone := core.clone.CloneU32) (fun _ => rfl) ha
    subst all
    obtain ⟨⟨result, e⟩, hi, h⟩ := bind_eq_ok h
    cases result with
    | Err error => simp at h
    | Ok value =>
      cases value
      obtain ⟨final, hfinal, trace⟩ := ih _ _ after h
      refine ⟨final, ?_, ?_⟩
      · simpa using hfinal
      · rw [List.drop_eq_getElem_cons hbound, List.map_cons]
        exact .cons hi trace
  · simp only [bind_ok] at h
    cases Result.ok_injective h
    refine ⟨input.env, rfl, ?_⟩
    have hi : iter.slice.val.length ≤ iter.i := by scalar_tac
    simp only [List.drop_eq_nil_iff.mpr hi, List.map_nil]
    exact .nil

/-- The public generated installer builds the block's complete ordered member list and inserts exactly its final type-former declarations. -/
theorem declare_inductives_spec {input after inds first recursive}
    (head : Slice.index_usize inds 0#usize = ok first)
    (h : inductive.declare_inductives input inds recursive = ok (.Ok (), after)) :
    ∃ names e, names.val = inds.val.map (·.d.name) ∧ after = { input with env := e } ∧
      Insertions input.env e (inds.val.map (formerDeclaration first.params names recursive)) := by
  unfold inductive.declare_inductives at h
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.map.default, bind_ok] at h
  obtain ⟨names, hn, h⟩ := bind_eq_ok h
  unfold core.iter.traits.iterator.Iterator.collect.default
    core.iter.traits.collect.FromIteratorVec alloc.vec.FromIteratorVec.from_iter at hn
  simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at hn
  obtain ⟨list, hl, hn⟩ := bind_eq_ok hn
  have hs := collect_names_loop _ _ _ hl
  have hv : names.val = inds.val.map (·.d.name) := by
    split at hn
    · cases Result.ok_injective hn; simpa using hs
    · simp at hn
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at h
  obtain ⟨e, he, ht⟩ := declare_inductives_loop_spec inds first head recursive names _ _ _ h
  exact ⟨names, e, hv, he, by simpa using ht⟩

/-- The checked installer uses the same final declarations after verifying constructor lists. Its proof follows the generated loop, including every successful insertion. -/
theorem declare_checked_inductives_loop_spec (inds : Slice inductive.Ind) (first : inductive.Ind)
    (head : Slice.index_usize inds 0#usize = ok first)
    (ctors : Slice inductive.Ctor) (names : Slice U32) (recursive : Bool) :
    ∀ iter input after,
      inductive.declare_checked_inductives_loop inds ctors names iter input recursive = ok (.Ok (), after) →
      ∃ e, after = { input with env := e } ∧
        Insertions input.env e
          ((iter.slice.val.drop iter.i).map (formerDeclaration first.params ⟨names⟩ recursive)) := by
  partial_induct inductive.declare_checked_inductives_loop
  intro rec ih iter input after h
  dsimp only at h
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · next hbound =>
    simp only [bind_ok] at h
    obtain ⟨found, hf, h⟩ := bind_eq_ok h
    obtain ⟨different, hd, h⟩ := bind_eq_ok h
    cases different with
    | true => obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h
    | false =>
      obtain ⟨cloned, hc, h⟩ := bind_eq_ok h
      have he := Reader.declaration_clone_result hc
      subst cloned
      rw [head] at h
      simp only [bind_ok] at h
      obtain ⟨copied, hc, h⟩ := bind_eq_ok h
      have he := Reader.vec_clone_result (clone := core.clone.CloneU32) (fun _ => rfl) hc
      subst copied
      obtain ⟨members, hm, h⟩ := bind_eq_ok h
      have he := Reader.vec_clone_result (clone := core.clone.CloneU32) (fun _ => rfl) hm
      subst members
      simp only [alloc.sync.Arc.new, lift, bind_ok] at h
      obtain ⟨all, ha, h⟩ := bind_eq_ok h
      have hs := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 names (fun _ _ => rfl)
      rw [ha] at hs
      simp only [spec_ok] at hs
      have he : all = ⟨names⟩ := by cases all; cases hs; rfl
      subst all
      obtain ⟨⟨result, e⟩, hi, h⟩ := bind_eq_ok h
      cases result with
      | Err error => simp at h
      | Ok value =>
        cases value
        obtain ⟨final, hfinal, trace⟩ := ih _ _ after h
        refine ⟨final, ?_, ?_⟩
        · simpa using hfinal
        · rw [List.drop_eq_getElem_cons hbound, List.map_cons]
          exact .cons hi trace
  · simp only [bind_ok] at h
    cases Result.ok_injective h
    refine ⟨input.env, rfl, ?_⟩
    have hi : iter.slice.val.length ≤ iter.i := by scalar_tac
    simp only [List.drop_eq_nil_iff.mpr hi, List.map_nil]
    exact .nil

/-- The actual checked type-former installer changes only the environment map and installs precisely the final kinds. -/
theorem declare_checked_inductives_spec {input after inds first ctors names recursive}
    (head : Slice.index_usize inds 0#usize = ok first)
    (h : inductive.declare_checked_inductives input inds ctors names recursive = ok (.Ok (), after)) :
    ∃ e, after = { input with env := e } ∧
      Insertions input.env e (inds.val.map (formerDeclaration first.params ⟨names⟩ recursive)) := by
  unfold inductive.declare_checked_inductives at h
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at h
  simpa using declare_checked_inductives_loop_spec inds first head ctors names recursive _ _ _ h

end Kernel.Proof.Inductive
