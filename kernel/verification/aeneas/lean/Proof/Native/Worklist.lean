import Proof.Native.PackageTrace
import Proof.Levels.Polynomial

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Native

/-- Extending a vector consumes precisely an iterator's remaining list. -/
theorem extendLoop_contents {I T : Type}
    (it : core.iter.traits.iterator.Iterator I T) (remaining : I → List T)
    (hn : ∀ iter item next, it.next iter = ok (item, next) →
      match item with
      | none => remaining iter = []
      | some x => remaining iter = x :: remaining next) :
    ∀ iter acc out, StdModel.extendLoop it iter acc = ok out →
      out.val = acc.val ++ remaining iter := by
  partial_induct StdModel.extendLoop
  intro rec ih iter acc out h
  dsimp only at h
  obtain ⟨⟨item, next⟩, hnext, h⟩ := bind_eq_ok h
  have hr := hn iter item next hnext
  cases item with
  | none =>
    cases Result.ok_injective h
    simp [hr]
  | some x =>
    obtain ⟨acc', hp, h⟩ := bind_eq_ok h
    rw [ih next acc' out h, Levels.vec_push_val hp, hr]
    simp only [List.append_assoc, List.singleton_append]

private theorem slice_next_remaining {T : Type} {iter next : core.slice.iter.Iter T} {item}
    (h : core.slice.iter.IteratorSliceIter.next iter = ok (item, next)) :
    match item with
    | none => iter.slice.val.drop iter.i = []
    | some x => iter.slice.val.drop iter.i = x :: next.slice.val.drop next.i := by
  by_cases hi : iter.i < iter.slice.len
  · simp only [core.slice.iter.IteratorSliceIter.next, hi, ↓reduceDIte] at h
    cases Result.ok_injective h
    exact List.drop_eq_getElem_cons hi
  · simp only [core.slice.iter.IteratorSliceIter.next, hi, ↓reduceDIte] at h
    cases Result.ok_injective h
    exact List.drop_eq_nil_iff.mpr (by simpa using hi)

/-- The owned-vector iterator consumes the entire vector in stored order. -/
theorem extend_owned_contents {a b out : alloc.vec.Vec U32}
    (h : alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend alloc.alloc.Global
      (core.iter.traits.collect.IntoIteratorVec U32) a b = ok out) :
    out.val = a.val ++ b.val := by
  simp only [alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend,
    core.iter.traits.collect.IntoIteratorVec, alloc.vec.IntoIteratorVec.into_iter, bind_ok] at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  cases Result.ok_injective hiter
  apply extendLoop_contents _ (fun iter => iter.val) ?_ _ _ _ h
  intro iter item next hn
  simp only [core.iter.traits.iterator.IteratorVecIntoIter, alloc.vec.into_iter.IteratorIntoIter.next] at hn
  split at hn
  · cases Result.ok_injective hn; simpa only [alloc.vec.Vec.from_val] using (by assumption : iter.val = _)
  · cases Result.ok_injective hn; simpa only [alloc.vec.Vec.from_val] using (by assumption : iter.val = _)

/-- Appending a borrowed group retains every pending name and every group member. -/
theorem extend_group_contents {a b out : alloc.vec.Vec U32}
    (h : alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend alloc.alloc.Global
      core.marker.CopyU32
      (SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter U32 alloc.alloc.Global)
      a b = ok out) : out.val = a.val ++ b.val := by
  simp only [alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend,
    SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter,
    SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
    core.slice.Slice.iter, bind_ok] at h
  simpa only [List.drop_zero, alloc.vec.Vec.val] using
    extendLoop_contents (core.iter.traits.iterator.IteratorSliceIter U32)
      (fun iter => iter.slice.val.drop iter.i)
      (fun _ item _ h => by cases item <;> exact slice_next_remaining h) _ _ _ h

/-- A successful worklist pop removes exactly its last element. -/
theorem pop_contents {todo rest : alloc.vec.Vec U32} {n}
    (h : alloc.vec.Vec.pop alloc.alloc.Global todo = ok (some n, rest)) :
    todo.val = rest.val ++ [n] := by
  simp only [alloc.vec.Vec.pop, Result.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨hlast, rfl⟩
  simpa only [alloc.vec.Vec.from_val, hlast, Option.toList_some] using (List.take_append_getLast? todo.val).symm

end Kernel.Proof.Native
