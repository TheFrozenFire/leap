import Proof.Inductive.LocalRenamingExpr
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.List.Nodup

namespace Kernel.Proof.Inductive

/-- Two duplicate-free ordered allocation lists of the same length are related by a permutation of local levels. -/
theorem local_allocation_renaming {source target : List Nat}
    (sourceFresh : source.Nodup) (targetFresh : target.Nodup)
    (count : source.length = target.length) :
    ∃ rename : Nat ≃ Nat, source.map rename = target := by
  let targetAt (i : Fin source.length) : Nat := target.get (Fin.cast count i)
  have targetInjective : Function.Injective targetAt := by
    intro i j equal
    have positions := targetFresh.injective_get equal
    exact Fin.ext (congrArg (fun i : Fin target.length => i.val) positions)
  obtain ⟨rename, agrees⟩ := Equiv.Perm.exists_extending_pair source.get targetAt
    sourceFresh.injective_get targetInjective
  refine ⟨rename, ?_⟩
  apply List.ext_getElem
  · simpa only [List.length_map] using count
  · intro i sourceBound targetBound
    simpa only [List.getElem_map, List.get_eq_getElem, targetAt, Fin.val_cast] using agrees ⟨i, by simpa using sourceBound⟩

/-- A common allocation prefix is fixed while the remaining local levels are transported in order. Freshness includes the prefix, so no field is renamed to a shared parameter. -/
theorem local_allocation_renaming_fixing_prefix {shared source target : List Nat}
    (sourceFresh : (shared ++ source).Nodup) (targetFresh : (shared ++ target).Nodup)
    (count : source.length = target.length) :
    ∃ rename : Nat ≃ Nat, (∀ index ∈ shared, rename index = index) ∧ source.map rename = target := by
  obtain ⟨rename, agrees⟩ := local_allocation_renaming sourceFresh targetFresh
    (by simp only [List.length_append, count])
  rw [List.map_append] at agrees
  have prefixCount : (shared.map rename).length = shared.length := List.length_map _
  have fixedPrefix : shared.map rename = shared := by
    have taken := congrArg (List.take shared.length) agrees
    simpa [List.take_append, prefixCount] using taken
  refine ⟨rename, ?_, ?_⟩
  · intro index member
    have pointwise := List.ext_getElem_iff.mp fixedPrefix
    obtain ⟨i, bound, entry⟩ := List.mem_iff_getElem.mp member
    have atIndex := pointwise.2 i (by simpa using bound) bound
    simpa only [List.getElem_map, entry] using atIndex
  · rw [fixedPrefix] at agrees
    exact List.append_cancel_left agrees

end Kernel.Proof.Inductive
