import Sorting.Merge

open JS.Verify.Lib

namespace Sorting.Merge

open JS JS.Logic

/-- The deep `mergeSort` returns a sorted permutation of its input when no element is NaN, preserving the input object exactly when it has at most one element. -/
theorem mergeSort_sorts {s : State} {menv : EnvLoc} {msL sortedL fromL mergeL xsL : Loc} {xs : Array JS.Number}
    (hw : World s) (henv : MergeSortEnv s menv msL sortedL fromL mergeL) (ha : DenseNumbers s xsL xs) (hn : NoNaN xs) :
    ∃ k₀ out s' ys, (∀ k, k₀ ≤ k → run (callFunction k (.object msL) .undefined [.object xsL]) s =
        (.ok (.object out), s')) ∧
      DenseNumbers s' out ys ∧ Sorted ys ∧ ys.toList.Perm xs.toList ∧
      (xs.size ≤ 1 → out = xsL) ∧ (1 < xs.size → s.objs.size ≤ out) ∧ World s' ∧ Extends s s' := by
  obtain ⟨k₀, out, s', hk, hd, ⟨h1, h2⟩, hw', hx⟩ := mergeSort_call hw henv ha
  obtain ⟨hp, hs⟩ := mergeSort_spec xs
  exact ⟨k₀, out, s', mergeSort xs, hk, hd, (isSorted_sorted _).mp (hs (noNaN_iff.mpr hn)), hp, h1,
    fun h => h2 (by omega), hw', hx⟩

end Sorting.Merge
