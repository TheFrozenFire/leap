import Sorting.Insertion

open JS.Verify.Lib

namespace Sorting.Insertion

open JS JS.Logic

/-- The deep `sort` returns a new sorted permutation of its input when no element is NaN. -/
theorem sort_sorts {s : State} {menv : EnvLoc} {sortedL fromL insL sortL xsL : Loc} {xs : Array JS.Number}
    (hw : World s) (henv : SortEnv s menv sortedL fromL insL sortL) (ha : DenseNumbers s xsL xs) (hn : NoNaN xs) :
    ∃ k₀ out s' ys, (∀ k, k₀ ≤ k → run (callFunction k (.object sortL) .undefined [.object xsL]) s =
        (.ok (.object out), s')) ∧
      DenseNumbers s' out ys ∧ Sorted ys ∧ ys.toList.Perm xs.toList ∧
      s.objs.size ≤ out ∧ World s' ∧ Extends s s' := by
  obtain ⟨k₀, out, s', hk, hd, hf, hw', hx⟩ := sort_call hw henv ha
  obtain ⟨hp, hs⟩ := sort_spec xs
  exact ⟨k₀, out, s', sort xs, hk, hd, (isSorted_sorted _).mp (hs (noNaN_iff.mpr hn)), hp, hf, hw', hx⟩

end Sorting.Insertion
