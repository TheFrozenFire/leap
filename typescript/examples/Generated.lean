import JS.Verify

namespace Generated

verify_ts "generated/copy.ts"
verify_ts "generated/reverse.ts"
verify_ts "generated/sum.ts"
verify_ts "generated/max.ts"
verify_ts "generated/count.ts"
verify_ts "generated/isEmpty.ts"
verify_ts "generated/append.ts"
verify_ts "generated/merge.ts"

verify_ts "generated/accumulators.ts"
verify_ts "generated/assignments.ts"
verify_ts "generated/counterFor.ts"
verify_ts "generated/sumForOf.ts"
verify_ts "generated/booleanArrays.ts"
verify_ts "generated/stringArrays.ts"
verify_ts "generated/stringUnits.ts"

verify_ts "generated/stringMethods.ts"
verify_ts "generated/records.ts"
verify_ts "generated/inPlace.ts"
verify_ts "generated/mutual.ts"

/-- `ts_auto` does not induct over mutual recursion: the residual postcondition of `evenLength`, by strong induction on the length. -/
theorem evenLength.ensures_1 := by
  generalize hn : xs.size = n
  induction n using Nat.strongRecOn generalizing xs with
  | _ n ih =>
    conv => lhs; rw [evenLength]
    conv => rhs; rw [oddLength]
    by_cases h : xs.size = 0
    · simp only [h, ↓reduceDIte, Bool.not_false]
    · simp only [h, ↓reduceDIte]
      have ht : (xs.extract 1 xs.size).size < n := by simp [Array.size_extract]; omega
      have hi := ih _ ht (xs.extract 1 xs.size) rfl
      cases he : evenLength (xs.extract 1 xs.size) <;>
        cases ho : oddLength (xs.extract 1 xs.size) <;> simp_all only [Bool.not_false, Bool.not_true]

end Generated
