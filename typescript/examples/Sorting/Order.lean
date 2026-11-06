import JS.Number.Order

namespace Sorting

/-- JavaScript's `a <= b` is true precisely when `Number::lessThan(b, a)` is false. -/
abbrev le (a b : JS.Number) : Prop := JS.Number.lessThan b a = some false

/-- JavaScript's `<=` is reflexive for every Number except NaN. -/
theorem le_refl {a : JS.Number} (ha : a.isNaN = false) : le a a :=
  JS.Number.not_lessThan_refl ha

/-- JavaScript's `<=` is transitive whenever both comparisons are true. -/
theorem le_trans {a b c : JS.Number} (hab : le a b) (hbc : le b c) : le a c := by
  obtain ⟨hb, ha⟩ := JS.Number.isNaN_of_lessThan hab
  obtain ⟨hc, _⟩ := JS.Number.isNaN_of_lessThan hbc
  exact JS.Number.not_lessThan_trans ha hb hc hab hbc

/-- JavaScript's `<=` is total when neither Number is NaN. -/
theorem le_total {a b : JS.Number} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    le a b ∨ le b a := JS.Number.not_lessThan_total ha hb

/-- Every earlier element compares `<=` every later element in JavaScript. -/
def Sorted (xs : Array JS.Number) : Prop := xs.toList.Pairwise le

instance : DecidablePred Sorted := fun _ => inferInstanceAs (Decidable (List.Pairwise _ _))

/-- No array element has a NaN encoding, regardless of its sign or payload. -/
def NoNaN (xs : Array JS.Number) : Prop := ∀ x ∈ xs, x.isNaN = false

end Sorting
