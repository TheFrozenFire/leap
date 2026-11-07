import JS.Number.Order

namespace JS.Number

/-- A comparison between non-NaN numbers always has a Boolean result. -/
theorem lessThan_defined {a b : Number} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    ∃ v, lessThan a b = some v := by
  cases h₁ : a.toRat? <;> cases h₂ : b.toRat? <;> simp only [lessThan, ha, hb, Bool.false_or, Bool.false_eq_true, ↓reduceIte, h₁, h₂]
  all_goals first | exact ⟨_, rfl⟩ | (split <;> first | exact ⟨_, rfl⟩ | (split <;> exact ⟨_, rfl⟩))

/-- A failed strict comparison is a non-strict comparison in the opposite direction. -/
theorem lessThan_false_of_not_true {a b : Number} (ha : a.isNaN = false)
    (hb : b.isNaN = false) (h : ¬ lessThan a b = some true) :
    lessThan a b = some false := by
  obtain ⟨v, hv⟩ := lessThan_defined ha hb
  cases v <;> simp_all

/-- A successful strict comparison also gives the forward non-strict order. -/
theorem le_of_lessThan {a b : Number} (h : lessThan a b = some true) : lessThan b a = some false := by
  obtain ⟨ha, hb⟩ := isNaN_of_lessThan h
  exact (not_lessThan_total ha hb).resolve_right (by simp [h])

end JS.Number
