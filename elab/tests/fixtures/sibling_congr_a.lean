module
public import CompPoly.Bivariate.Bytes
public section

/-! A module realizes the congruence theorem of an imported function, with its argument kinds (`congrKindsExt`). -/

theorem siblingBoundA (n m : Nat) (h : n < 10) (e : n = m) : siblingBound n h = m := by
  simp only [e, siblingBound]
