module
public import CompPoly.Bivariate.Bytes
public section

/-! A module that does not import its sibling realizes the same congruence theorem again, with its own argument kinds
entry, whatever the sibling built before it in the same process realized. -/

theorem siblingBoundB (n m : Nat) (h : n < 10) (e : n = m) : siblingBound n h = m := by
  simp only [e, siblingBound]
