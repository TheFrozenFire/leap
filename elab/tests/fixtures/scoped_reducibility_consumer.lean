module

public import CompPoly.Bivariate.Bytes

open ScopedRedTest.Unfold in
example : ScopedRedTest.f = 1 := rfl

example : ScopedRedTest.f = 1 := by
  fail_if_success exact rfl
  unfold ScopedRedTest.f
  rfl
