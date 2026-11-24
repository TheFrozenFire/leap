module

public import CompPoly.Bivariate.GuruswamiSudan.Interpolation

public section

theorem repeatedRealizationImporter (h : Nat = Nat) (x : Nat) :
    repeatedRealizationCast h (x + 0) = repeatedRealizationCast h x := by
  simp
