module

public import CompPoly.Bivariate.GuruswamiSudan

public section

theorem repeatedRealizationImporter (h : Nat = Nat) (x : Nat) :
    repeatedRealizationCast h (x + 0) = repeatedRealizationCast h x := by
  simp
