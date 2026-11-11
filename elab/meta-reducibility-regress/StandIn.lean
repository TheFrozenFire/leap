module
public import CompPoly.Fields.KoalaBear.Basic
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace LeapReducibilityFixture

theorem standInFieldSize : (2130706433 : Nat) = KoalaBear.fieldSize := by
  norm_num [KoalaBear.fieldSize]

end LeapReducibilityFixture
end
