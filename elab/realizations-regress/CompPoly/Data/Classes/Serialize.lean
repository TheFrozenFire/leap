module
public import Mathlib.Logic.Function.Defs
@[expose] public section
namespace RealizationFixture
def importedBump (n : Nat) : Nat := n + 1
theorem importedInstanceA : @instBEqOfDecidableEq Nat inferInstance =
    { beq := fun a b => decide (a = b) } := by
  rw [instBEqOfDecidableEq]
def syncBump (n : Nat) : Nat := n + 3
set_option Elab.async false in
theorem syncBump_eq (n : Nat) : syncBump n = n + 3 := by
  rw [syncBump]
