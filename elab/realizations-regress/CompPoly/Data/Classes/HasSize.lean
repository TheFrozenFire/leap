module
public import Mathlib.Logic.Embedding.Basic
@[expose] public section
namespace RealizationFixture
theorem importedInstanceB : @instBEqOfDecidableEq Nat inferInstance =
    { beq := fun a b => decide (a = b) } := by
  rw [instBEqOfDecidableEq]
