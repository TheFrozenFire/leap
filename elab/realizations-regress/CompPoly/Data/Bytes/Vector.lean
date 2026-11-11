module
public import CompPoly.Data.Bytes.Codec
public import Mathlib.Tactic.Ring
@[expose] public section
namespace RealizationFixture
theorem fromLocal (n : Nat) : localBump n = n + 1 := localBump.eq_1 n
theorem fromImported (n : Nat) : importedBump n = n + 1 := importedBump.eq_1 n
theorem fromDiamond : @instBEqOfDecidableEq Nat inferInstance =
    { beq := fun a b => decide (a = b) } := instBEqOfDecidableEq.eq_1
