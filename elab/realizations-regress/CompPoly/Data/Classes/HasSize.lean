module
public import Mathlib.Logic.Embedding.Basic
@[expose] public section
namespace RealizationFixture
def importedInstanceB : @instBEqOfDecidableEq Nat inferInstance =
    { beq := fun a b => decide (a = b) } := instBEqOfDecidableEq.eq_1
