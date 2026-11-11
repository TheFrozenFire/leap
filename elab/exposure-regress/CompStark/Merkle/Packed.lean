module
public import CompStark.Poseidon2.Packed
public import CompStark.Poseidon2.PackedField
public import CompPoly.Data.Tasks
import CompStark.Poseidon2.Unrolled

private theorem privatePath (n : Nat) : OwnershipFixture.privateBump n = n + 2 := by
  rw [OwnershipFixture.privateBump]
private theorem publicPath (n : Nat) : OwnershipFixture.publicBump n = n + 1 := by
  rw [OwnershipFixture.publicBump]
