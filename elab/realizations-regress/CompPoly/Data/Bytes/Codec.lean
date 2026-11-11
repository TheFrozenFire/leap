module
public import CompPoly.Data.Classes.Serialize
public import CompPoly.Data.Classes.HasSize
@[expose] public section
namespace RealizationFixture
def localBump (n : Nat) : Nat := n + 1
theorem localBump_eq (n : Nat) : localBump n = n + 1 := by
  rw [localBump]
theorem importedBump_eq (n : Nat) : importedBump n = n + 1 := by
  rw [importedBump]
private theorem hiddenProof : True := True.intro
