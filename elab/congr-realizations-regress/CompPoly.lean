module
public import CompPoly.Data.Option.Lemmas
namespace CongrContextFixture
public theorem imported (n : Nat) (h : 0 < n) :
    asyncParent (0 + n) (by simpa only [Nat.zero_add] using h) = asyncParent n h := by
  simp only [Nat.zero_add]
public theorem imported_axiom (n : Nat) (h : 0 < n) :
    axiomParent (0 + n) (by simpa only [Nat.zero_add] using h) = axiomParent n h := by
  simp only [Nat.zero_add]
end CongrContextFixture
