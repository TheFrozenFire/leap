/-
meta-regress.sh's file-build case, built in place of CompPoly's root module: a dependency attribute runs through the meta layer, grind uses local and imported public registrations while private registrations stay in their module, lift and congr! synchronize metavariables at their declared depths before converting local contexts, and command 9 reports an unsupported core attribute.
-/
module

public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Data.ENat.Basic
public import Mathlib.Tactic.Lift
public import Mathlib.FieldTheory.Finite.Basic
public import CompPoly.Data.Option.Lemmas

@[expose] public section
namespace LeapRegress

irreducible_def leapMax (n : Nat) : Nat := Nat.sub (Nat.pow 2 n) 1

opaque leapDouble : Nat → Nat

@[grind .] axiom leapDouble_eq (n : Nat) : @Eq Nat (leapDouble n) (Nat.add n n)

theorem leapDouble_three : @Eq Nat (leapDouble 3) 6 := by grind

theorem leapLift (x : ENat) (h : x ≠ ⊤) : x.toNat = x.toNat := by
  lift x to ℕ using h
  rfl

theorem leapMapProd {Fq : Type*} [Field Fq] [Fintype Fq]
    {L : Type*} [CommRing L] [Algebra Fq L] :
    (∏ c ∈ (Finset.univ : Finset Fq), (Polynomial.X - Polynomial.C (algebraMap Fq L c))) =
      Polynomial.map (algebraMap Fq L) (∏ c ∈ (Finset.univ : Finset Fq), (Polynomial.X - Polynomial.C c)) := by
  rw [Polynomial.map_prod]
  congr! with c
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]

theorem leapPublicRecord : Records.publicValue 3 = 6 := by
  grind

@[extern "leap_regress_extern"] opaque leapExtern : Nat → Nat

end LeapRegress
end
