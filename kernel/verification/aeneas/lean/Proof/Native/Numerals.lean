import Proof.Native.Semantics
import ConLeche.Verify.Denote
import ConLeche.Semantics.Interp

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Native

open Nbe

universe v
variable {V : Type v} [SetTheory V]

/-- Zero's constructor-form denotation is its named constructor's denotation. -/
theorem natDen_zero {R : Reading V} {φ : Assign} {x : V} :
    R.NatDen φ 0 x ↔
      Denotes R.cval R.image φ (fun _ => pt) (.const natZeroName []) x := Iff.rfl

/-- A successor numeral denotes the successor head applied to the preceding
numeral's denotation. Both heads and numerals use con-leche's exact reading. -/
theorem natDen_succ {R : Reading V} {φ : Assign} {k : Nat} {x : V}
    (h : R.NatDen φ (k + 1) x) :
    ∃ S A, Denotes R.cval R.image φ (fun _ => pt) (.const natSuccName []) S ∧
      R.NatDen φ k A ∧ x = app S A := by
  cases h with
  | app hS hA =>
    cases hA with
    | natLit hA => exact ⟨_, _, hS, hA, rfl⟩

/-- The exact reading determines every numeral at any two interpreted
constructor heads whose denotations agree with the named heads. No native
semantic law or choice of an independent numeral interpretation is a premise. -/
theorem numeral_spine {R : Reading V} {φ : Assign}
    (zero succ : ConLeche.Term.Term) (ρ : Nat → V)
    (hzero : Denotes R.cval R.image φ (fun _ => pt) (.const natZeroName [])
      (ConLeche.Semantics.interp V ρ zero))
    (hsucc : Denotes R.cval R.image φ (fun _ => pt) (.const natSuccName [])
      (ConLeche.Semantics.interp V ρ succ)) :
    ∀ k x, R.NatDen φ k x →
      x = ConLeche.Semantics.interp V ρ (ConLeche.Verify.natLitT zero succ k) := by
  intro k
  induction k with
  | zero => intro x hx; exact Denotes_functional hx hzero
  | succ k ih =>
    intro x hx
    obtain ⟨S, A, hS, hA, rfl⟩ := natDen_succ hx
    rw [Denotes_functional hS hsucc, ih A hA]
    rfl

/-- A con-leche binary numeral equation transports to the exact reading under
agreement of its operation and constructor heads. The supplier of the source
equation establishes its own `NatOps`, `NatHeads`, definition lookup and, for
well-founded operations, `DivMod` premises in its own environment. -/
theorem transport_binary_numerals {R : Reading V} {φ : Assign} {f : V}
    (zero succ operation : ConLeche.Term.Term) (ρ : Nat → V) (result : Nat → Nat → Nat)
    (hhead : f = ConLeche.Semantics.interp V ρ operation)
    (hnums : ∀ k x, R.NatDen φ k x →
      x = ConLeche.Semantics.interp V ρ (ConLeche.Verify.natLitT zero succ k))
    (hop : ∀ a b,
      app (app (ConLeche.Semantics.interp V ρ operation)
        (ConLeche.Semantics.interp V ρ (ConLeche.Verify.natLitT zero succ a)))
        (ConLeche.Semantics.interp V ρ (ConLeche.Verify.natLitT zero succ b)) =
        ConLeche.Semantics.interp V ρ (ConLeche.Verify.natLitT zero succ (result a b))) :
    BinaryNumeralMeaning R φ f result := by
  intro a b A B X hA hB hX
  rw [hhead, hnums a A hA, hnums b B hB, hnums (result a b) X hX]
  exact hop a b

end Kernel.Proof.Native
