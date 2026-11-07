import Proof.Native.Semantics
import ConLeche.Verify.Denote
import ConLeche.Semantics.Interp

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Native

open Nbe

universe v
variable {V : Type v} [SetTheory V]

/-- Agreement on the two known Nat constructors transports every numeral's
meaning to con-leche's `natLitT` spine. No arithmetic or native soundness law
is a premise. `NatSem.natLit` uses this spine at its environment's heads. -/
theorem numeral_spine {W : World} {R : Reading V} (hR : ReadingMatches W R) {z s : U32}
    (hz : W.known.nat_zero = some z) (hs : W.known.nat_succ = some s) (φ : Assign)
    (zero succ : ConLeche.Term.Term) (ρ : Nat → V)
    (hzero : R.ConstDen z [] φ (ConLeche.Semantics.interp V ρ zero))
    (hsucc : R.ConstDen s [] φ (ConLeche.Semantics.interp V ρ succ)) :
    ∀ k X, R.NatDen φ k X → X = ConLeche.Semantics.interp V ρ (ConLeche.Verify.natLitT zero succ k) := by
  have hz' := constDen_known (nm := natZeroName) hR (by simp [knownNames]) hz hzero
  have hs' := constDen_known (nm := natSuccName) hR (by simp [knownNames]) hs hsucc
  intro k
  induction k with
  | zero =>
    intro X hX
    exact Denotes_functional hX hz'
  | succ k ih =>
    intro X hX
    unfold Reading.NatDen natLitToConstructor at hX
    cases hX with
    | app hf ha =>
      cases ha with
      | natLit hk =>
        rw [Denotes_functional hf hs', ih _ hk]
        simp only [ConLeche.Verify.natLitT, ConLeche.Semantics.interp_app]

/-- A con-leche binary numeral equation transports to the evaluator's reading
under agreement of the operation head and numeral spine. The equation's
supplier must establish its own `NatOps`, `NatHeads`, definition lookup and,
for well-founded operations, `DivMod` premises in its own environment. -/
theorem transport_binary_numerals {R : Reading V} {φ : Assign} {f : V}
    (zero succ operation : ConLeche.Term.Term) (ρ : Nat → V) (result : Nat → Nat → Nat)
    (hhead : f = ConLeche.Semantics.interp V ρ operation)
    (hnums : ∀ k X, R.NatDen φ k X →
      X = ConLeche.Semantics.interp V ρ (ConLeche.Verify.natLitT zero succ k))
    (hop : ∀ a b,
      app (app (ConLeche.Semantics.interp V ρ operation)
        (ConLeche.Semantics.interp V ρ (ConLeche.Verify.natLitT zero succ a)))
        (ConLeche.Semantics.interp V ρ (ConLeche.Verify.natLitT zero succ b)) =
        ConLeche.Semantics.interp V ρ (ConLeche.Verify.natLitT zero succ (result a b))) :
    ∀ a b A B X, R.NatDen φ a A → R.NatDen φ b B → R.NatDen φ (result a b) X →
      appN f [A, B] = X := by
  intro a b A B X hA hB hX
  change app (app f A) B = X
  rw [hhead, hnums a A hA, hnums b B hB, hnums _ X hX]
  exact hop a b

end Kernel.Proof.Native
