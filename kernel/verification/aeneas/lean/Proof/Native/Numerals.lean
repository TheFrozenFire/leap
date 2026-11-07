import Proof.Native.Semantics
import ConLeche.Verify.Denote
import ConLeche.Semantics.Interp

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Native

open Nbe

universe v
variable {V : Type v} [SetTheory V]

/-- The numeral-constructor clause of a clean world, independently of the
native clause that the arithmetic package must establish. -/
def NumeralConstructorLaw (W : World) (M : Model V) : Prop :=
  ∀ k c Δ θ x, NatCtor W k c → ValDenotes W M Δ θ c x → M.nat k = x

/-- The clean literal law fixes zero at the declared zero constructor. -/
theorem numeral_zero {W : World} {M : Model V} {z : U32}
    (hc : NumeralConstructorLaw W M) (hz : W.Known W.known.nat_zero z)
    (Δ : Ctx) (θ : Valuation V) : M.nat 0 = M.const z [] := by
  apply hc 0 (.neutral (.const z [] .Opaque) []) Δ θ (M.const z [])
  · exact ⟨z, hz, .Opaque, Or.inr rfl, rfl⟩
  · exact .const

/-- The clean literal law fixes successor at the declared successor applied
to the preceding numeral. -/
theorem numeral_succ {W : World} {M : Model V} {s : U32}
    (hc : NumeralConstructorLaw W M) (hs : W.Known W.known.nat_succ s)
    (Δ : Ctx) (θ : Valuation V) (k : Nat) :
    M.nat (k + 1) = app (M.const s []) (M.nat k) := by
  apply hc (k + 1) (.neutral (.const s [] .Opaque) [.app (.nat k)]) Δ θ
    (app (M.const s []) (M.nat k))
  · exact ⟨s, .Opaque, hs, Or.inr rfl, rfl⟩
  · exact .spineApp .const .nat

/-- Agreement on the two declared Nat constructors transports every kernel
numeral to con-leche's `natLitT` spine. No arithmetic or native soundness law
is a premise. `NatSem.natLit` uses this spine at its environment's heads. -/
theorem numeral_spine {W : World} {M : Model V} {z s : U32}
    (hc : NumeralConstructorLaw W M) (hz : W.Known W.known.nat_zero z)
    (hs : W.Known W.known.nat_succ s) (Δ : Ctx) (θ : Valuation V)
    (zero succ : ConLeche.Term.Term) (ρ : Nat → V)
    (hzero : ConLeche.Semantics.interp V ρ zero = M.const z [])
    (hsucc : ConLeche.Semantics.interp V ρ succ = M.const s []) :
    ∀ k, M.nat k = ConLeche.Semantics.interp V ρ (ConLeche.Verify.natLitT zero succ k) := by
  intro k
  induction k with
  | zero => exact (numeral_zero hc hz Δ θ).trans hzero.symm
  | succ k ih =>
    rw [numeral_succ hc hs Δ θ k, ih]
    simp only [ConLeche.Verify.natLitT, ConLeche.Semantics.interp_app, hsucc]

/-- A con-leche binary numeral equation transports to the evaluator model
under agreement of the operation head and numeral spine. The equation's
supplier must establish its own `NatOps`, `NatHeads`, definition lookup and,
for well-founded operations, `DivMod` premises in its own environment. -/
theorem transport_binary_numerals {M : Model V} {f : V}
    (zero succ operation : ConLeche.Term.Term) (ρ : Nat → V) (result : Nat → Nat → Nat)
    (hhead : f = ConLeche.Semantics.interp V ρ operation)
    (hnums : ∀ k,
      M.nat k = ConLeche.Semantics.interp V ρ (ConLeche.Verify.natLitT zero succ k))
    (hop : ∀ a b,
      app (app (ConLeche.Semantics.interp V ρ operation)
        (ConLeche.Semantics.interp V ρ (ConLeche.Verify.natLitT zero succ a)))
        (ConLeche.Semantics.interp V ρ (ConLeche.Verify.natLitT zero succ b)) =
        ConLeche.Semantics.interp V ρ (ConLeche.Verify.natLitT zero succ (result a b))) :
    ∀ a b, appN f [M.nat a, M.nat b] = M.nat (result a b) := by
  intro a b
  change app (app f (M.nat a)) (M.nat b) = M.nat (result a b)
  rw [hhead, hnums a, hnums b, hnums (result a b)]
  exact hop a b

end Kernel.Proof.Native
