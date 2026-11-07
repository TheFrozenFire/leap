import Proof.Native.Numerals
import Proof.ConLeche
import ConLeche.Model.NatSem
import ConLeche.Model.NatWf

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Native

open Nbe

universe v
variable {V : Type v} [SetTheory V]

/-- The con-leche name of each operation dispatched by the Rust evaluator. -/
def operationName : nbe.NatOp → ConLeche.Name
  | .Add => natAddName
  | .Sub => natSubName
  | .Mul => natMulName
  | .Pow => natPowName
  | .Div => natDivName
  | .Mod => natModName
  | .Gcd => natGcdName
  | .Beq => natBeqName
  | .Ble => natBleName
  | .Land => natLandName
  | .Lor => natLorName
  | .Xor => natXorName
  | .ShiftLeft => natShiftLeftName
  | .ShiftRight => natShiftRightName

/-- Agreement between an evaluator interpretation and a con-leche environment
at one universe assignment and valuation. The constructor equations identify
the result constants of comparisons, and numeral agreement is supplied by
`numeral_spine` after agreement of the two Nat constructor heads. -/
structure ConLecheAgreement (W : World) (M : Model V) {image : ConLeche.Env}
    (m : ConLeche.Model.EnvModel V image) (φ : ConLeche.Name → Nat) (ρ : Nat → V) : Prop where
  numerals : ∀ k, M.nat k = ConLeche.Semantics.interp V ρ (ConLeche.Model.natLit m φ k)
  boolTrue : ∀ k, W.Known W.known.bool_true k →
    M.const k [] = ConLeche.Semantics.interp V ρ (m.acval boolTrueName φ)
  boolFalse : ∀ k, W.Known W.known.bool_false k →
    M.const k [] = ConLeche.Semantics.interp V ρ (m.acval boolFalseName φ)

/-- The fourteen con-leche numeral theorems imply the evaluator's operation
meanings under explicit interpretation agreement. `NatOps`, `NatHeads`,
`DivMod` and the definition lookup concern `image`, not the Rust environment;
they must be transported or established separately. -/
theorem binaryMeaning_of_conLeche {W : World} {M : Model V} {image : ConLeche.Env}
    (m : ConLeche.Model.EnvModel V image) (φ : ConLeche.Name → Nat) (ρ : Nat → V)
    (hops : ConLeche.Model.NatOps m φ) (hheads : ConLeche.Model.NatHeads m φ)
    (hdm : ConLeche.Model.DivMod m φ) (ha : ConLecheAgreement W M m φ ρ)
    (op : nbe.NatOp) {cv : ConLeche.ConstantVal} {body : ConLeche.Expr}
    {hint : ConLeche.ReducibilityHint}
    (hf : image.find? (operationName op) = some (.defnInfo cv body hint)) :
    BinaryMeaning W M (ConLeche.Semantics.interp V ρ (m.acval (operationName op) φ)) op := by
  cases op with
  | Add =>
    intro a b
    rw [ha.numerals a, ha.numerals b, ha.numerals (a + b)]
    exact ConLeche.Model.natOpV_add m hops hheads hf ρ a b
  | Sub =>
    intro a b
    rw [ha.numerals a, ha.numerals b, ha.numerals (a - b)]
    exact ConLeche.Model.natOpV_sub m hops hheads hf ρ a b
  | Mul =>
    intro a b
    rw [ha.numerals a, ha.numerals b, ha.numerals (a * b)]
    exact ConLeche.Model.natOpV_mul m hops hheads hf ρ a b
  | Pow =>
    intro a b
    rw [ha.numerals a, ha.numerals b, ha.numerals (a ^ b)]
    exact ConLeche.Model.natOpV_pow m hops hheads hf ρ a b
  | Div =>
    intro a b
    rw [ha.numerals a, ha.numerals b, ha.numerals (a / b)]
    exact ConLeche.Model.natOpV_div hops hheads hdm hf ρ a b
  | Mod =>
    intro a b
    rw [ha.numerals a, ha.numerals b, ha.numerals (a % b)]
    exact ConLeche.Model.natOpV_mod hops hheads hdm hf ρ a b
  | Gcd =>
    intro a b
    rw [ha.numerals a, ha.numerals b, ha.numerals (Nat.gcd a b)]
    exact ConLeche.Model.natOpV_gcd hops hheads hdm hf ρ a b
  | Land =>
    intro a b
    rw [ha.numerals a, ha.numerals b, ha.numerals (a &&& b)]
    exact ConLeche.Model.natOpV_land hops hheads hdm hf ρ a b
  | Lor =>
    intro a b
    rw [ha.numerals a, ha.numerals b, ha.numerals (a ||| b)]
    exact ConLeche.Model.natOpV_lor hops hheads hdm hf ρ a b
  | Xor =>
    intro a b
    rw [ha.numerals a, ha.numerals b, ha.numerals (a ^^^ b)]
    exact ConLeche.Model.natOpV_xor hops hheads hdm hf ρ a b
  | ShiftLeft =>
    intro a b
    rw [ha.numerals a, ha.numerals b, ha.numerals (a <<< b)]
    exact ConLeche.Model.natOpV_shiftLeft hops hheads hdm hf ρ a b
  | ShiftRight =>
    intro a b
    rw [ha.numerals a, ha.numerals b, ha.numerals (a >>> b)]
    exact ConLeche.Model.natOpV_shiftRight hops hheads hdm hf ρ a b
  | Beq =>
    intro a b k hk
    simp only [operationName]
    rw [ha.numerals a, ha.numerals b, ConLeche.Model.natOpV_beq m hops hheads hf ρ a b]
    by_cases h : a = b
    · simp only [h, ite_true] at hk ⊢
      exact (ha.boolTrue k hk).symm
    · simp only [h, ite_false] at hk ⊢
      exact (ha.boolFalse k hk).symm
  | Ble =>
    intro a b k hk
    simp only [operationName]
    rw [ha.numerals a, ha.numerals b, ConLeche.Model.natOpV_ble m hops hheads hf ρ a b]
    by_cases h : a ≤ b
    · simp only [h, ite_true] at hk ⊢
      exact (ha.boolTrue k hk).symm
    · simp only [h, ite_false] at hk ⊢
      exact (ha.boolFalse k hk).symm

end Kernel.Proof.Native
