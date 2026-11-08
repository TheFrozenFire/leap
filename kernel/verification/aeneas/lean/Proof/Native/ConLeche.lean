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

/-- Agreement between the exact evaluator reading at `ψ` and a con-leche
source environment at `φ` and `ρ`. Both numerals and Boolean constructor
results are denotations of their named constructor forms. Boolean agreement
is required only for Boolean-valued operations; arithmetic can use freshly
placed Boolean support without constraining unrelated actual constants. -/
structure ConLecheAgreement (R : Reading V) (ψ : Assign) {image : ConLeche.Env}
    (m : ConLeche.Model.EnvModel V image) (φ : ConLeche.Name → Nat) (ρ : Nat → V)
    (op : nbe.NatOp) : Prop where
  numerals : ∀ k x, R.NatDen ψ k x →
    x = ConLeche.Semantics.interp V ρ (ConLeche.Model.natLit m φ k)
  boolTrue : op = .Beq ∨ op = .Ble → ∀ x, Denotes R.cval R.image ψ (fun _ => pt) (.const boolTrueName []) x →
    x = ConLeche.Semantics.interp V ρ (m.acval boolTrueName φ)
  boolFalse : op = .Beq ∨ op = .Ble → ∀ x, Denotes R.cval R.image ψ (fun _ => pt) (.const boolFalseName []) x →
    x = ConLeche.Semantics.interp V ρ (m.acval boolFalseName φ)

/-- Four named constructor-head denotations establish all interpretation
agreement needed by the source arithmetic theorems. Numeral agreement follows
from the exact reading, without an independent literal law. -/
theorem conLecheAgreement_of_heads {W : World} {R : Reading V} {ψ : Assign}
    {image : ConLeche.Env} (hR : ReadingMatches W R) {z s : U32}
    (hz : W.known.nat_zero = some z) (hs : W.known.nat_succ = some s)
    (m : ConLeche.Model.EnvModel V image) (φ : ConLeche.Name → Nat) (ρ : Nat → V)
    (op : nbe.NatOp)
    (hzero : R.ConstDen z [] ψ
      (ConLeche.Semantics.interp V ρ (m.acval natZeroName φ)))
    (hsucc : R.ConstDen s [] ψ
      (ConLeche.Semantics.interp V ρ (m.acval natSuccName φ)))
    (ht : Denotes R.cval R.image ψ (fun _ => pt) (.const boolTrueName [])
      (ConLeche.Semantics.interp V ρ (m.acval boolTrueName φ)))
    (hf : Denotes R.cval R.image ψ (fun _ => pt) (.const boolFalseName [])
      (ConLeche.Semantics.interp V ρ (m.acval boolFalseName φ))) :
    ConLecheAgreement R ψ m φ ρ op :=
  ⟨numeral_spine hR hz hs ψ _ _ ρ hzero hsucc, fun _ _ hx => Denotes_functional hx ht,
    fun _ _ hx => Denotes_functional hx hf⟩

/-- The fourteen con-leche numeral theorems imply the evaluator's operation
meanings under explicit interpretation agreement. `NatOps`, `NatHeads`,
`DivMod` and the definition lookup concern `image`, not the Rust environment;
they must be transported or established separately. -/
theorem binaryMeaning_of_conLeche {W : World} {R : Reading V} {ψ : Assign}
    {image : ConLeche.Env} (hR : ReadingMatches W R)
    (m : ConLeche.Model.EnvModel V image) (φ : ConLeche.Name → Nat) (ρ : Nat → V)
    (hops : ConLeche.Model.NatOps m φ) (hheads : ConLeche.Model.NatHeads m φ)
    (hdm : ConLeche.Model.DivMod m φ) (op : nbe.NatOp)
    (ha : ConLecheAgreement R ψ m φ ρ op) {cv : ConLeche.ConstantVal} {body : ConLeche.Expr}
    {hint : ConLeche.ReducibilityHint}
    (hf : image.find? (operationName op) = some (.defnInfo cv body hint)) :
    BinaryMeaning W R ψ (ConLeche.Semantics.interp V ρ (m.acval (operationName op) φ)) op := by
  cases op with
  | Add =>
    intro a b A B X hA hB hX
    rw [ha.numerals a A hA, ha.numerals b B hB, ha.numerals (a + b) X hX]
    exact ConLeche.Model.natOpV_add m hops hheads hf ρ a b
  | Sub =>
    intro a b A B X hA hB hX
    rw [ha.numerals a A hA, ha.numerals b B hB, ha.numerals (a - b) X hX]
    exact ConLeche.Model.natOpV_sub m hops hheads hf ρ a b
  | Mul =>
    intro a b A B X hA hB hX
    rw [ha.numerals a A hA, ha.numerals b B hB, ha.numerals (a * b) X hX]
    exact ConLeche.Model.natOpV_mul m hops hheads hf ρ a b
  | Pow =>
    intro a b A B X hA hB hX
    rw [ha.numerals a A hA, ha.numerals b B hB, ha.numerals (a ^ b) X hX]
    exact ConLeche.Model.natOpV_pow m hops hheads hf ρ a b
  | Div =>
    intro a b A B X hA hB hX
    rw [ha.numerals a A hA, ha.numerals b B hB, ha.numerals (a / b) X hX]
    exact ConLeche.Model.natOpV_div hops hheads hdm hf ρ a b
  | Mod =>
    intro a b A B X hA hB hX
    rw [ha.numerals a A hA, ha.numerals b B hB, ha.numerals (a % b) X hX]
    exact ConLeche.Model.natOpV_mod hops hheads hdm hf ρ a b
  | Gcd =>
    intro a b A B X hA hB hX
    rw [ha.numerals a A hA, ha.numerals b B hB, ha.numerals (Nat.gcd a b) X hX]
    exact ConLeche.Model.natOpV_gcd hops hheads hdm hf ρ a b
  | Land =>
    intro a b A B X hA hB hX
    rw [ha.numerals a A hA, ha.numerals b B hB, ha.numerals (a &&& b) X hX]
    exact ConLeche.Model.natOpV_land hops hheads hdm hf ρ a b
  | Lor =>
    intro a b A B X hA hB hX
    rw [ha.numerals a A hA, ha.numerals b B hB, ha.numerals (a ||| b) X hX]
    exact ConLeche.Model.natOpV_lor hops hheads hdm hf ρ a b
  | Xor =>
    intro a b A B X hA hB hX
    rw [ha.numerals a A hA, ha.numerals b B hB, ha.numerals (a ^^^ b) X hX]
    exact ConLeche.Model.natOpV_xor hops hheads hdm hf ρ a b
  | ShiftLeft =>
    intro a b A B X hA hB hX
    rw [ha.numerals a A hA, ha.numerals b B hB, ha.numerals (a <<< b) X hX]
    exact ConLeche.Model.natOpV_shiftLeft hops hheads hdm hf ρ a b
  | ShiftRight =>
    intro a b A B X hA hB hX
    rw [ha.numerals a A hA, ha.numerals b B hB, ha.numerals (a >>> b) X hX]
    exact ConLeche.Model.natOpV_shiftRight hops hheads hdm hf ρ a b
  | Beq =>
    intro a b k A B X hk hA hB hX
    simp only [operationName]
    rw [ha.numerals a A hA, ha.numerals b B hB,
      ConLeche.Model.natOpV_beq m hops hheads hf ρ a b]
    by_cases h : a = b
    · simp only [h, ite_true] at hk ⊢
      exact (ha.boolTrue (Or.inl rfl) X (constDen_known hR (by simp [knownNames]) hk.1 hX)).symm
    · simp only [h, ite_false] at hk ⊢
      exact (ha.boolFalse (Or.inl rfl) X (constDen_known hR (by simp [knownNames]) hk.1 hX)).symm
  | Ble =>
    intro a b k A B X hk hA hB hX
    simp only [operationName]
    rw [ha.numerals a A hA, ha.numerals b B hB,
      ConLeche.Model.natOpV_ble m hops hheads hf ρ a b]
    by_cases h : a ≤ b
    · simp only [h, ite_true] at hk ⊢
      exact (ha.boolTrue (Or.inr rfl) X (constDen_known hR (by simp [knownNames]) hk.1 hX)).symm
    · simp only [h, ite_false] at hk ⊢
      exact (ha.boolFalse (Or.inr rfl) X (constDen_known hR (by simp [knownNames]) hk.1 hX)).symm

end Kernel.Proof.Native
