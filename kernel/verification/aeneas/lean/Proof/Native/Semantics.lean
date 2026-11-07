import Proof.Nbe.SemanticLiterals

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Native

open Nbe

universe v
variable {V : Type v} [SetTheory V]

/-- The mathematical output of each arithmetic shortcut at universe assignment
`φ`, on the numerals' and the declared Boolean constructors' meanings. This is
the value interface to the pinned-package numeral theorems, without resource
limits. -/
def BinaryMeaning (W : World) (R : Reading V) (φ : Assign) (f : V) : nbe.NatOp → Prop
  | .Add => ∀ a b A B X, R.NatDen φ a A → R.NatDen φ b B → R.NatDen φ (a + b) X → app (app f A) B = X
  | .Sub => ∀ a b A B X, R.NatDen φ a A → R.NatDen φ b B → R.NatDen φ (a - b) X → app (app f A) B = X
  | .Mul => ∀ a b A B X, R.NatDen φ a A → R.NatDen φ b B → R.NatDen φ (a * b) X → app (app f A) B = X
  | .Pow => ∀ a b A B X, R.NatDen φ a A → R.NatDen φ b B → R.NatDen φ (a ^ b) X → app (app f A) B = X
  | .Div => ∀ a b A B X, R.NatDen φ a A → R.NatDen φ b B → R.NatDen φ (a / b) X → app (app f A) B = X
  | .Mod => ∀ a b A B X, R.NatDen φ a A → R.NatDen φ b B → R.NatDen φ (a % b) X → app (app f A) B = X
  | .Gcd => ∀ a b A B X, R.NatDen φ a A → R.NatDen φ b B → R.NatDen φ (Nat.gcd a b) X →
      app (app f A) B = X
  | .Beq => ∀ a b k A B X, W.Known (if a = b then W.known.bool_true else W.known.bool_false) k →
      R.NatDen φ a A → R.NatDen φ b B → R.ConstDen k [] φ X → app (app f A) B = X
  | .Ble => ∀ a b k A B X, W.Known (if a ≤ b then W.known.bool_true else W.known.bool_false) k →
      R.NatDen φ a A → R.NatDen φ b B → R.ConstDen k [] φ X → app (app f A) B = X
  | .Land => ∀ a b A B X, R.NatDen φ a A → R.NatDen φ b B → R.NatDen φ (a &&& b) X →
      app (app f A) B = X
  | .Lor => ∀ a b A B X, R.NatDen φ a A → R.NatDen φ b B → R.NatDen φ (a ||| b) X →
      app (app f A) B = X
  | .Xor => ∀ a b A B X, R.NatDen φ a A → R.NatDen φ b B → R.NatDen φ (a ^^^ b) X →
      app (app f A) B = X
  | .ShiftLeft => ∀ a b A B X, R.NatDen φ a A → R.NatDen φ b B → R.NatDen φ (a <<< b) X →
      app (app f A) B = X
  | .ShiftRight => ∀ a b A B X, R.NatDen φ a A → R.NatDen φ b B → R.NatDen φ (a >>> b) X →
      app (app f A) B = X

private theorem named_denotation {W : World} {R : Reading V} {Δ θ n r x}
    (hn : W.Named n [] r) (h : ValDenotes W R Δ θ r x) : R.ConstDen n [] θ.φ x := by
  obtain ⟨c, _, rfl⟩ := hn
  exact h.const_inv

/-- All fourteen mathematical operation meanings imply exactly the result
clause required by `SemWorld.native`, including Boolean results and the
kernel's exponent and shift resource gates. -/
theorem binaryMeaning_nativeResult {W : World} {R : Reading V} {Δ θ f}
    {op : nbe.NatOp} {a b r A B} (hm : BinaryMeaning W R θ.φ f op)
    (hr : NativeResult W op a b r) (ha : R.NatDen θ.φ a A) (hb : R.NatDen θ.φ b B) {x}
    (hx : ValDenotes W R Δ θ r x) : appN f [A, B] = x := by
  cases op with
  | Add | Sub | Mul | Div | Mod | Gcd | Land | Lor | Xor | ShiftRight =>
    subst r
    exact hm a b A B x ha hb hx.nat_inv
  | Pow =>
    obtain ⟨_, rfl⟩ := hr
    exact hm a b A B x ha hb hx.nat_inv
  | ShiftLeft =>
    rcases hr with ⟨rfl, rfl⟩ | ⟨_, _, rfl⟩
    · have hzero := hm 0 b A B x ha hb
      rw [Nat.zero_shiftLeft] at hzero
      exact hzero hx.nat_inv
    · exact hm a b A B x ha hb hx.nat_inv
  | Beq | Ble =>
    obtain ⟨k, hk, hn⟩ := hr
    exact hm a b k A B x hk ha hb (named_denotation hn hx)

/-- A package-level numeral theorem, transported to the world's constants and
literals, supplies the native semantic law. Establishing `hm` from clean
declaration, recursor and literal laws is a separate proof obligation. -/
theorem native_of_binaryMeaning {W : World} {R : Reading V}
    (hm : ∀ n d op (us : List Lvl) (φ : Assign) C, W.authorized n → W.natOp n = some op →
      W.decl n = some d → d.params.length = us.length → R.ConstDen n us φ C →
      BinaryMeaning W R φ C op) :
    ∀ n d op a b r (us : List Lvl), W.authorized n → W.natOp n = some op →
      W.decl n = some d → d.params.length = us.length → NativeResult W op a b r →
      ∀ Δ θ C A B x, R.ConstDen n us θ.φ C → R.NatDen θ.φ a A → R.NatDen θ.φ b B →
        ValDenotes W R Δ θ r x → appN C [A, B] = x := by
  intro n d op a b r us ha ho hd hu hr Δ θ C A B x hC hA hB hx
  exact binaryMeaning_nativeResult (hm n d op us θ.φ C ha ho hd hu hC) hr hA hB hx

end Kernel.Proof.Native
