import Proof.Nbe.SemanticLiterals

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Native

open Nbe

universe v
variable {V : Type v} [SetTheory V]

/-- A binary arithmetic function computes the specified result on every
reading of its input and output numeral constructor forms. -/
def BinaryNumeralMeaning (R : Reading V) (φ : Assign) (f : V)
    (result : Nat → Nat → Nat) : Prop :=
  ∀ a b A B X, R.NatDen φ a A → R.NatDen φ b B → R.NatDen φ (result a b) X →
    app (app f A) B = X

/-- A comparison computes the denotation of the corresponding named Boolean
constructor, with the universe assignment induced by its empty arguments. -/
def BinaryBooleanMeaning (R : Reading V) (φ : Assign) (f : V)
    (result : Nat → Nat → Bool) : Prop :=
  ∀ a b A B X, R.NatDen φ a A → R.NatDen φ b B →
    Denotes R.cval R.image φ (fun _ => pt)
      (.const (if result a b then boolTrueName else boolFalseName) []) X →
    app (app f A) B = X

/-- The mathematical output of each arithmetic shortcut, read through
con-leche's `Denotes`. This interface to the pinned-package numeral theorems
omits the evaluator's resource limits. -/
def BinaryMeaning (R : Reading V) (φ : Assign) (f : V) : nbe.NatOp → Prop
  | .Add => BinaryNumeralMeaning R φ f (· + ·)
  | .Sub => BinaryNumeralMeaning R φ f (· - ·)
  | .Mul => BinaryNumeralMeaning R φ f (· * ·)
  | .Pow => BinaryNumeralMeaning R φ f (· ^ ·)
  | .Div => BinaryNumeralMeaning R φ f (· / ·)
  | .Mod => BinaryNumeralMeaning R φ f (· % ·)
  | .Gcd => BinaryNumeralMeaning R φ f Nat.gcd
  | .Beq => BinaryBooleanMeaning R φ f (fun a b => decide (a = b))
  | .Ble => BinaryBooleanMeaning R φ f (fun a b => decide (a ≤ b))
  | .Land => BinaryNumeralMeaning R φ f (· &&& ·)
  | .Lor => BinaryNumeralMeaning R φ f (· ||| ·)
  | .Xor => BinaryNumeralMeaning R φ f (· ^^^ ·)
  | .ShiftLeft => BinaryNumeralMeaning R φ f (· <<< ·)
  | .ShiftRight => BinaryNumeralMeaning R φ f (· >>> ·)

private theorem named_denotation {W : World} {R : Reading V} {Δ θ n r x}
    (hn : W.Named n [] r) (h : ValDenotes W R Δ θ r x) : R.ConstDen n [] θ.φ x := by
  obtain ⟨c, _, rfl⟩ := hn
  exact h.const_inv

/-- All fourteen mathematical operation meanings imply exactly the result
clause required by `SemWorld.native`, including the known-name pins for Boolean
results and the kernel's exponent and shift resource gates. -/
theorem binaryMeaning_nativeResult {W : World} {R : Reading V} {f : V}
    (hR : ReadingMatches W R) {op : nbe.NatOp} {a b r}
    {Δ θ A B x} (hm : BinaryMeaning R θ.φ f op)
    (hr : NativeResult W op a b r) (hA : R.NatDen θ.φ a A) (hB : R.NatDen θ.φ b B)
    (hx : ValDenotes W R Δ θ r x) : appN f [A, B] = x := by
  cases op with
  | Add | Sub | Mul | Div | Mod | Gcd | Land | Lor | Xor | ShiftRight =>
    subst r
    exact hm a b A B x hA hB hx.nat_inv
  | Pow =>
    obtain ⟨_, rfl⟩ := hr
    exact hm a b A B x hA hB hx.nat_inv
  | ShiftLeft =>
    rcases hr with ⟨rfl, rfl⟩ | ⟨_, _, rfl⟩
    · apply hm 0 b A B x hA hB
      simpa only [Nat.zero_shiftLeft] using hx.nat_inv
    · exact hm a b A B x hA hB hx.nat_inv
  | Beq =>
    obtain ⟨k, hk, hn⟩ := hr
    apply hm a b A B x hA hB
    by_cases hab : a = b
    · simp only [hab, ite_true] at hk
      simpa only [hab, decide_true, ite_true] using
        constDen_known hR (by simp [knownNames]) hk.1 (named_denotation hn hx)
    · simp only [hab, ite_false] at hk
      simpa only [hab, decide_false, ite_false] using
        constDen_known hR (by simp [knownNames]) hk.1 (named_denotation hn hx)
  | Ble =>
    obtain ⟨k, hk, hn⟩ := hr
    apply hm a b A B x hA hB
    by_cases hab : a ≤ b
    · simp only [hab, ite_true] at hk
      simpa only [hab, decide_true, ite_true] using
        constDen_known hR (by simp [knownNames]) hk.1 (named_denotation hn hx)
    · simp only [hab, ite_false] at hk
      simpa only [hab, decide_false, ite_false] using
        constDen_known hR (by simp [knownNames]) hk.1 (named_denotation hn hx)

/-- Operation meanings at the exact reading of each authorized constant
supply `SemWorld.native`. `ConstDen` reads the constant through `cval` at the
assignment induced by its declared parameters and supplied universe arguments.
Establishing the operation meanings from clean laws is a separate obligation. -/
theorem native_of_binaryMeaning {W : World} {R : Reading V} (hR : ReadingMatches W R)
    (hm : ∀ n d op (us : List Lvl) (φ : Assign) C,
      W.authorized n → W.natOp n = some op → W.decl n = some d →
      d.params.length = us.length → R.ConstDen n us φ C → BinaryMeaning R φ C op) :
    ∀ n d op a b r (us : List Lvl), W.authorized n → W.natOp n = some op →
      W.decl n = some d → d.params.length = us.length → NativeResult W op a b r →
      ∀ Δ θ C A B x, R.ConstDen n us θ.φ C → R.NatDen θ.φ a A → R.NatDen θ.φ b B →
        ValDenotes W R Δ θ r x → appN C [A, B] = x := by
  intro n d op a b r us ha ho hd hu hr Δ θ C A B x hC hA hB hx
  exact binaryMeaning_nativeResult hR (hm n d op us θ.φ C ha ho hd hu hC) hr hA hB hx

end Kernel.Proof.Native
