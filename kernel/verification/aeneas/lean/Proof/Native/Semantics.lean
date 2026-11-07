import Proof.Nbe.SemanticSpec

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Native

open Nbe

universe v
variable {V : Type v} [SetTheory V]

/-- The mathematical output of each arithmetic shortcut, with comparisons
represented by the world's declared Boolean constructors. This is the value
interface to the pinned-package numeral theorems, without resource limits. -/
def BinaryMeaning (W : World) (M : Model V) (f : V) : nbe.NatOp → Prop
  | .Add => ∀ a b, app (app f (M.nat a)) (M.nat b) = M.nat (a + b)
  | .Sub => ∀ a b, app (app f (M.nat a)) (M.nat b) = M.nat (a - b)
  | .Mul => ∀ a b, app (app f (M.nat a)) (M.nat b) = M.nat (a * b)
  | .Pow => ∀ a b, app (app f (M.nat a)) (M.nat b) = M.nat (a ^ b)
  | .Div => ∀ a b, app (app f (M.nat a)) (M.nat b) = M.nat (a / b)
  | .Mod => ∀ a b, app (app f (M.nat a)) (M.nat b) = M.nat (a % b)
  | .Gcd => ∀ a b, app (app f (M.nat a)) (M.nat b) = M.nat (Nat.gcd a b)
  | .Beq => ∀ a b k, W.Known (if a = b then W.known.bool_true else W.known.bool_false) k →
      app (app f (M.nat a)) (M.nat b) = M.const k []
  | .Ble => ∀ a b k, W.Known (if a ≤ b then W.known.bool_true else W.known.bool_false) k →
      app (app f (M.nat a)) (M.nat b) = M.const k []
  | .Land => ∀ a b, app (app f (M.nat a)) (M.nat b) = M.nat (a &&& b)
  | .Lor => ∀ a b, app (app f (M.nat a)) (M.nat b) = M.nat (a ||| b)
  | .Xor => ∀ a b, app (app f (M.nat a)) (M.nat b) = M.nat (a ^^^ b)
  | .ShiftLeft => ∀ a b, app (app f (M.nat a)) (M.nat b) = M.nat (a <<< b)
  | .ShiftRight => ∀ a b, app (app f (M.nat a)) (M.nat b) = M.nat (a >>> b)

private theorem nat_denotation {W : World} {M : Model V} {Δ θ k x}
    (h : ValDenotes W M Δ θ (.nat k) x) : x = M.nat k := by
  cases h; rfl

private theorem named_denotation {W : World} {M : Model V} {Δ θ n r x}
    (hn : W.Named n [] r) (h : ValDenotes W M Δ θ r x) : x = M.const n [] := by
  obtain ⟨c, _, rfl⟩ := hn
  generalize he : (CVal.neutral (.const n [] c) [] : CVal) = r at h
  cases h with
  | const => cases he; rfl
  | spineApp => simp at he
  | spineProj => simp at he
  | rigid | loc | lam | pi | lamType | sort | nat | str => cases he

/-- All fourteen mathematical operation meanings imply exactly the result
clause required by `SemWorld.native`, including Boolean results and the
kernel's exponent and shift resource gates. -/
theorem binaryMeaning_nativeResult {W : World} {M : Model V} {f : V}
    {op : nbe.NatOp} {a b r} (hm : BinaryMeaning W M f op)
    (hr : NativeResult W op a b r) {Δ θ x} (hx : ValDenotes W M Δ θ r x) :
    appN f [M.nat a, M.nat b] = x := by
  cases op with
  | Add | Sub | Mul | Div | Mod | Gcd | Land | Lor | Xor | ShiftRight =>
    subst r
    exact (hm a b).trans (nat_denotation hx).symm
  | Pow =>
    obtain ⟨_, rfl⟩ := hr
    exact (hm a b).trans (nat_denotation hx).symm
  | ShiftLeft =>
    rcases hr with ⟨rfl, rfl⟩ | ⟨_, _, rfl⟩
    · have hzero := hm 0 b
      rw [Nat.zero_shiftLeft] at hzero
      exact hzero.trans (nat_denotation hx).symm
    · exact (hm a b).trans (nat_denotation hx).symm
  | Beq | Ble =>
    obtain ⟨k, hk, hn⟩ := hr
    exact (hm a b k hk).trans (named_denotation hn hx).symm

/-- A package-level numeral theorem, transported to the world's constants and
literals, supplies the native semantic law. Establishing `hm` from clean
declaration, recursor and literal laws is a separate proof obligation. -/
theorem native_of_binaryMeaning {W : World} {M : Model V}
    (hm : ∀ n d op (us : List Lvl) (φ : Assign), W.authorized n → W.natOp n = some op →
      W.decl n = some d → d.params.length = us.length →
      BinaryMeaning W M (M.const n (us.map (· φ))) op) :
    ∀ n d op a b r (us : List Lvl), W.authorized n → W.natOp n = some op →
      W.decl n = some d → d.params.length = us.length → NativeResult W op a b r →
      ∀ Δ θ x, ValDenotes W M Δ θ r x →
        appN (M.const n (us.map (· θ.φ))) [M.nat a, M.nat b] = x := by
  intro n d op a b r us ha ho hd hu hr Δ θ x hx
  exact binaryMeaning_nativeResult (hm n d op us θ.φ ha ho hd hu) hr hx

end Kernel.Proof.Native
