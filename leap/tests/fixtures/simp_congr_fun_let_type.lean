/-! `simp` builds congruence proofs (`mkCongrFun`, `mkCongrArg`, `mkCongr`, `mkEqTrans`, `mkOfEqTrue`)
and checks arrow types under the caller's `zetaDelta` configuration, so local `let` abbreviations for
function types unfold when applying extra arguments or combining proofs. -/

example (u : (Nat → Nat) → Nat → Nat) (f : Nat → Nat)
    (h : u f = f) (n : Nat) : u f n = f n := by
  let W := Nat → Nat
  have h' : @Eq W (u f) f := h
  simp only [h']

example (u : (Nat → Nat → Nat) → Nat → Nat → Nat) (f : Nat → Nat → Nat)
    (h : u f = f) (m n : Nat) : u f m n = f m n := by
  let W := Nat → Nat → Nat
  have h' : @Eq W (u f) f := h
  simp only [h']

example (u : (Nat → Nat) → Nat → Nat) (f : Nat → Nat)
    (h : u f = f) (m n : Nat) (hmn : m = n) : u f m = f n := by
  let W := Nat → Nat
  have h' : @Eq W (u f) f := h
  simp only [h', hmn]

def FnTy := Nat → Nat

example (u : FnTy → FnTy) (f : FnTy) (h : u f = f) (n : Nat) : u f n = f n := by
  simp only [h]

example (c : Prop) [Decidable c] (hc : c) (f g : Nat → Nat) (n : Nat) :
    (let W := Nat → Nat; @ite W c _ f g) n = f n := by
  let W := Nat → Nat
  change (@ite W c _ f g) n = f n
  simp only [hc, ite_true]
