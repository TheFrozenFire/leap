import Lean.Meta.Tactic.Simp.Simproc

/-! `simp` builds congruence proofs (`mkCongrFun`, `mkCongrArg`, `mkCongr`, `mkEqTrans`, `mkOfEqTrue`,
`mkImpCongr`, `mkFunExt`), reapplies extra arguments to Lean simprocs, and inspects `FunInfo`
under the caller's `zetaDelta` configuration, so local `let` abbreviations for function or equality
types unfold as in stock Lean. -/

open Lean Meta Simp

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

-- Overapplied Lean simproc returning a proof whose equality type is a local `let`-abbreviated function type.
def wrapFn (f : Nat → Nat) : Nat → Nat := f

simproc_decl reduceWrapFn (wrapFn _) := fun e => do
  let lctx ← getLCtx
  let some decl := lctx.findFromUserName? `hWrap | return .continue
  return .done { expr := e.appArg!, proof? := some decl.toExpr }

example (f : Nat → Nat) (n : Nat) : wrapFn f n = f n := by
  let W := Nat → Nat
  have hWrap : @Eq W (wrapFn f) f := rfl
  simp only [↓reduceWrapFn]

-- Lean simproc returning a proof whose equality itself is behind a local `let`, under `funext` and `implies_congr`.
def wrapVal (n : Nat) : Nat := n

simproc_decl reduceWrapVal (wrapVal _) := fun e => do
  let lctx ← getLCtx
  let some decl := lctx.findFromUserName? `hEq | return .continue
  return .done { expr := e.appArg!, proof? := some decl.toExpr }

example (n : Nat) : (fun _ : Nat => wrapVal n) = (fun _ : Nat => n) := by
  let E := wrapVal n = n
  have hEq : E := rfl
  simp only [↓reduceWrapVal]

def wrapProp (p : Prop) : Prop := p

simproc_decl reduceWrapProp (wrapProp _) := fun e => do
  let lctx ← getLCtx
  let some decl := lctx.findFromUserName? `hProp | return .continue
  return .done { expr := e.appArg!, proof? := some decl.toExpr }

example (p q : Prop) : (wrapProp p → q) = (p → q) := by
  let E := wrapProp p = p
  have hProp : E := rfl
  simp only [↓reduceWrapProp]

-- `FunInfo` (`param_deps`) unfolds a local `let` function type so `simp -instances` still recognizes `isInstance`.
example (a b : Inhabited Nat) (h : a = b) :
    let W := ∀ {_ : Inhabited Nat}, Nat
    ∀ (f : W), @f a = @f b := by
  intro W f
  fail_if_success simp -instances only [h]
  rw [h]
