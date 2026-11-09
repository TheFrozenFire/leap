import Proof.Spec.BlockPackageReading

open ConLeche ConLeche.SetTheory

namespace Kernel.Proof.ModelConstruction
open Semantics ConLeche.Term ConLeche.Verify
open Kernel.Proof.Inductive (Local Checking Opens FullTelescope GeneratedPackage)

/-- **A weak-head opening of a type**: every binder's domain is exposed by weak-head reduction and the opened local's type is that domain or convertible to it; the residual is a weak-head result of the body. Full telescopes and the Π steps of positivity derivations are openings. -/
inductive Opening (J : Checking) : List Local → ConLeche.Expr → List Local → ConLeche.Expr → Prop
  | done {Γ e rest} : J.whnf Γ e rest → Opening J Γ e [] rest
  | bind {Γ e a b x xs rest} : J.whnf Γ e (.forallE a b) → (x.type = a ∨ J.defeq Γ a x.type) →
      x.id ∉ Γ.map Local.id → Opening J (Γ ++ [x]) (b.instantiate1 x.expr) xs rest → Opening J Γ e (x :: xs) rest

/-- The checking phases of a generation package, at their universe parameters. -/
def Pkg.phases (b : GeneratedPackage) : List Checking :=
  [Checking.interpretation b.phases.before b.block.universes,
    Checking.interpretation b.phases.withFormers b.block.universes,
    Checking.interpretation b.phases.withConstructors b.recursorUniverses,
    Checking.interpretation b.phases.withRecursors b.recursorUniverses]

universe v
variable {V : Type v} [SetTheory V]

/-- **(SEM3) Two openings of one type agree**: two weak-head openings, in phases of the generation package, of one type in one context, of equal length or both fully exposed, have equal length and read the same binder domains at every universe assignment, every spine fitting the context and all values fitting the earlier binders. At every fitting spine their residuals read alike; when both residuals apply the same constant, their arguments read alike pointwise. This is soundness of the openings' weak-head and conversion steps at the constructed valuation, with the weak-head results of one type agreeing on the arguments of a common head and on their number of exposed binders. -/
def OpeningsAgree (b : GeneratedPackage) (acval : Name → (Name → Nat) → Term)
    (env : Env) : Prop :=
  ∀ J₁ J₂, J₁ ∈ Pkg.phases b → J₂ ∈ Pkg.phases b → ∀ (Γ : List Local) (e : ConLeche.Expr)
    (xs₁ xs₂ : List Local) (rest₁ rest₂ : ConLeche.Expr), Opening J₁ Γ e xs₁ rest₁ → Opening J₂ Γ e xs₂ rest₂ →
    (xs₁.length = xs₂.length ∨ (∀ a c, rest₁ ≠ .forallE a c) ∧ ∀ a c, rest₂ ≠ .forallE a c) →
    xs₁.length = xs₂.length ∧ ∀ (ψ : Name → Nat) (ρ : Nat → V) (γs : List V),
    SpineFit ρ (readTele acval env (place Γ 0) 0 Γ ψ) γs →
    (∀ i vs, SpineFit (consList γs ρ) ((readTele acval env (place (Γ ++ xs₁) 0) Γ.length xs₁ ψ).take i) vs →
      (readTele acval env (place (Γ ++ xs₁) 0) Γ.length xs₁ ψ)[i]?.map (interp V (consList (γs ++ vs) ρ))
        = (readTele acval env (place (Γ ++ xs₂) 0) Γ.length xs₂ ψ)[i]?.map (interp V (consList (γs ++ vs) ρ))) ∧
    ∀ vs, SpineFit (consList γs ρ) (readTele acval env (place (Γ ++ xs₁) 0) Γ.length xs₁ ψ) vs →
      interp V (consList (γs ++ vs) ρ) (readAt acval env (place (Γ ++ xs₁) 0) (Γ ++ xs₁).length rest₁ ψ)
        = interp V (consList (γs ++ vs) ρ) (readAt acval env (place (Γ ++ xs₂) 0) (Γ ++ xs₂).length rest₂ ψ) ∧
      ∀ n us, rest₁.getAppFn = .const n us → rest₂.getAppFn = .const n us →
        rest₁.getAppArgs.map (fun a => interp V (consList (γs ++ vs) ρ)
            (readAt acval env (place (Γ ++ xs₁) 0) (Γ ++ xs₁).length a ψ))
          = rest₂.getAppArgs.map (fun a => interp V (consList (γs ++ vs) ρ)
            (readAt acval env (place (Γ ++ xs₂) 0) (Γ ++ xs₂).length a ψ))

end Kernel.Proof.ModelConstruction
