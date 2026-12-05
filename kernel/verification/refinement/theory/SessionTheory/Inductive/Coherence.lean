module

public import SessionTheory.Inductive.Certified

@[expose] public section

/-!
# Coherence of readings at a stage

At a stage rule set `K` of a block (`stageFRules`, `stageCRules`, `stageR0Rules`) the successor world is
not known to be well formed, so the convertibility of two readings of one tree cannot come from the
successor's metatheory. It comes from the predecessor's, through the slot interpretation of the stage
metatheory (inductive theory, section 10, L1–L7): any reading of a tree is convertible at `K` to a chosen
reading whose projections carry their predecessor certificates (`ExprDenotesC`). This is L8, the stage
form of `exprDenotes_unique_defeq_gen`, and it gives the universal conjunct of `TypedReadC`.
-/

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

set_option autoImplicit false

variable {H : Type} (index : H → Nat)

/-- Entrywise convertible contexts of one length, at the rule set `K`. -/
inductive CtxEquivAt {ζ : Sigs} (E : Env ζ) (K : HeadRuleSet ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Ctx ζ ℓ 0 n → Prop where
  | nil : CtxEquivAt E K .nil .nil
  | snoc {n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} {t₁ t₂ : Expr ζ ℓ n} :
      CtxEquivAt E K Γ₁ Γ₂ → TypeEqR E K Γ₁ t₁ t₂ → CtxEquivAt E K (Γ₁.snoc t₁) (Γ₂.snoc t₂)

/-- Two substitutions into `Γ` that agree up to equality or conversion in `Γ`, at the rule set `K`. -/
def SubstEquivAt {ζ : Sigs} (E : Env ζ) (K : HeadRuleSet ζ) {ℓ k n : Nat} (Γ : Ctx ζ ℓ 0 n)
    (σ₁ σ₂ : Subst ζ ℓ k n) : Prop :=
  ∀ v : Var k, σ₁ v = σ₂ v ∨ ∃ T : Expr ζ ℓ n, E[Γ] ⊢[K] σ₁ v ≡ σ₂ v : T

/-- L8, coherence of readings at a stage rule set: over a well formed predecessor and a well formed
block, a chosen reading whose projections carry their predecessor certificates is convertible at `K` to
every other reading of the same tree, under convertible contexts and substitutions at `K`. -/
theorem exprDenotes_coherent_at {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre₀ : punitEnv.as ⟶ E₀.as} {ι : IndSig}
    {I : Inductive ζ₀ ι} {K : HeadRuleSet (ζ₀.snoc (.inductive ι))}
    (hE₀ : EnvWF E₀) (hI : InductiveBlockWF E₀ I)
    (hK : K = stageFRules ∨ K = stageCRules ∨ K = stageR0Rules)
    {pre : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as} {B : BindingTable H (E₀.snoc (.inductive I)) pre}
    {nodes : Nat → Option (NodeView H)} {levels : Nat → Option (LevelView H)} {ps : List H} {hnodup : ps.Nodup}
    {k n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ps.length 0 n}
    {Ξ₁ Ξ₂ : LocalTele (ζ₀.snoc (.inductive ι)) ps.length k n}
    {sub₁ sub₂ : Subst (ζ₀.snoc (.inductive ι)) ps.length k n}
    {φ : H → Option (Var k)} {e : H} {e₁ e₂ : Expr (ζ₀.snoc (.inductive ι)) ps.length k}
    {T : Expr (ζ₀.snoc (.inductive ι)) ps.length n}
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) K Γ)
    (hctx₁ : CtxEquivAt (E₀.snoc (.inductive I)) K Ξ₁.toCtx Γ)
    (hctx₂ : CtxEquivAt (E₀.snoc (.inductive I)) K Ξ₂.toCtx Γ)
    (hsub₁ : SubstEquivAt (E₀.snoc (.inductive I)) K Γ sub₁ Ξ₁.letSubst)
    (hsub₂ : SubstEquivAt (E₀.snoc (.inductive I)) K Γ sub₂ Ξ₂.letSubst)
    (hsub₁₂ : SubstEquivAt (E₀.snoc (.inductive I)) K Γ sub₁ sub₂)
    (h1 : ExprDenotesC index E₀ pre₀ I K B nodes levels ps hnodup Ξ₁ φ e e₁)
    (h2 : ExprDenotes index (E₀.snoc (.inductive I)) K B nodes levels ps hnodup Ξ₂ φ e e₂)
    (hty : (E₀.snoc (.inductive I))[Γ] ⊢[K] e₁.subst sub₁ : T) :
    (E₀.snoc (.inductive I))[Γ] ⊢[K] e₁.subst sub₁ ≡ e₂.subst sub₂ : T := by
  sorry

/-- The universal conjunct of `TypedReadC` at a stage rule set: a certified reading typed at `K` in a
context well formed at `K` is a typed reading with certificates. -/
theorem typedReadC_of_exprDenotesC {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre₀ : punitEnv.as ⟶ E₀.as} {ι : IndSig}
    {I : Inductive ζ₀ ι} {K : HeadRuleSet (ζ₀.snoc (.inductive ι))}
    (hE₀ : EnvWF E₀) (hI : InductiveBlockWF E₀ I)
    (hK : K = stageFRules ∨ K = stageCRules ∨ K = stageR0Rules)
    {pre : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as} {B : BindingTable H (E₀.snoc (.inductive I)) pre}
    {nodes : Nat → Option (NodeView H)} {levels : Nat → Option (LevelView H)} {ps : List H} {hnodup : ps.Nodup}
    {n m : Nat} {Ξ : LocalTele (ζ₀.snoc (.inductive ι)) ps.length n m} {φ : H → Option (Var n)} {e : H}
    {r : Expr (ζ₀.snoc (.inductive ι)) ps.length n} {T : Expr (ζ₀.snoc (.inductive ι)) ps.length m}
    (hΞ : CtxWFR (E₀.snoc (.inductive I)) K Ξ.toCtx)
    (h : ExprDenotesC index E₀ pre₀ I K B nodes levels ps hnodup Ξ φ e r)
    (hty : (E₀.snoc (.inductive I))[Ξ.toCtx] ⊢[K] r.subst Ξ.letSubst : T) :
    TypedReadC index E₀ pre₀ I K B nodes levels ps hnodup Ξ φ e r T := by
  sorry

end Leap.SessionTheory
