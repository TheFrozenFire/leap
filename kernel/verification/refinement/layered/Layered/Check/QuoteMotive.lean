import Layered.Check.Scoping
import Layered.Nbe.Motives
import Layered.Nbe.Physical.OuterNbe

/-!
# The Read-Back Motive

What `Engine::quote` (`nbe.rs:5442-5509`) establishes about its result
(`ideas/quote-soundness.md`). The reading coordinates `(Γ, ρ, Ξ, φ, sub)` are fixed by the caller.
Read-back writes the rigid level `j` as `Bound (d - 1 - j)`, which reads as the slot `k - d + j` of
`Ξ`. The world and the local frame are taken after the call, since read-back allocates nodes and can
materialize locals. The result's universe levels use only the frame's parameters: the store may hold
levels over a declaration's own parameters, so this is a premise on the returned term.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms
open Metalean Metalean.Checker.Value CategoryTheory Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- Every `Sort` level and every constant's universe argument reachable in the term `e` uses only the
parameters `ps`. -/
inductive TermLevelsIn (W : Nbe.World) (ps : List U32) : U32 → Prop where
  | bound {e i} : W.node e = some (.Bound i) → TermLevelsIn W ps e
  | free {e i} : W.node e = some (.Free i) → TermLevelsIn W ps e
  | natLit {e k} : W.node e = some (.Nat k) → TermLevelsIn W ps e
  | strLit {e s} : W.node e = some (.Str s) → TermLevelsIn W ps e
  | sort {e l} : W.node e = some (.«Sort» l) → W.LevelUsesOnly l ps → TermLevelsIn W ps e
  | const {e c us} : W.node e = some (.Const c us) →
      (∀ j ∈ UniverseArgs.toList us, W.LevelUsesOnly j ps) → TermLevelsIn W ps e
  | app {e f a} : W.node e = some (.App f a) → TermLevelsIn W ps f → TermLevelsIn W ps a →
      TermLevelsIn W ps e
  | lam {e t b} : W.node e = some (.Lam t b) → TermLevelsIn W ps t → TermLevelsIn W ps b →
      TermLevelsIn W ps e
  | pi {e t b} : W.node e = some (.Pi t b) → TermLevelsIn W ps t → TermLevelsIn W ps b →
      TermLevelsIn W ps e
  | letE {e t v b} : W.node e = some (.Let t v b) → TermLevelsIn W ps t → TermLevelsIn W ps v →
      TermLevelsIn W ps b → TermLevelsIn W ps e
  | proj {e o i s} : W.node e = some (.Proj o i s) → TermLevelsIn W ps s → TermLevelsIn W ps e

/-- The read-back motive: the term `r` quoted from a value `a` at binder depth `d` reads, in every
later world and local frame and under every caller-fixed reading coordinates, as a term definitionally
equal to every typed term `a` represents, and every other reading of `r` agrees with it. -/
def MotiveQuote (g : GenContextC) (en' : nbe.Engine) (G' : Ghost) (Δ : Ctx) (d : Nat) (a : CVal) (r : U32) :
    Prop :=
  ∀ (W : Nbe.World) (T : LocalTable) (Δ' : Ctx) (L : LogicalWorld),
    WorldExtends (engineWorld en') W → LocalTable.Grows G'.locals T →
    OFrame T Δ (.dependent Δ.context) Δ' →
    WorldAgreesC W g (fun c => CValNames W.node a c ∨ CCtxNames W.node Δ' c) L →
    L.ps = Δ.params → L.unsafe_ = false → TermLevelsIn W Δ.params r →
    ∀ {k n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (Ξ : LocalTele L.ζ L.ps.length k n) (φ : U32 → Option (Var k)) (sub : Subst L.ζ L.ps.length k n),
      (L.E[Γ] ⊢ ok) → CtxEquiv L.E Ξ.toCtx Γ → SubstEquiv L.E Γ sub Ξ.letSubst →
      FreeMapAgrees ρ.loc φ sub → LocalsOK W L Γ ρ Δ'.locals → RigidDomBelow ρ.rigid d →
      ∀ (hdk : d ≤ k), (∀ j x (hj : j < d), ρ.rigid j = some x → sub ⟨k - d + j, by omega⟩ = .var x) →
      ∀ e : Expr L.ζ L.ps.length n, RepC W L Γ ρ a e → (∃ T', L.E[Γ] ⊢ e : T') →
      ∃ r' : Expr L.ζ L.ps.length k,
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ r r' ∧
        ExprProjTeleOK L.E L.B L.nodes r r' ∧
        (∀ T', L.E[Γ] ⊢ e : T' → L.E[Γ] ⊢ e ≡ r'.subst sub : T') ∧
        ∀ r₂, ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ r r₂ →
          ∀ T', L.E[Γ] ⊢ e : T' → L.E[Γ] ⊢ r'.subst sub ≡ r₂.subst sub : T'

end Layered.Check
