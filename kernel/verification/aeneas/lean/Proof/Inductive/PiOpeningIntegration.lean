import Proof.Inductive.StoredSyntax
import Proof.Inductive.PiOpeningInterface
import Proof.Inductive.SubstitutionInvariant

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- Executable opening retains the source's actual Π check and the exact target substitution reading, together with both storage invariants. -/
theorem checker_subst_pi_local_opening
    {W G Δ names} {before : check.Checker} {body argument result terms assignment bodyExpr argumentExpr
      signature domain signatureType index declaration}
    (gate : Needs.NativeTermsFrame)
    (invariant : Inv W G Δ names before.en)
    (store : Terms.StoreInvariant before.en.t before.en.env assignment)
    (node : W.node signature = some (.Pi domain body))
    (checked : InferD W Δ .full (.mk id []) signature signatureType)
    (localDeclaration : Δ.locals index.val = some declaration)
    (explicit : declaration.value = none)
    (domainEvaluated : EvalD W Δ (.mk id []) domain declaration.ty)
    (argumentNode : W.node argument = some (.Free index))
    (source : ExprReads before.en.t before.en.env assignment body bodyExpr)
    (input : ExprReads before.en.t before.en.env assignment argument argumentExpr)
    (closedArgument : argumentExpr.bvarBound = 0)
    (call : term.Terms.subst before.en.t body argument = ok (result, terms)) :
    let target := worldWithTerms W before.en terms
    TermsWorldExtends W target before.en.t terms before.en.env ∧
    Inv target G Δ names {before.en with t := terms} ∧
    Terms.StoreInvariant terms before.en.env assignment ∧
    ExprReads target.terms target.environment assignment result (bodyExpr.instantiate1 argumentExpr) ∧
    PiOpenedTemplate W target Δ assignment signature domain body argument result index declaration
      signatureType bodyExpr argumentExpr := by
  obtain ⟨extension, valid, preserved, resultRead⟩ := checker_subst_inv gate invariant store source input call
  obtain ⟨nodes, _, universes⟩ := subst_prefix call
  have growth : ReadingExtends before.en.t terms before.en.env before.en.env :=
    ⟨arenaExtends_of_prefix nodes, by rw [universes]; exact .refl _, .refl _⟩
  have worldGrowth : ReadingExtends W.terms (worldWithTerms W before.en terms).terms
      W.environment (worldWithTerms W before.en terms).environment := by
    simpa only [invariant.world.storage, invariant.world.environment, worldWithTerms] using growth
  have inputWorld : ExprReads W.terms W.environment assignment argument argumentExpr := by
    simpa only [invariant.world.storage, invariant.world.environment] using input
  have sourceWorld : ExprReads W.terms W.environment assignment body bodyExpr := by
    simpa only [invariant.world.storage, invariant.world.environment] using source
  have targetWorld : ExprReads (worldWithTerms W before.en terms).terms
      (worldWithTerms W before.en terms).environment assignment result (bodyExpr.instantiate1 argumentExpr) := by
    rw [ConLeche.Expr.instantiate1Lift_eq_instantiate1
      (ConLeche.Expr.looseBVarsBounded_iff.mpr (by omega))] at resultRead
    simpa only [worldWithTerms, ← invariant.world.environment] using resultRead
  exact ⟨extension, valid, preserved, targetWorld,
    typedPiLocalOpening W _ Δ G names before.en assignment signature domain body argument result index declaration
      signatureType bodyExpr argumentExpr invariant extension.toWorldExtends worldGrowth node checked
      localDeclaration explicit domainEvaluated argumentNode sourceWorld inputWorld closedArgument targetWorld⟩

end Kernel.Proof.Inductive
