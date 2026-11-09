import Proof.Inductive.StoredSyntax
import Proof.Inductive.PiOpeningInterface
import Proof.Inductive.SubstitutionInvariant
import Proof.Nbe.ClosedDeclarations

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- Executable opening of a fully checked Π by a free local retains the full codomain sort check through SP's local-opening interface. The declaration and rule certificates are transported through the actual term allocation. -/
theorem checker_subst_pi_local_opening
    {W G Δ names} {before : check.Checker} {body argument result terms assignment bodyExpr argumentExpr
      signature domain signatureType index declaration}
    (opening : ∀ world, Needs.TypedPiLocalOpening world)
    (gate : Needs.NativeTermsFrame)
    (invariant : Inv W G Δ names before.en)
    (declarations : CheckedDeclarations W)
    (rules : RecursorRulesTyped W)
    (successor : NatSuccSignature (worldWithTerms W before.en terms))
    (native : NativeStepsTyped (worldWithTerms W before.en terms))
    (quotient : QuotSignatures (worldWithTerms W before.en terms))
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
    ∃ type level, InferD target Δ .full (.mk id []) result type ∧ WhnfD target Δ type (.sort level) := by
  obtain ⟨extension, valid, preserved, resultRead⟩ := checker_subst_inv gate invariant store source input call
  obtain ⟨nodes, _, universes⟩ := subst_prefix call
  have growth : ReadingExtends before.en.t terms before.en.env before.en.env :=
    ⟨arenaExtends_of_prefix nodes, by rw [universes]; exact .refl _, .refl _⟩
  have worldGrowth : ReadingExtends W.terms (worldWithTerms W before.en terms).terms
      W.environment (worldWithTerms W before.en terms).environment := by
    simpa only [invariant.world.storage, invariant.world.environment, worldWithTerms] using growth
  have retained := declarations.replay worldGrowth rfl extension.toWorldExtends
  have currentRules : RecursorRulesTyped (worldWithTerms W before.en terms) := by
    intro handle installed np ni nm minors rs k parent rule declared kind member
    obtain ⟨certificate⟩ := rules handle installed np ni nm minors rs k parent rule declared kind member
    exact ⟨certificate.mono worldGrowth extension.toWorldExtends (inv_closed invariant)⟩
  have inputWorld : ExprReads (worldWithTerms W before.en terms).terms
      (worldWithTerms W before.en terms).environment assignment argument argumentExpr := by
    simpa only [worldWithTerms, ← invariant.world.environment] using input.mono growth
  have sourceWorld : ExprReads (worldWithTerms W before.en terms).terms
      (worldWithTerms W before.en terms).environment assignment body bodyExpr := by
    simpa only [worldWithTerms, ← invariant.world.environment] using source.mono growth
  have targetWorld : ExprReads (worldWithTerms W before.en terms).terms
      (worldWithTerms W before.en terms).environment assignment result (bodyExpr.instantiate1 argumentExpr) := by
    rw [ConLeche.Expr.instantiate1Lift_eq_instantiate1
      (ConLeche.Expr.looseBVarsBounded_iff.mpr (by omega))] at resultRead
    simpa only [worldWithTerms, ← invariant.world.environment] using resultRead
  refine ⟨extension, valid, preserved, ?_⟩
  exact opening _ valid.syntaxStored (retained.worldComplete valid.syntaxStored)
    retained.constructorTypesChecked retained.definitionBodiesChecked successor currentRules native quotient
    Δ G names _ assignment signature domain body argument result index declaration signatureType bodyExpr argumentExpr
    valid (extension.node _ _ node) (extension.toWorldExtends.derives (inv_closed invariant) checked)
    localDeclaration explicit (extension.toWorldExtends.derives (inv_closed invariant) domainEvaluated)
    (extension.node _ _ argumentNode) sourceWorld inputWorld closedArgument targetWorld

end Kernel.Proof.Inductive
