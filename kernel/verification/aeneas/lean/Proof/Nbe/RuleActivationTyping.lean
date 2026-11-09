import Proof.Nbe.RuleActivation
import Proof.Nbe.RecursorRuleTyping

open Aeneas Aeneas.Std Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

/-- Actual source inference persists when checked recursor rules are activated. -/
theorem FullCheckTemplate.activate {source target parameters term}
    (checked : FullCheckTemplate source parameters term)
    (activation : WorldActivates source target) (closed : source.Closed) :
    FullCheckTemplate target parameters term := by
  obtain ⟨frame, type, parameters, inference⟩ := checked
  exact ⟨frame, type, parameters, activation.derives closed inference⟩

/-- The successful pre-install subject-reduction check transports across rule activation. Its declaration describes the proposed rules; the source world's active declaration can still have an empty rule list. -/
def RuleApplicationCheck.activate {source target handle declaration rule}
    (checked : RuleApplicationCheck source handle declaration rule)
    (activation : WorldActivates source target) (closed : source.Closed) :
    RuleApplicationCheck target handle declaration rule :=
  { checked with
    constructorDeclared := activation.unchanged checked.constructorDeclared (by
      intro np ni nm minors k parent empty
      rw [checked.constructorKind] at empty
      cases empty)
    constructorHeadChecked := activation.derives closed checked.constructorHeadChecked
    constructorApplied := activation.derives closed checked.constructorApplied
    leftHeadChecked := activation.derives closed checked.leftHeadChecked
    leftChecked := activation.derives closed checked.leftChecked
    rightChecked := activation.derives closed checked.rightChecked
    rightEvaluated := activation.derives closed checked.rightEvaluated
    rightApplied := activation.derives closed checked.rightApplied
    agreement := checked.agreement.imp (activation.derives closed) (activation.derives closed) }

/-- The installed rule's identity certificate is issued from its actual application check, including both full inferences and their comparison. -/
theorem checked_rule_of_installed_application {W names engine handle declaration rule}
    (matching : StructuralWorldMatches W names engine) (nodes : W.SyntaxStored)
    (declared : W.decl handle = some declaration)
    (checked : RuleApplicationCheck W handle declaration rule) :
    Nonempty (CheckedRuleTyping W handle declaration rule) := by
  obtain ⟨raw, found, info⟩ := matching.declLookup declared
  obtain ⟨image, read⟩ := matching.installedDecl found
  have rawKind := info.kind.symm.trans checked.kind
  obtain ⟨expression, body⟩ : ∃ expression,
      ExprReads engine.t engine.env noLocals rule.rhs expression := by
    cases read with
    | decl signature reading =>
      rw [rawKind] at reading
      cases reading with
      | recursor readings =>
        obtain ⟨rhs, _, reading⟩ := forall₂_mem_left readings checked.member
        cases reading with
        | rule ctorName body => exact ⟨_, body⟩
  rw [matching.storage, matching.environment] at body
  exact ⟨{
    source := W, sourceMatching := ⟨names, engine, matching⟩, sourceNodes := nodes,
    sourceDeclaration := declaration, original := rule, representative := rule.rhs,
    frame := checked.frame, bound := 0, declared := declared,
    recursor := ⟨_, _, _, _, _, _, _, checked.kind, checked.member⟩,
    constructor := rfl, fields := rfl, parameters := checked.parameters,
    reading := SourceBody.refl body, generatedCheck := checked.template,
    suppliedCheck := checked.template, agreement := .same rfl,
    sourceApplication := checked, currentApplication := checked }⟩

/-- A rule becomes certified after its actual check and the subsequent activation; the earlier world contributes only derivations made while its rule list was inactive. -/
theorem checked_rule_of_activated_application {source target names engine handle declaration rule}
    (activation : WorldActivates source target) (closed : source.Closed)
    (matching : StructuralWorldMatches target names engine) (nodes : target.SyntaxStored)
    (declared : target.decl handle = some declaration)
    (checked : RuleApplicationCheck source handle declaration rule) :
    Nonempty (CheckedRuleTyping target handle declaration rule) :=
  checked_rule_of_installed_application matching nodes declared (checked.activate activation closed)

end Kernel.Proof.Nbe
