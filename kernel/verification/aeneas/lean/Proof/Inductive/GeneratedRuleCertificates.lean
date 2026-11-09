import Proof.Inductive.GenerateInstallation
import Proof.Inductive.Needs
import Proof.Nbe.CheckedRuleCertificates
import Proof.Nbe.RecursorRuleTyping

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- Independently established generated-rule templates give identity certificates for each exact installed rule, at the structural universe parameters read by its evaluator-world declaration. No later rule-validation call is used. -/
theorem Needs.GeneratedRuleTemplates.installed_certificates {W names engine declarations}
    (templates : Needs.GeneratedRuleTemplates W declarations)
    (matching : StructuralWorldMatches W names engine) (nodes : W.SyntaxStored)
    (installed : ∀ declaration ∈ declarations,
      lookupDecl engine.env declaration.name = ok (some declaration)) :
    ∀ raw ∈ declarations, ∀ declaration np ni nm minors rules k parent rule,
      W.decl raw.name = some declaration →
      declaration.kind = .Recursor np ni nm minors rules k parent → rule ∈ rules.val →
      Nonempty (CheckedRule W raw.name declaration rule) := by
  intro raw member declaration np ni nm minors rules k parent rule declared kind ruleMember
  obtain ⟨actual, found, info⟩ := matching.declLookup declared
  have equal : actual = raw := Option.some.inj (Result.ok_injective (found.symm.trans (installed raw member)))
  subst actual
  have parameters := info.params
  rw [matching.environment] at parameters
  exact checked_rule_of_installed_template matching nodes declared kind ruleMember
    (templates raw member declaration.params parameters np ni nm minors rules k parent
      (info.kind.symm.trans kind) rule ruleMember)

/-- Current-world subject reduction of the formal rule application supplies the independent generic templates for the exact installed generated declarations. Extraction uses the RHS at the head of that application, rather than later computation-rule validation. -/
theorem generatedRuleTemplates_of_recursorRulesTyped {W names engine declarations}
    (typed : RecursorRulesTyped W)
    (matching : StructuralWorldMatches W names engine)
    (installed : ∀ declaration ∈ declarations,
      lookupDecl engine.env declaration.name = ok (some declaration)) :
    Needs.GeneratedRuleTemplates W declarations := by
  intro raw member parameters universes np ni nm minors rules k parent kind rule ruleMember
  rcases matching.decls raw.name with ⟨actual, declaration, found, declared, info⟩ | ⟨missing, _⟩
  · have equal := Option.some.inj (Result.ok_injective (found.symm.trans (installed raw member)))
    subst actual
    have params : declaration.params = parameters :=
      forall₂_functional (r := CNameReads W.environment) CNameReads.functional
        (by simpa only [matching.environment] using info.params) universes
    rw [← params]
    exact typed.template declared (info.kind.trans kind) ruleMember
  · have impossible := installed raw member
    rw [missing] at impossible
    cases Result.ok_injective impossible

/-- The current-world hypothesis retains the original supplied-rule source and `RuleLink` when exposing final declaration certificates. -/
theorem RecursorRulesTyped.installed_certificates {W} (typed : RecursorRulesTyped W) :
    ∀ handle declaration np ni nm minors rules k parent rule,
      W.decl handle = some declaration → declaration.kind = .Recursor np ni nm minors rules k parent →
      rule ∈ rules.val → Nonempty (CheckedRule W handle declaration rule) := by
  intro handle declaration np ni nm minors rules k parent rule declared kind member
  obtain ⟨certificate⟩ := typed handle declaration np ni nm minors rules k parent rule declared kind member
  exact ⟨certificate.toCheckedRule⟩

/-- The actual ordinary generator's installed recursors receive templates from the named current-world rule-typing interface at their exact structural universe parameters. -/
theorem generate_rule_templates {before after inds ctors recnames declarations recursive reflexive W names engine}
    (run : inductive.generate before inds ctors recnames = ok (.Ok (declarations, recursive, reflexive), after))
    (matching : StructuralWorldMatches W names engine) (environment : engine.env = after.env)
    (typed : RecursorRulesTyped W) : Needs.GeneratedRuleTemplates W declarations.val := by
  apply generatedRuleTemplates_of_recursorRulesTyped typed matching
  intro declaration member
  rw [environment]
  exact generate_recursors_installed run declaration member

end Kernel.Proof.Inductive
