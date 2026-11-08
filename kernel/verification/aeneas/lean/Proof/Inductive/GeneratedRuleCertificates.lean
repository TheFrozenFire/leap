import Proof.Inductive.Needs
import Proof.Nbe.CheckedRuleCertificates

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

end Kernel.Proof.Inductive
