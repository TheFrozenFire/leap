import Proof.Inductive.GenerateInstallation
import Proof.Inductive.Needs
import Proof.Nbe.CheckedRuleCertificates
import Proof.Nbe.RuleActivationTyping

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- The current-world hypothesis retains the original supplied-rule source and `RuleLink` when exposing final declaration certificates. -/
theorem RecursorRulesTyped.installed_certificates {W} (typed : RecursorRulesTyped W) :
    ∀ handle declaration np ni nm minors rules k parent rule,
      W.decl handle = some declaration → declaration.kind = .Recursor np ni nm minors rules k parent →
      rule ∈ rules.val → Nonempty (CheckedRule W handle declaration rule) := by
  intro handle declaration np ni nm minors rules k parent rule declared kind member
  obtain ⟨certificate⟩ := typed handle declaration np ni nm minors rules k parent rule declared kind member
  exact ⟨certificate.toCheckedRule⟩

/-- Ordinary generation issues installed rule certificates from actual subject-reduction checks performed before rule activation. -/
theorem generate_rule_certificates
    {before after inds ctors recnames declarations recursive reflexive source target names engine}
    (run : inductive.generate before inds ctors recnames = ok (.Ok (declarations, recursive, reflexive), after))
    (matching : StructuralWorldMatches target names engine) (environment : engine.env = after.env)
    (nodes : target.SyntaxStored) (activation : WorldActivates source target) (closed : source.Closed)
    (checks : ∀ raw ∈ declarations.val, ∀ declaration np ni nm minors rules k parent rule,
      target.decl raw.name = some declaration →
      declaration.kind = .Recursor np ni nm minors rules k parent → rule ∈ rules.val →
      Nonempty (RuleApplicationCheck source raw.name declaration rule)) :
    ∀ raw ∈ declarations.val, ∀ declaration np ni nm minors rules k parent rule,
      target.decl raw.name = some declaration →
      declaration.kind = .Recursor np ni nm minors rules k parent → rule ∈ rules.val →
      Nonempty (CheckedRuleTyping target raw.name declaration rule) := by
  intro raw member declaration np ni nm minors rules k parent rule declared kind ruleMember
  obtain ⟨checked⟩ := checks raw member declaration np ni nm minors rules k parent rule declared kind ruleMember
  exact checked_rule_of_activated_application activation closed matching nodes declared checked

/-- Actual pre-activation RHS checks issue the installed body certificates needed
by `WorldMatches`. Value-spine realization is a separate obligation of the stronger
`RecursorRulesTyped` interface. -/
theorem checked_rule_of_activated_template
    {source target names engine handle declaration np ni nm minors rules k parent rule}
    (activation : WorldActivates source target) (closed : source.Closed)
    (matching : StructuralWorldMatches target names engine) (nodes : target.SyntaxStored)
    (declared : target.decl handle = some declaration)
    (kind : declaration.kind = .Recursor np ni nm minors rules k parent)
    (member : rule ∈ rules.val)
    (checked : FullCheckTemplate source declaration.params rule.rhs) :
    Nonempty (CheckedRule target handle declaration rule) :=
  checked_rule_of_installed_template matching nodes declared kind member
    (checked.activate activation closed)

end Kernel.Proof.Inductive
