import Proof.Inductive.RuleIssuance
import Proof.Inductive.ConstructorRestart
import Proof.Inductive.StoredSyntax

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

set_option backward.isDefEq.respectTransparency false

/-- Reused-store checker creation and the actual pre-activation recursor run
issue the signature and every RHS certificate. The complete output state reads
the parser's returned syntax, environment and store. -/
theorem check_recursor_rules_source_certificates
    {before after declaration names entry expression keys recursorName}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame)
    (state : ConstructorState names entry)
    (snapshot : entry.en.t = before.t ∧ entry.en.env = before.env ∧ entry.en.s = before.checks)
    (bounds : CheckerPhaseBounds state.ghost entry.en.s)
    (known : nbe.Known.new entry.en.env = ok state.world.known)
    (injectiveNames : Levels.NamesInjective before.env.name_keys)
    (recursorRead : CNameReads before.env declaration.name recursorName)
    (parameterReadings : Levels.ParamsRead before.env.name_keys declaration.params.val keys)
    (signatureRead : ExprReads before.t before.env noLocals declaration.ty expression)
    (rhsReadings : ∀ np ni nm minors rules k parent,
      declaration.kind = .Recursor np ni nm minors rules k parent →
      ∀ rule ∈ rules.val, ∃ expression, ExprReads before.t before.env noLocals rule.rhs expression)
    (run : inductive.check_recursor_rules before declaration = ok (.Ok (), after)) :
    ∃ (checked : check.Checker) (target : ConstructorState names checked),
      checked.en.t = after.t ∧ checked.en.env = after.env ∧ checked.en.s = after.checks ∧
      ReadingExtends before.t after.t before.env after.env ∧
      WorldExtends state.world target.world ∧
      Nonempty (CheckedBody target.world keys declaration.ty) ∧
      ∀ np ni nm minors rules k parent,
        declaration.kind = .Recursor np ni nm minors rules k parent →
        ∀ rule ∈ rules.val, Nonempty (CheckedBody target.world keys rule.rhs) := by
  obtain ⟨checker, checked, created, checkerEnvironment, checking, returned⟩ :=
    check_recursor_rules_checker run
  have created' : check.Checker.new entry.en.t entry.en.env entry.en.s declaration.params = ok checker := by
    simpa only [snapshot.1, snapshot.2.1, snapshot.2.2] using created
  obtain ⟨fresh, sameWorld, _, _, freshFrame, _⟩ := constructorState_fresh state
    bounds.contexts bounds.catalog bounds.scopes known
    (by
      rw [snapshot.2.1]
      exact parameterReadings.imp (fun _ _ reading => by
        obtain ⟨structuralName, read, equal⟩ := reading
        exact ⟨structuralName, read, equal⟩)) created'
  obtain ⟨termsEq, envEq, _⟩ := checker_new_shape created
  obtain ⟨calls⟩ := recursor_rules_preActivation_checks checking
  obtain ⟨target, growth, signature, rules⟩ := calls.source_templates core readback gate fresh
    (by simpa only [envEq] using injectiveNames)
    (by simpa only [envEq] using recursorRead)
    (by simpa only [envEq] using parameterReadings)
    (by simpa only [termsEq, envEq] using signatureRead)
    (by intro rule member
        obtain ⟨expression, reading⟩ := rhsReadings _ _ _ _ _ _ _ calls.kind rule member
        exact ⟨expression, by simpa only [termsEq, envEq] using reading⟩)
  have parameters : fresh.frame.params = keys := by rw [freshFrame]; rfl
  have targetEnvironment : checked.en.env = after.env := by
    rw [returned]
    exact growth.environment.trans checkerEnvironment
  have readingGrowth : ReadingExtends before.t checked.en.t before.env checked.en.env := by
    simpa only [termsEq, envEq] using growth.reading
  refine ⟨checked, target, by rw [returned], targetEnvironment, by rw [returned], ?_, ?_, ?_, ?_⟩
  · simpa only [returned, targetEnvironment] using readingGrowth
  · rw [← sameWorld]
    exact growth.world.toWorldExtends
  · exact ⟨checkedBody_of_inv target.invariant
      (by simpa only [returned, targetEnvironment] using signatureRead.mono readingGrowth)
      (by simpa only [parameters] using signature)⟩
  · intro np ni nm minors rs k parent kind rule member
    have sameRules : rs = calls.rules := by
      have same := kind.symm.trans calls.kind
      cases same
      rfl
    rw [sameRules] at member
    obtain ⟨expression, reading⟩ := rhsReadings _ _ _ _ _ _ _ calls.kind rule member
    exact ⟨checkedBody_of_inv target.invariant (reading.mono readingGrowth)
      (by simpa only [parameters] using rules rule member)⟩

end Kernel.Proof.Inductive
