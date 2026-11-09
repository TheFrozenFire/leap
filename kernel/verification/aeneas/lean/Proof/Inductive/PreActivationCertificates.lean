import Proof.Inductive.PreActivationChecks
import Proof.Inductive.ConstructorState
import Proof.Inductive.IssuedCheckingSequence

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

/-- The actual full inference of a rule applied to its formal prefix and fields supplies a source template for the stored RHS. Its source is the right-inference checkpoint, before rule installation. -/
theorem RuleCheckCalls.right_template {application before rule after names parameters expression}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (calls : RuleCheckCalls application before rule after)
    (state : ConstructorState names {en := {calls.start.en with t := calls.appliedTerms}})
    (universes : state.frame.params = parameters)
    (reading : ExprReads calls.appliedTerms calls.start.en.env (localTypes state.context)
      calls.appliedTerm expression) :
    ∃ target : ConstructorState names calls.inferred,
      ConstructorStateExtension state target ∧ FullCheckTemplate target.world parameters rule.rhs := by
  obtain ⟨target, extension, _, type, expr, checked, resultRead, readbackEvidence⟩ :=
    constructorState_post state
      (checker_infer_spec core readback calls.rightInference state.invariant (inv_closed state.invariant)
        state.ambient state.store.terms state.telescope state.invariant.store.rootEnv (by trivial)
        (checker_input_scoping_of_inv state.invariant state.telescope reading))
  have applications := (calls.rightApplications.mono (arenaExtends_of_prefix extension.nodes)).in_world target.invariant
  exact ⟨target, extension, FullCheckTemplate.of_applied applications
    (extension.frame.params.trans universes) checked⟩

/-- The actual right-inference checkpoint exports both its RHS template and the issuance bounds required by the following checker phase. -/
theorem RuleCheckCalls.right_template_bounded {application before rule after names parameters expression}
    (issuedCalls : Needs.IssuedCheckCalls names)
    (calls : RuleCheckCalls application before rule after)
    (state : ConstructorState names {en := {calls.start.en with t := calls.appliedTerms}})
    (bounds : CheckerPhaseBounds state.ghost calls.start.en.s)
    (universes : state.frame.params = parameters)
    (reading : ExprReads calls.appliedTerms calls.start.en.env (localTypes state.context)
      calls.appliedTerm expression) :
    ∃ target : ConstructorState names calls.inferred,
      ConstructorStateExtension state target ∧ CheckerPhaseBounds target.ghost calls.inferred.en.s ∧
      FullCheckTemplate target.world parameters rule.rhs := by
  have post := issuedCalls (.term calls.rightInference) state.invariant (inv_closed state.invariant)
    state.ambient state.store.terms state.telescope state.invariant.store.rootEnv (by trivial)
    (checker_input_scoping_of_inv state.invariant state.telescope reading)
  obtain ⟨target, extension, _, retained, type, handle, expr, checked, resultRead, readback⟩ :=
    constructorState_post_issued state bounds post
  have applications := (calls.rightApplications.mono (arenaExtends_of_prefix extension.nodes)).in_world target.invariant
  exact ⟨target, extension, retained, FullCheckTemplate.of_applied applications
    (extension.frame.params.trans universes) checked⟩

end Kernel.Proof.Inductive
