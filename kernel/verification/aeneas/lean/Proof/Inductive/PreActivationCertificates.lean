import Proof.Inductive.PreActivationChecks
import Proof.Inductive.RuleTelescopeState
import Proof.Inductive.ApplicationState
import Proof.Inductive.IssuedCheckingSequence

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

/-- The recorded signature telescope and major-premise exposure connect the checked signature state to the first rule-check state. -/
theorem RecursorCheckCalls.rule_state {before declaration after names expression}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (calls : RecursorCheckCalls before declaration after)
    (state : ConstructorState names calls.signatureChecker)
    (reading : ExprReads calls.signatureChecker.en.t calls.signatureChecker.en.env
      (localTypes state.context) declaration.ty expression) :
    ∃ target : ConstructorState names calls.ruleChecker, ConstructorStateExtension state target ∧
      ∃ arguments a b,
        List.Forall₂ (ExprReads calls.ruleChecker.en.t calls.ruleChecker.en.env (localTypes target.context))
          calls.leadingArguments.val arguments ∧
        ExprReads calls.ruleChecker.en.t calls.ruleChecker.en.env (localTypes target.context) calls.majorType a ∧
        ExprReads calls.ruleChecker.en.t calls.ruleChecker.en.env (localTypes target.context) calls.majorBody b := by
  obtain ⟨opened, firstGrowth, arguments, residual, _, argumentsRead, restRead⟩ :=
    checker_telescope_state gate (recursor_telescope_callback gate) state trivial reading calls.telescopeCall
  obtain ⟨target, lastGrowth, a, b, domainRead, bodyRead⟩ :=
    constructorState_pi core readback opened restRead calls.majorCall
  exact ⟨target, firstGrowth.trans lastGrowth, arguments, a, b,
    argumentsRead.imp (fun _ _ reading => lastGrowth.expr reading), domainRead, bodyRead⟩

/-- The retained parameter telescope and repeated field exposure connect the instantiated constructor signature to the application's field checkpoint. -/
theorem RuleCheckCalls.field_state {application before rule after names expression}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (calls : RuleCheckCalls application before rule after)
    (state : ConstructorState names {en := {before.en with t := calls.instantiatedTerms}})
    (reading : ExprReads calls.instantiatedTerms before.en.env (localTypes state.context) calls.instantiatedType expression)
    (parameters : ∀ handle ∈ application.induct_args.val, ∃ expression,
      ExprReads calls.instantiatedTerms before.en.env (localTypes state.context) handle expression) :
    ∃ target : ConstructorState names calls.fieldChecker, ConstructorStateExtension state target ∧
      ∃ fields result,
        List.Forall₂ (ExprReads calls.fieldChecker.en.t calls.fieldChecker.en.env (localTypes target.context))
          calls.fields.val fields ∧
        ExprReads calls.fieldChecker.en.t calls.fieldChecker.en.env (localTypes target.context) calls.fieldTail result := by
  obtain ⟨opened, firstGrowth, arguments, residual, _, argumentsRead, restRead⟩ :=
    checker_telescope_state gate parameter_telescope_callback state parameters reading calls.parameterCall
  obtain ⟨target, lastGrowth, fields, result, fieldsRead, resultRead⟩ :=
    whnf_fields_state core readback gate opened restRead calls.fieldCall
  exact ⟨target, firstGrowth.trans lastGrowth, fields, result, fieldsRead, resultRead⟩

/-- Actual RHS application construction connects the left-inference result to the right-inference input without assuming a separate checkpoint invariant. -/
theorem RuleCheckCalls.right_state {application before rule after names expression leading fields}
    (gate : Needs.NativeTermsFrame) (calls : RuleCheckCalls application before rule after)
    (state : ConstructorState names calls.start)
    (injectiveNames : Levels.NamesInjective calls.start.en.env.name_keys)
    (reading : ExprReads calls.start.en.t calls.start.en.env (localTypes state.context) rule.rhs expression)
    (prefixReadings : List.Forall₂ (ExprReads calls.start.en.t calls.start.en.env (localTypes state.context))
      application.prefix.val leading)
    (fieldReadings : List.Forall₂ (ExprReads calls.start.en.t calls.start.en.env (localTypes state.context))
      calls.fields.val fields) :
    ∃ target : ConstructorState names {en := {calls.start.en with t := calls.appliedTerms}},
      ConstructorStateExtension state target ∧ target.context = state.context ∧
      target.ghost = state.ghost ∧ target.frame = state.frame ∧
      ExprReads calls.appliedTerms calls.start.en.env (localTypes target.context) calls.appliedTerm
        ((leading ++ fields).foldl ConLeche.Expr.app expression) := by
  obtain ⟨prefixed, prefixGrowth, prefixContext, prefixGhost, prefixFrame, prefixRead⟩ :=
    constructorState_apps gate state injectiveNames reading prefixReadings calls.rightPrefixCall
  obtain ⟨target, fieldGrowth, fieldContext, fieldGhost, fieldFrame, appliedRead⟩ :=
    constructorState_apps gate prefixed injectiveNames prefixRead
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using
        fieldReadings.imp (fun _ _ reading => prefixGrowth.expr reading)) calls.rightFieldsCall
  exact ⟨target, prefixGrowth.trans fieldGrowth, fieldContext.trans prefixContext,
    fieldGhost.trans prefixGhost, fieldFrame.trans prefixFrame, by simpa only [List.foldl_append] using appliedRead⟩

/-- The actual full inference of a rule applied to its formal leading and fields supplies a source template for the stored RHS. Its source is the right-inference checkpoint, before rule installation. -/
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
  have applications := ((calls.rightApplications state.store.terms.nodes).mono (arenaExtends_of_prefix extension.nodes)).in_world target.invariant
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
  have applications := ((calls.rightApplications state.store.terms.nodes).mono (arenaExtends_of_prefix extension.nodes)).in_world target.invariant
  exact ⟨target, extension, retained, FullCheckTemplate.of_applied applications
    (extension.frame.params.trans universes) checked⟩

/-- A rule's actual applied full check supplies its stored RHS template from the preceding checker state and the exact formal argument readings. -/
theorem RuleCheckCalls.right_template_from_start {application before rule after names parameters expression leading fields}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (calls : RuleCheckCalls application before rule after)
    (state : ConstructorState names calls.start)
    (injectiveNames : Levels.NamesInjective calls.start.en.env.name_keys)
    (universes : state.frame.params = parameters)
    (reading : ExprReads calls.start.en.t calls.start.en.env (localTypes state.context) rule.rhs expression)
    (prefixReadings : List.Forall₂ (ExprReads calls.start.en.t calls.start.en.env (localTypes state.context))
      application.prefix.val leading)
    (fieldReadings : List.Forall₂ (ExprReads calls.start.en.t calls.start.en.env (localTypes state.context))
      calls.fields.val fields) :
    ∃ target : ConstructorState names calls.inferred,
      ConstructorStateExtension state target ∧ FullCheckTemplate target.world parameters rule.rhs := by
  obtain ⟨applied, applicationGrowth, _, _, frame, appliedRead⟩ :=
    calls.right_state gate state injectiveNames reading prefixReadings fieldReadings
  obtain ⟨target, checkingGrowth, template⟩ := calls.right_template (parameters := parameters) core readback applied
    (by rw [frame]; exact universes) appliedRead
  exact ⟨target, applicationGrowth.trans checkingGrowth, template⟩

/-- Pure RHS construction keeps issuance bounds unchanged, and the subsequent actual full check retains them for the next installer phase. -/
theorem RuleCheckCalls.right_template_bounded_from_start {application before rule after names parameters expression leading fields}
    (issuedCalls : Needs.IssuedCheckCalls names) (gate : Needs.NativeTermsFrame)
    (calls : RuleCheckCalls application before rule after)
    (state : ConstructorState names calls.start)
    (bounds : CheckerPhaseBounds state.ghost calls.start.en.s)
    (injectiveNames : Levels.NamesInjective calls.start.en.env.name_keys)
    (universes : state.frame.params = parameters)
    (reading : ExprReads calls.start.en.t calls.start.en.env (localTypes state.context) rule.rhs expression)
    (prefixReadings : List.Forall₂ (ExprReads calls.start.en.t calls.start.en.env (localTypes state.context))
      application.prefix.val leading)
    (fieldReadings : List.Forall₂ (ExprReads calls.start.en.t calls.start.en.env (localTypes state.context))
      calls.fields.val fields) :
    ∃ target : ConstructorState names calls.inferred,
      ConstructorStateExtension state target ∧ CheckerPhaseBounds target.ghost calls.inferred.en.s ∧
      FullCheckTemplate target.world parameters rule.rhs := by
  obtain ⟨applied, applicationGrowth, _, ghost, frame, appliedRead⟩ :=
    calls.right_state gate state injectiveNames reading prefixReadings fieldReadings
  obtain ⟨target, checkingGrowth, retained, template⟩ := calls.right_template_bounded (parameters := parameters) issuedCalls applied
    (by rw [ghost]; exact bounds) (by rw [frame]; exact universes) appliedRead
  exact ⟨target, applicationGrowth.trans checkingGrowth, retained, template⟩

end Kernel.Proof.Inductive
