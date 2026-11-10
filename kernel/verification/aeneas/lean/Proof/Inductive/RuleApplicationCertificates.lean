import Proof.Inductive.PreActivationCertificates

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- An actual full inference and its returned type read-back retain their checking
snapshot. Only the inference is transported to the consuming world and frame. -/
structure SourceInference (W : World) (frame : Ctx) (subject result : U32) where
  source : World
  sourceFrame : Ctx
  terms : term.Terms
  environment : env.Environment
  storage : terms = source.terms
  environment_eq : environment = source.environment
  assignment : U32 → Option ConLeche.Expr
  type : CVal
  expression : ConLeche.Expr
  checked : InferD source sourceFrame .full (.mk id []) subject type
  reading : ExprReads terms environment assignment result expression
  readback : CodeReadback source terms environment assignment sourceFrame type expression
  closed : source.Closed
  extension : WorldExtends source W
  locals : FrameExtends sourceFrame frame

/-- Source inference evidence persists without identifying a read-back with its code. -/
def SourceInference.mono {W W' frame frame' term result}
    (source : SourceInference W frame term result)
    (growth : WorldExtends W W') (locals : FrameExtends frame frame') :
    SourceInference W' frame' term result :=
  { source with
    extension := ⟨fun _ _ h => growth.node _ _ (source.extension.node _ _ h),
      fun _ _ h => growth.level _ _ (source.extension.level _ _ h),
      fun _ _ h => growth.decl _ _ (source.extension.decl _ _ h),
      growth.known.trans source.extension.known, fun n h => (growth.natOp n (source.extension.classIs h)).trans (source.extension.natOp n h),
      fun _ h => growth.authorized _ (source.extension.authorized _ h)⟩
    locals := ⟨locals.params.trans source.locals.params,
      fun _ _ h => locals.locals _ _ (source.locals.locals _ _ h)⟩ }

theorem SourceInference.inference {W frame term result}
    (source : SourceInference W frame term result) :
    InferD W frame .full (.mk id []) term source.type :=
  source.extension.derives source.closed (source.checked.locals_mono source.locals)

/-- The exact successful computation-rule checks: both full application inferences,
their source type read-backs, and the evaluations and positive comparison of those
read-back terms. This evidence asserts no unexecuted evaluation of the RHS. -/
structure RuleApplicationEvidence (W : World) (frame : Ctx)
    (left right expected actual : U32) where
  leftInference : SourceInference W frame left expected
  rightInference : SourceInference W frame right actual
  actualType : CVal
  expectedType : CVal
  actualEvaluated : EvalD W frame (.mk id []) actual actualType
  expectedEvaluated : EvalD W frame (.mk id []) expected expectedType
  agreement : ConvD W frame actualType expectedType ∨ ConvD W frame expectedType actualType

private def sourceInference {names checker term result assignment type expression}
    (state : ConstructorState names checker)
    (checked : InferD state.world state.frame .full (.mk id []) term type)
    (reading : ExprReads checker.en.t checker.en.env assignment result expression)
    (readback : CodeReadback state.world checker.en.t checker.en.env assignment state.frame type expression) :
    SourceInference state.world state.frame term result :=
  ⟨state.world, state.frame, checker.en.t, checker.en.env,
    state.invariant.world.storage, state.invariant.world.environment, assignment, type, expression,
    checked, reading, readback, inv_closed state.invariant,
    (TermsWorldExtends.refl _ checker.en.t checker.en.env).toWorldExtends, .refl _⟩

/-- Both actual full inferences compose with RHS application construction and the
accepted comparison. All derivations share the final world and frame; their exact
checking sources remain available for interpreting the type read-backs. -/
theorem RuleCheckCalls.application_evidence
    {application before rule after names leftExpression rhsExpression leading fields}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (calls : RuleCheckCalls application before rule after)
    (state : ConstructorState names {en := {calls.fieldChecker.en with t := calls.lhsTerms}})
    (injectiveNames : Levels.NamesInjective calls.fieldChecker.en.env.name_keys)
    (leftRead : ExprReads calls.lhsTerms calls.fieldChecker.en.env (localTypes state.context) calls.lhs leftExpression)
    (rhsRead : ExprReads calls.lhsTerms calls.fieldChecker.en.env (localTypes state.context) rule.rhs rhsExpression)
    (leadingRead : List.Forall₂ (ExprReads calls.lhsTerms calls.fieldChecker.en.env (localTypes state.context))
      application.prefix.val leading)
    (fieldsRead : List.Forall₂ (ExprReads calls.lhsTerms calls.fieldChecker.en.env (localTypes state.context))
      calls.fields.val fields) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      Nonempty (RuleApplicationEvidence target.world target.frame
        calls.lhs calls.appliedTerm calls.expected calls.actual) ∧
      FullCheckTemplate target.world target.frame.params rule.rhs := by
  obtain ⟨left, leftGrowth, leftContext, leftType, leftExpr, leftChecked, expectedRead, expectedBack⟩ :=
    constructorState_post state
      (checker_infer_spec core readback calls.leftInference state.invariant (inv_closed state.invariant)
        state.ambient state.store.terms state.telescope state.invariant.store.rootEnv (by trivial)
        (checker_input_scoping_of_inv state.invariant state.telescope leftRead))
  let leftSource := sourceInference left leftChecked expectedRead expectedBack
  have leftEnvironment : calls.start.en.env = calls.fieldChecker.en.env := leftGrowth.environment
  obtain ⟨applied, applicationGrowth, applicationContext, _, _, appliedRead⟩ :=
    calls.right_state gate left (by simpa only [leftEnvironment] using injectiveNames)
      (leftGrowth.expr rhsRead)
      (leadingRead.imp (fun _ _ reading => leftGrowth.expr reading))
      (fieldsRead.imp (fun _ _ reading => leftGrowth.expr reading))
  obtain ⟨inferred, inferenceGrowth, inferredContext, rightType, rightExpr, rightChecked, actualRead, actualBack⟩ :=
    constructorState_post applied
      (checker_infer_spec core readback calls.rightInference applied.invariant (inv_closed applied.invariant)
        applied.ambient applied.store.terms applied.telescope applied.invariant.store.rootEnv (by trivial)
        (checker_input_scoping_of_inv applied.invariant applied.telescope appliedRead))
  let rightSource := sourceInference inferred rightChecked actualRead actualBack
  have expectedRead' : ExprReads calls.inferred.en.t calls.inferred.en.env (localTypes inferred.context)
      calls.expected leftExpr := by
    have original : ExprReads calls.start.en.t calls.start.en.env (localTypes left.context)
        calls.expected leftExpr := by simpa only [leftContext] using expectedRead
    exact inferenceGrowth.expr (applicationGrowth.expr original)
  have actualRead' : ExprReads calls.inferred.en.t calls.inferred.en.env (localTypes inferred.context)
      calls.actual rightExpr := by simpa only [inferredContext] using actualRead
  obtain ⟨target, comparisonGrowth, _, compared⟩ := constructorState_post inferred
    (checker_defeq_terms_spec core calls.comparison inferred.invariant (inv_closed inferred.invariant)
      inferred.store.terms inferred.invariant.store.rootEnv (by trivial)
      (checker_input_scoping_of_inv inferred.invariant inferred.telescope actualRead')
      (checker_input_scoping_of_inv inferred.invariant inferred.telescope expectedRead'))
  obtain ⟨actualValue, expectedValue, actualEval, expectedEval, comparison⟩ := compared rfl
  let leftSource := ((leftSource.mono applicationGrowth.world.toWorldExtends applicationGrowth.frame).mono
    inferenceGrowth.world.toWorldExtends inferenceGrowth.frame).mono
      comparisonGrowth.world.toWorldExtends comparisonGrowth.frame
  let rightSource := rightSource.mono comparisonGrowth.world.toWorldExtends comparisonGrowth.frame
  have applications := (((calls.rightApplications applied.store.terms.nodes).mono
    (arenaExtends_of_prefix (inferenceGrowth.nodes.trans comparisonGrowth.nodes))).in_world target.invariant)
  exact ⟨target, ((leftGrowth.trans applicationGrowth).trans inferenceGrowth).trans comparisonGrowth,
    ⟨⟨leftSource, rightSource, actualValue, expectedValue, actualEval, expectedEval, comparison⟩⟩,
    FullCheckTemplate.of_applied applications rfl rightSource.inference⟩

end Kernel.Proof.Inductive
