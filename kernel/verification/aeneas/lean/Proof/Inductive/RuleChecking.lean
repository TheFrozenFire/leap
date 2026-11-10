import Proof.Inductive.CheckerCreation
import Proof.Inductive.RuleApplications

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- The exact subject-reduction calls for one accepted rule. The declared constructor is applied to its parameters and fields, the recursor is applied to its prefix, result indices and that constructed major, and the two full inference results are compared. -/
structure RuleCheckCalls (app : inductive.RecursorApp) (before : check.Checker)
    (rule : env.Rule) (after : check.Checker) where
  declaration : env.Decl
  declared : env.Environment.get before.en.env rule.ctor = ok (.Ok declaration)
  parent : U32
  constructorParameters : Usize
  constructorFields : Usize
  kind : declaration.kind = .Constructor parent constructorParameters constructorFields
  instantiatedType : U32
  instantiatedTerms : term.Terms
  parameterChecker : check.Checker
  parameters : alloc.vec.Vec U32
  parameterTail : U32
  fieldChecker : check.Checker
  fieldTail : U32
  resultHead : U32
  resultSpine : small_args.Arguments
  fields : alloc.vec.Vec U32
  resultArguments : Slice U32
  constructorHead : U32
  constructorHeadTerms : term.Terms
  parameterArguments : Slice U32
  parameterTerm : U32
  parameterTerms : term.Terms
  constructorTerm : U32
  constructorTerms : term.Terms
  recursorHead : U32
  recursorTerms : term.Terms
  leftPrefix : U32
  leftPrefixTerms : term.Terms
  indexArguments : Slice U32
  leftIndices : U32
  leftIndexTerms : term.Terms
  lhs : U32
  lhsTerms : term.Terms
  start : check.Checker
  expected : U32
  prefixTerm : U32
  prefixTerms : term.Terms
  appliedTerm : U32
  appliedTerms : term.Terms
  inferred : check.Checker
  actual : U32
  instantiateCall : term.Terms.instantiate_levels before.en.t declaration.ty declaration.params.deref
    app.induct_levels = ok (instantiatedType, instantiatedTerms)
  parameterCall : check.Checker.telescope
    inductive.RecursorApp.check_rule.closure.Insts.CoreOpsFunctionFnMutTupleMut5CheckerUsizeU32ResultOptionU32Error
    {en := {before.en with t := instantiatedTerms}} instantiatedType (app.induct_args, constructorParameters) =
      ok (.Ok (parameters, parameterTail), parameterChecker)
  fieldCall : inductive.whnf_fields parameterChecker parameterTail = ok (.Ok (fields, fieldTail), fieldChecker)
  resultSpineCall : term.Terms.spine fieldChecker.en.t fieldTail = ok (resultHead, resultSpine)
  resultArgumentsCall : small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref resultSpine = ok resultArguments
  constructorHeadCall : term.Terms.constant fieldChecker.en.t declaration.name app.induct_levels =
    ok (constructorHead, constructorHeadTerms)
  parameterSlice : core.slice.index.Slice.index
    (core.slice.index.SliceIndexRangeToUsizeSlice U32) app.induct_args
      {«end» := constructorParameters} = ok parameterArguments
  constructorParametersCall : term.Terms.apps constructorHeadTerms constructorHead parameterArguments =
    ok (parameterTerm, parameterTerms)
  constructorFieldsCall : term.Terms.apps parameterTerms parameterTerm fields.deref =
    ok (constructorTerm, constructorTerms)
  recursorHeadCall : term.Terms.constant constructorTerms app.name app.levels = ok (recursorHead, recursorTerms)
  leftPrefixCall : term.Terms.apps recursorTerms recursorHead app.prefix = ok (leftPrefix, leftPrefixTerms)
  indexSlice : core.slice.index.Slice.index
    (core.slice.index.SliceIndexRangeFromUsizeSlice U32) resultArguments
      {start := constructorParameters} = ok indexArguments
  leftIndicesCall : term.Terms.apps leftPrefixTerms leftPrefix indexArguments = ok (leftIndices, leftIndexTerms)
  leftMajorCall : term.Terms.app leftIndexTerms leftIndices constructorTerm = ok (lhs, lhsTerms)
  leftInference : check.Checker.infer {en := {fieldChecker.en with t := lhsTerms}} lhs true =
    ok (.Ok expected, start)
  rightPrefixCall : term.Terms.apps start.en.t rule.rhs app.prefix = ok (prefixTerm, prefixTerms)
  rightFieldsCall : term.Terms.apps prefixTerms prefixTerm fields.deref = ok (appliedTerm, appliedTerms)
  rightInference : check.Checker.infer {en := {start.en with t := appliedTerms}} appliedTerm true =
    ok (.Ok actual, inferred)
  comparison : check.Checker.defeq inferred actual expected = ok (.Ok true, after)

/-- The retained constructor-building calls identify the exact major premise used on the left. -/
theorem RuleCheckCalls.constructorApplications {app before rule after}
    (calls : RuleCheckCalls app before rule after)
    (storage : Spec.ArenaWF calls.constructorTerms.scope.nodes) :
    StoredApplications calls.constructorTerms calls.constructorHead
      (calls.parameterArguments.val ++ calls.fields.val) calls.constructorTerm := by
  have middleStorage := apps_arena_wf_before calls.constructorFieldsCall storage
  have sourceStorage := apps_arena_wf_before calls.constructorParametersCall middleStorage
  obtain ⟨_, initial⟩ := apps_shape_extend sourceStorage
    (.nil : StoredApplications calls.constructorHeadTerms calls.constructorHead [] calls.constructorHead)
    calls.constructorParametersCall
  simpa only [List.nil_append, alloc.vec.Vec.deref, Slice.from_val] using
    (apps_shape_extend middleStorage initial calls.constructorFieldsCall).2

/-- The retained left-building calls identify the recursor applied to its prefix, result indices and constructed major premise. -/
theorem RuleCheckCalls.leftApplications {app before rule after}
    (calls : RuleCheckCalls app before rule after)
    (storage : Spec.ArenaWF calls.lhsTerms.scope.nodes) :
    StoredApplications calls.lhsTerms calls.recursorHead
      ((app.prefix.val ++ calls.indexArguments.val) ++ [calls.constructorTerm]) calls.lhs := by
  have indexStorage := app_arena_wf_before calls.leftMajorCall storage
  have prefixStorage := apps_arena_wf_before calls.leftIndicesCall indexStorage
  have sourceStorage := apps_arena_wf_before calls.leftPrefixCall prefixStorage
  obtain ⟨_, initial⟩ := apps_shape_extend sourceStorage
    (.nil : StoredApplications calls.recursorTerms calls.recursorHead [] calls.recursorHead)
    calls.leftPrefixCall
  obtain ⟨_, indexed⟩ := apps_shape_extend prefixStorage initial calls.leftIndicesCall
  obtain ⟨growth, applied⟩ := app_shape indexStorage calls.leftMajorCall
  simpa only [List.nil_append] using StoredApplications.snoc (indexed.mono growth) applied

/-- The retained right-building calls identify the original stored RHS applied to its prefix and fields. -/
theorem RuleCheckCalls.rightApplications {app before rule after}
    (calls : RuleCheckCalls app before rule after)
    (storage : Spec.ArenaWF calls.appliedTerms.scope.nodes) :
    StoredApplications calls.appliedTerms rule.rhs (app.prefix.val ++ calls.fields.val) calls.appliedTerm := by
  simpa only [alloc.vec.Vec.deref, Slice.from_val] using rule_apps_shape
    (apps_arena_wf_before calls.rightPrefixCall (apps_arena_wf_before calls.rightFieldsCall storage))
    calls.rightPrefixCall calls.rightFieldsCall

/-- Acceptance retains both constructed applications, both actual full inferences and the positive comparison of their inferred types. -/
theorem check_rule_applications_checked {app before after rule}
    (accepted : inductive.RecursorApp.check_rule app before rule = ok (.Ok (), after)) :
    Nonempty (RuleCheckCalls app before rule after) := by
  unfold inductive.RecursorApp.check_rule at accepted
  obtain ⟨declarationResult, declared, accepted⟩ := bind_eq_ok accepted
  cases declarationResult with
  | Err error => simp at accepted
  | Ok declaration =>
    dsimp! only at accepted
    cases kind : declaration.kind <;> simp only [kind] at accepted
    all_goals try { obtain ⟨_, _, accepted⟩ := bind_eq_ok accepted; simp at accepted }
    case Constructor parent params count =>
      split at accepted
      · obtain ⟨_, _, accepted⟩ := bind_eq_ok accepted; simp at accepted
      · split at accepted
        · obtain ⟨_, _, accepted⟩ := bind_eq_ok accepted; simp at accepted
        · obtain ⟨⟨instantiatedType, instantiatedTerms⟩, instantiateCall, accepted⟩ := bind_eq_ok accepted
          obtain ⟨⟨parameterResult, parameterChecker⟩, parameterCall, accepted⟩ := bind_eq_ok accepted
          cases parameterResult with
          | Err error => simp at accepted
          | Ok parameterPair =>
            rcases parameterPair with ⟨parameters, tail⟩
            dsimp! only at accepted
            split at accepted
            · obtain ⟨_, _, accepted⟩ := bind_eq_ok accepted; simp at accepted
            · obtain ⟨⟨fieldResult, fieldChecker⟩, fieldCall, accepted⟩ := bind_eq_ok accepted
              cases fieldResult with
              | Err error => simp at accepted
              | Ok fieldPair =>
                rcases fieldPair with ⟨fields, result⟩
                dsimp! only at accepted
                obtain ⟨⟨resultHead, resultSpine⟩, resultSpineCall, accepted⟩ := bind_eq_ok accepted
                obtain ⟨resultArguments, resultArgumentsCall, accepted⟩ := bind_eq_ok accepted
                split at accepted
                · obtain ⟨_, _, accepted⟩ := bind_eq_ok accepted; simp at accepted
                · obtain ⟨⟨constructorHead, constructorHeadTerms⟩, constructorHeadCall, accepted⟩ := bind_eq_ok accepted
                  obtain ⟨parameterArguments, parameterSlice, accepted⟩ := bind_eq_ok accepted
                  obtain ⟨⟨parameterTerm, parameterTerms⟩, constructorParametersCall, accepted⟩ := bind_eq_ok accepted
                  obtain ⟨⟨constructorTerm, constructorTerms⟩, constructorFieldsCall, accepted⟩ := bind_eq_ok accepted
                  obtain ⟨⟨recursorHead, recursorTerms⟩, recursorHeadCall, accepted⟩ := bind_eq_ok accepted
                  obtain ⟨⟨leftPrefix, leftPrefixTerms⟩, leftPrefixCall, accepted⟩ := bind_eq_ok accepted
                  obtain ⟨indexArguments, indexSlice, accepted⟩ := bind_eq_ok accepted
                  obtain ⟨⟨leftIndices, leftIndexTerms⟩, leftIndicesCall, accepted⟩ := bind_eq_ok accepted
                  obtain ⟨⟨lhs, lhsTerms⟩, leftMajorCall, accepted⟩ := bind_eq_ok accepted
                  obtain ⟨⟨expectedResult, expectedChecker⟩, leftInference, accepted⟩ := bind_eq_ok accepted
                  cases expectedResult with
                  | Err error => simp at accepted
                  | Ok expected =>
                    obtain ⟨⟨prefixTerm, prefixTerms⟩, prefixCall, accepted⟩ := bind_eq_ok accepted
                    obtain ⟨⟨appliedTerm, appliedTerms⟩, appliedCall, accepted⟩ := bind_eq_ok accepted
                    obtain ⟨⟨actualResult, inferred⟩, inference, accepted⟩ := bind_eq_ok accepted
                    cases actualResult with
                    | Err error => simp at accepted
                    | Ok actual =>
                      obtain ⟨⟨comparisonResult, compared⟩, comparison, accepted⟩ := bind_eq_ok accepted
                      cases comparisonResult with
                      | Err error => simp at accepted
                      | Ok equal =>
                        cases equal with
                        | false => obtain ⟨_, _, accepted⟩ := bind_eq_ok accepted; simp at accepted
                        | true =>
                          cases Result.ok_injective accepted
                          exact ⟨{
                            declaration := declaration, declared := declared,
                            parent := parent, constructorParameters := params, constructorFields := count, kind := kind,
                            instantiatedType := instantiatedType, instantiatedTerms := instantiatedTerms,
                            parameterChecker := parameterChecker, parameters := parameters, parameterTail := tail,
                            fieldChecker := fieldChecker, fieldTail := result, fields := fields,
                            resultHead := resultHead, resultSpine := resultSpine, resultArguments := resultArguments,
                            instantiateCall := instantiateCall, parameterCall := parameterCall, fieldCall := fieldCall,
                            resultSpineCall := resultSpineCall, resultArgumentsCall := resultArgumentsCall,
                            constructorHead := constructorHead, constructorHeadTerms := constructorHeadTerms,
                            parameterArguments := parameterArguments, parameterTerm := parameterTerm, parameterTerms := parameterTerms,
                            constructorTerm := constructorTerm, constructorTerms := constructorTerms,
                            recursorHead := recursorHead, recursorTerms := recursorTerms,
                            leftPrefix := leftPrefix, leftPrefixTerms := leftPrefixTerms,
                            indexArguments := indexArguments, leftIndices := leftIndices, leftIndexTerms := leftIndexTerms,
                            lhs := lhs, lhsTerms := lhsTerms, start := expectedChecker, expected := expected,
                            prefixTerm := prefixTerm, prefixTerms := prefixTerms, appliedTerm := appliedTerm, appliedTerms := appliedTerms,
                            inferred := inferred, actual := actual,
                            constructorHeadCall := constructorHeadCall, parameterSlice := parameterSlice,
                            constructorParametersCall := constructorParametersCall, constructorFieldsCall := constructorFieldsCall,
                            recursorHeadCall := recursorHeadCall, leftPrefixCall := leftPrefixCall, indexSlice := indexSlice,
                            leftIndicesCall := leftIndicesCall, leftMajorCall := leftMajorCall, leftInference := leftInference,
                            rightPrefixCall := prefixCall, rightFieldsCall := appliedCall,
                            rightInference := inference, comparison := comparison }⟩

end Kernel.Proof.Inductive
