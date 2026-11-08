import Proof.Nbe.AppFootprintBE
import Proof.Nbe.AppLoopFootprintBE
import Proof.Nbe.ApplyBE
import Proof.Nbe.ApplyFootprintBE
import Proof.Nbe.Bodies
import Proof.Nbe.CheckArgumentBT
import Proof.Nbe.Cold
import Proof.Nbe.CompoundFootprintBE
import Proof.Nbe.Congruent
import Proof.Nbe.CongruentBinder
import Proof.Nbe.CongruentClosure
import Proof.Nbe.CongruentSpines
import Proof.Nbe.CongruentStep
import Proof.Nbe.Conv
import Proof.Nbe.ConvClosure
import Proof.Nbe.ConvLoop
import Proof.Nbe.Conversion
import Proof.Nbe.CoreApplications
import Proof.Nbe.CoreOrder
import Proof.Nbe.DeclaredSignature
import Proof.Nbe.Delta
import Proof.Nbe.ElimsBE
import Proof.Nbe.ElimsFootprintBE
import Proof.Nbe.ElimsLoopFootprintBE
import Proof.Nbe.Eta
import Proof.Nbe.EtaClosure
import Proof.Nbe.EtaFields
import Proof.Nbe.Evaluation
import Proof.Nbe.FootprintBE
import Proof.Nbe.InferBT
import Proof.Nbe.InferCompoundBT
import Proof.Nbe.InferLoopBT
import Proof.Nbe.LamArgsFootprintBE
import Proof.Nbe.LamArgsLoopFootprintBE
import Proof.Nbe.LambdaClosure
import Proof.Nbe.Lambdas
import Proof.Nbe.LeafBE
import Proof.Nbe.LetFootprintBE
import Proof.Nbe.LetLoopFootprintBE
import Proof.Nbe.LocalFootprintBE
import Proof.Nbe.ManyBE
import Proof.Nbe.ManyFootprintBE
import Proof.Nbe.ManyLoopFootprintBE
import Proof.Nbe.MemoClosure1FootprintBE
import Proof.Nbe.MemoClosureFootprintBE
import Proof.Nbe.MemoFootprintBE
import Proof.Nbe.PiClosure
import Proof.Nbe.Pis
import Proof.Nbe.ProbeDispatch
import Proof.Nbe.ProbePairs
import Proof.Nbe.ProjectBE
import Proof.Nbe.ProjectFootprintBE
import Proof.Nbe.ProjectionFieldsBT
import Proof.Nbe.ProjectionParamsBT
import Proof.Nbe.ProjectionTypeBT
import Proof.Nbe.ProofIrrelevance
import Proof.Nbe.QuoteBodies
import Proof.Nbe.Reduction
import Proof.Nbe.ReductionDefinition
import Proof.Nbe.ReductionEta
import Proof.Nbe.ReductionEtaBody
import Proof.Nbe.ReductionFamily
import Proof.Nbe.ReductionFamilyBody
import Proof.Nbe.ReductionFields
import Proof.Nbe.ReductionIotaBody
import Proof.Nbe.ReductionK
import Proof.Nbe.ReductionMajor
import Proof.Nbe.ReductionNat
import Proof.Nbe.ReductionNativeBody
import Proof.Nbe.ReductionProofOnly
import Proof.Nbe.ReductionQuotBody
import Proof.Nbe.ReductionStep
import Proof.Nbe.ReductionStepBody
import Proof.Nbe.ReductionUnfold
import Proof.Nbe.Signature
import Proof.Nbe.SpineDispatch
import Proof.Nbe.SpinePairs
import Proof.Nbe.StepDispatch
import Proof.Nbe.StringConstructorBE
import Proof.Nbe.StringConstructorFootprintBE
import Proof.Nbe.StringListBE
import Proof.Nbe.StringListFootprintBE
import Proof.Nbe.StringLoopBE
import Proof.Nbe.StringLoopFootprintBE
import Proof.Nbe.StructureEta
import Proof.Nbe.TelescopeClosure
import Proof.Nbe.TelescopeSignature
import Proof.Nbe.TypingBodies
import Proof.Nbe.TypingCheckedBT
import Proof.Nbe.TypingConstBT
import Proof.Nbe.TypingSpineBT
import Proof.Nbe.TypingSpineLoopBT
import Proof.Nbe.TypingStringBT
import Proof.Nbe.Unit

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint Lean.Order

namespace Kernel.Proof.Nbe

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 10000000

/-- External primitive, syntax, universe and strengthened recursive specifications used by the evaluator. Recursive specifications here concern only the generated fixed point; the induction transports them to its approximants. -/
structure CoreObligations (names : verified_arena.Arena env.NameKey) : Prop where
  btImportLevel : ∀ W, ImportLevelBT W names
  btSubstLevel : ∀ W, SubstLevelBT W names
  btLevelAllowed : ∀ W, LevelAllowedBT W names
  btUniverseConstructors : ∀ W, UniverseConstructorsBT W names
  btSortValue : ∀ W, SortValueBT W names
  btNamedEmpty : ∀ W, NamedEmptyBT W names
  btStringLiteral : ∀ W, StringLiteralBT W names
  btConstLevels : ∀ W, ConstLevelsBT W names
  btSubstList : ∀ W, SubstListBT W names
  btCheckConstant : ∀ W, CheckConstantBT W names
  btKeyEnv : ∀ W, KeyEnvBT W names
  btHasFree : ∀ W, HasFreeBT W names
  btScopeIndependentInfer : ∀ W, ScopeIndependentInferBT W names
  btInferAgreement : ∀ W, InferAgreementBT W
  beTermIndexBelowMax : ∀ W, (∃ G Δ en, Inv W G Δ names en) → NeedsBE.TermIndexBelowMax W
  btPushLamType : ∀ W, PushLamTypeBT W names
  btNeutralArgs : ∀ W, NeutralArgsBT W names
  brLeadingArgs : ∀ W, NeedsBR.LeadingArgsSpec W names
  beNeutralApp : ∀ W, NeedsBE.NeutralAppSpec W names
  beSpineView : ∀ W, NeedsBE.SpineViewSpec W names
  beNamed : ∀ W, NeedsBE.NamedSpec W names
  beNat : ∀ W, NeedsBE.NatSpec W names
  beImportLevel : ∀ W, NeedsBE.ImportLevelSpec W names
  beSubstLevel : ∀ W, NeedsBE.SubstLevelSpec W names
  beSort : ∀ W, NeedsBE.SortSpec W names
  beConstLevels : ∀ W, NeedsBE.ConstLevelsSpec W names
  beSubstList : ∀ W, NeedsBE.SubstListSpec W names
  beConstant : ∀ W, NeedsBE.ConstantSpec W names
  beLiteral : ∀ W, NeedsBE.LiteralSpec W names
  beFreeMetadata : ∀ W, NeedsBE.FreeMetadataSpec W names
  beKeyEnv : ∀ W, NeedsBE.KeyEnvSpec W names
  beKeyEnvPrefix : ∀ W, NeedsBE.KeyEnvPrefixSpec W names
  beStringIterator : NeedsBE.StringIteratorSpec
  btStringList : ∀ W, StringListBT W names Proof.Core.functions
  btConvNamed : ∀ W, ConvNamedBT W names Proof.Core.functions
  bcRecordComparisons : ∀ W, NeedsBC.RecordComparisonsSpec W names
  bcSameClosure : ∀ W, NeedsBC.SameClosureSpec W names
  bcEqualCacheReplay : ∀ W, NeedsBC.EqualCacheReplaySpec W names
  bcSameHeadGeneral : ∀ W, NeedsBC.SameHeadGeneralSpec W names
  bcNatPredecessor : ∀ W, NeedsBC.NatPredecessorSpec W names
  bcNatZero : ∀ W, NeedsBC.NatZeroSpec W names
  bcNatConstructor : ∀ W, NeedsBC.NatConstructorSpec W names
  btNeutralElims : ∀ W, NeutralElimsBT W names
  btHeadValue : ∀ W, HeadValueBT W names
  btNeutralApp : ∀ W, NeutralAppBT W names
  btDeclView : ∀ W, DeclViewBT W names
  btSubstRoot : ∀ W, SubstRootBT W names
  bcNeutralArguments : ∀ W, NeedsBC.NeutralArgumentsSpec W names
  bcAbsentArguments : ∀ W, NeedsBC.AbsentArgumentsSpec W names
  bcRecordCongruence : ∀ W, NeedsBC.RecordCongruenceSpec W names
  bcSameHead : ∀ W, NeedsBC.SameHeadSpec W names
  brLevelsEq : ∀ W, NeedsBR.LevelsEqSpec W names
  brNatConstructor : ∀ W, NeedsBR.NatConstructorSpec W names
  brSubstRoot : ∀ W, NeedsBR.SubstRootSpec W names
  brRuleSyntax : ∀ W, NeedsBR.RuleSyntaxSpec W names
  brConstant : ∀ W, NeedsBR.ConstantSpec W names
  brConstructorFieldsBound : ∀ W, (∃ G Δ en, Inv W G Δ names en) → NeedsBR.ConstructorFieldsBound W
  brDefinitionSyntax : ∀ W, NeedsBR.DefinitionSyntaxSpec W names
  brNat : ∀ W, NeedsBR.NatSpec W names
  brNamedEmpty : ∀ W, NeedsBR.NamedEmptySpec W names
  brShiftRight : NeedsBR.ShiftRightSpec
  btPiUsesBinder : ∀ W, PiUsesBinderBT W names
  btUnusedValue : ∀ W, UnusedValueBT W names
  beWhnfFootprint : ∀ W, NeedsBE.WhnfFootprintSpec W names Proof.Core.functions
  beNatFootprint : NeedsBE.NatFootprintSpec
  beCheckedTypeFootprint : ∀ W, NeedsBE.CheckedTypeFootprintSpec W names Proof.Core.functions
  beNeutralAppFootprint : NeedsBE.NeutralAppFootprintSpec
  beNamedFootprint : NeedsBE.NamedFootprintSpec

private theorem whnf_le {fs gs : Proof.Core.Functions} (h : fs ⊑ gs) :
    Proof.Core.whnf fs ⊑ Proof.Core.whnf gs := h.2.2.2.2.2.2.2.2.2.2.1

private theorem checked_type_le {fs gs : Proof.Core.Functions} (h : fs ⊑ gs) :
    Proof.Core.checked_type fs ⊑ Proof.Core.checked_type gs := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem string_list_le {fs gs : Proof.Core.Functions} (h : fs ⊑ gs) :
    Proof.Core.string_list fs ⊑ Proof.Core.string_list gs := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem conv_types_le {fs gs : Proof.Core.Functions} (h : fs ⊑ gs) :
    Proof.Core.conv_types fs ⊑ Proof.Core.conv_types gs := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem coreSpec_of_no_inv {W names fs}
    (none : ¬ ∃ G Δ en, Inv W G Δ names en) : CoreSpec W names fs := by
  unfold CoreSpec
  repeat' first
    | exact False.elim (none ⟨_, _, _, by assumption⟩)
    | apply And.intro
    | intro

/-- Every evaluator body satisfies its contract under the simultaneous recursive contracts. -/
theorem core_body_cases (names : verified_arena.Arena env.NameKey) (h : CoreObligations names)
    (fs : Proof.Core.Functions) (lower : fs ⊑ Proof.Core.functions)
    (W : World) (ih : CoreSpec W names fs) : CoreSpec W names (Proof.Core.body fs) := by
  classical
  by_cases valid : ∃ G Δ en, Inv W G Δ names en
  case neg => exact coreSpec_of_no_inv valid
  have hwhnf : NeedsBE.WhnfFootprintSpec W names fs := by
    intro self v out call
    exact h.beWhnfFootprint W self v out (ok_of_le (whnf_le lower self v) call)
  have hchecked : NeedsBE.CheckedTypeFootprintSpec W names fs := by
    intro self v out call
    exact h.beCheckedTypeFootprint W self v out (ok_of_le (checked_type_le lower self v) call)
  have hstring : StringListBT W names fs := by
    intro self v out call
    exact h.btStringList W self v out (ok_of_le (string_list_le lower self v true) call)
  have hconv : ConvNamedBT W names fs := by
    intro self a b out call
    exact h.btConvNamed W self a b out (ok_of_le (conv_types_le lower self a b) call)
  exact ⟨
    under01Boolcongruent_stepclosure_body W names fs ih,
    congruent_step_closure_body W names fs ih,
    instantiate_body W names fs ih,
    infer_body W names fs ih (h.btImportLevel W) (h.btSubstLevel W) (h.btLevelAllowed W) (h.btUniverseConstructors W) (h.btSortValue W) (h.btNamedEmpty W) (h.btStringLiteral W) (h.btConstLevels W) (h.btSubstList W) (h.btCheckConstant W) (h.btKeyEnv W) (h.btHasFree W) (h.btScopeIndependentInfer W) (h.btInferAgreement W) (h.beTermIndexBelowMax W valid),
    infer_closure_call_once_body W names fs ih,
    infer_compound_body W names fs ih (h.btPushLamType W) (h.btUniverseConstructors W) (h.btSortValue W),
    projection_type_body W names fs ih (h.btNeutralArgs W),
    projection_type_loop0_body W names fs ih,
    pi_apply_body W names fs ih,
    ty_pi_body W names fs ih,
    whnf_body W names fs ih,
    whnf_loop_body W names fs ih,
    step_body W names fs ih,
    step_closure_body W names fs ih (applyElims_of_core ih),
    quot_body W names fs ih (h.brLeadingArgs W) (applyMany_of_core ih) (applyElims_of_core ih),
    apply_elims_body W names fs ih,
    apply_elims_loop_body W names fs ih,
    project_body W names fs ih (h.beNeutralApp W) (h.beSpineView W),
    string_constructor_body W names fs ih (h.beNamed W),
    apply_body W names fs ih (h.beNat W) (h.beNeutralApp W),
    eval_body W names fs ih,
    eval_leaf_body W names fs ih (h.beTermIndexBelowMax W valid) (h.beImportLevel W) (h.beSubstLevel W) (h.beSort W) (h.beConstLevels W) (h.beSubstList W) (h.beConstant W) (h.beLiteral W),
    local_body W names fs ih,
    eval_memo_body W names fs ih (h.beFreeMetadata W) (h.beKeyEnv W) (h.beKeyEnvPrefix W),
    eval_memo_closure_1_body W names fs ih,
    eval_compound_body W names fs ih,
    eval_let_body W names fs ih,
    eval_let_loop_body W names fs ih,
    eval_app_body W names fs ih,
    eval_app_loop_body W names fs ih,
    eval_lam_args_body W names fs ih,
    eval_lam_args_loop_body W names fs ih,
    eval_memo_closure_body W names fs ih,
    string_list_body W names fs ih (h.beNamed W) (h.beStringIterator),
    string_list_loop_body W names fs ih (h.beNat W),
    checked_type_body W names fs ih,
    checked_type_closure_body W names fs ih (h.btUniverseConstructors W) (h.btSortValue W) (h.btPushLamType W) (h.btLevelAllowed W),
    string_type_body W names fs ih (h.btNamedEmpty W) hstring hconv,
    conv_types_body W names fs ih,
    conv_body W names fs ih (h.bcRecordComparisons W),
    conv_loop0_body W names fs ih (h.bcSameClosure W) (h.bcEqualCacheReplay W),
    conv_closure_body W names fs ih,
    conv_step_body W names fs ih (h.bcSameHeadGeneral W) (h.bcNatPredecessor W) (h.bcNatZero W),
    conv_cold_body W names fs ih (h.bcNatConstructor W),
    conv_unit_body W names fs ih,
    value_type_body W names fs ih (h.btUniverseConstructors W) (h.btSortValue W) (h.btPushLamType W) (h.btNamedEmpty W),
    type_level_body W names fs ih,
    type_level_closure_call_once_body W names fs ih (h.btUniverseConstructors W),
    type_level_closure_closure_call_once_body W names fs ih,
    lam_domain_correct W names fs ih,
    sort_level_body W names fs ih,
    value_type_closure_call_once_body W names fs ih,
    spine_type_body W names fs ih (h.btNeutralElims W) (h.btHeadValue W),
    spine_type_loop_body W names fs ih (h.btNeutralApp W),
    pi_domain_body W names fs ih,
    ty_value_body W names fs ih,
    head_type_body W names fs ih,
    const_type_body W names fs ih (h.btDeclView W) (h.btSubstRoot W),
    checked_head_type_body W names fs ih (h.btCheckConstant W),
    conv_structure_eta_body W names fs ih (h.bcNeutralArguments W),
    conv_structure_eta_loop_body W names fs ih,
    conv_lambdas_body W names fs ih,
    conv_lambdas_closure_body W names fs ih,
    body_type_body W names fs ih,
    conv_eta_body W names fs ih,
    conv_eta_closure_body W names fs ih,
    proof_irrelevant_body W names fs ih,
    is_prop_type_body W names fs ih,
    is_prop_type_closure_call_once_body W names fs ih,
    is_prop_type_closure_closure_call_once_body W names fs ih,
    static_proof_body W names fs ih,
    signature_body W names fs ih (h.bcAbsentArguments W),
    declared_signature_body W names fs ih,
    telescope_signature_body W names fs ih,
    telescope_signature_closure_body W names fs ih,
    conv_delta_body W names fs ih (h.bcSameHeadGeneral W),
    conv_spines_body W names fs ih,
    conv_spines_loop1_body W names fs ih,
    probe_spines_body W names fs ih,
    probe_spines_loop1_body W names fs ih,
    congruent_body W names fs ih (h.bcSameClosure W) (h.bcEqualCacheReplay W) (h.bcRecordCongruence W),
    congruent_step_body W names fs ih (h.bcSameHead W),
    congruent_step_loop_body W names fs ih,
    conv_pis_body W names fs ih,
    conv_pis_closure_body W names fs ih,
    checked_type_closure_closure_2_call_once_body W names fs ih,
    checked_type_closure_closure_1_call_once_body W names fs ih,
    checked_type_closure_closure_call_once_body W names fs ih,
    apply_many_body W names fs ih,
    apply_many_loop_body W names fs ih,
    same_family_instance_body W names fs ih (h.brLevelsEq W),
    same_family_instance_loop_body W names fs ih,
    major_premise_body W names fs ih,
    major_premise_loop_body W names fs ih,
    iota_body W names fs ih (h.brLeadingArgs W) (h.brNatConstructor W) (h.brSubstRoot W) (h.brRuleSyntax W) (applyMany_of_core ih) (applyElims_of_core ih),
    structure_eta_body W names fs ih (h.brConstant W) (applyMany_of_core ih) (h.brConstructorFieldsBound W valid),
    structure_eta_loop_body W names fs ih,
    proof_only_structure_body W names fs ih,
    proof_only_structure_loop_body W names fs ih,
    fields_are_proofs_body W names fs ih,
    fields_are_proofs_closure_body W names fs ih,
    k_constructor_body W names fs ih (h.brConstant W) (applyMany_of_core ih),
    unfold_body W names fs ih (applyElims_of_core ih),
    definition_body W names fs ih (h.brSubstRoot W) (h.brDefinitionSyntax W),
    native_arithmetic_body W names fs ih (h.brNat W) (h.brNamedEmpty W) (h.brShiftRight),
    as_nat_body W names fs ih,
    as_nat_loop_body W names fs ih,
    projection_type_loop0_loop0_body W names fs ih (h.btPiUsesBinder W) (h.btUnusedValue W),
    infer_compound_closure_1_call_once_body W names fs ih,
    infer_compound_closure_call_once_body W names fs ih,
    infer_compound_loop_body W names fs ih (h.btPiUsesBinder W) (h.btUnusedValue W),
    check_argument_body W names fs ih,
    eval_let_footprint_body W names fs ih,
    eval_let_loop_footprint_body W names fs ih,
    eval_app_loop_footprint_body W names fs ih,
    eval_lam_args_footprint_body W names fs ih,
    eval_lam_args_loop_footprint_body W names fs ih,
    apply_many_footprint_body W names fs ih,
    apply_many_loop_footprint_body W names fs ih,
    apply_elims_footprint_body W names fs ih,
    apply_elims_loop_footprint_body W names fs ih hwhnf,
    string_list_loop_footprint_body W names fs ih (h.beNat W) (h.beNatFootprint) hchecked,
    apply_footprint_body W names fs ih (h.beNat W) (h.beNeutralApp W) (h.beNatFootprint) (h.beNeutralAppFootprint),
    project_footprint_body W names fs ih (h.beNeutralApp W) (h.beSpineView W) (h.beNeutralAppFootprint) hwhnf,
    string_constructor_footprint_body W names fs ih (h.beNamed W) (h.beNamedFootprint),
    string_list_footprint_body W names fs ih (h.beNamed W) (h.beStringIterator) (h.beNamedFootprint) hchecked⟩

/-- The generated evaluator satisfies all its contracts in every declaration world. -/
theorem coreSpec (W : World) (names : verified_arena.Arena env.NameKey)
    (h : CoreObligations names) : CoreSpec W names Proof.Core.functions := by
  have simultaneous : Proof.Core.functions ⊑ Proof.Core.functions ∧
      ∀ W, CoreSpec W names Proof.Core.functions := by
    apply Proof.Core.induct (fun fs => fs ⊑ Proof.Core.functions ∧ ∀ W, CoreSpec W names fs)
    · apply admissible_and
      · intro c hc ih
        exact csup_le hc ih
      · apply admissible_pi
        intro W
        exact coreSpec_admissible W names
    · intro fs ih
      refine ⟨?_, fun W => core_body_cases names h fs ih.1 W (ih.2 W)⟩
      rw [Proof.Core.functions_eq_body]
      exact Proof.Core.body_monotone _ _ ih.1
  exact simultaneous.2 W

/-- Read-back for the generated evaluator and quotation blocks uses only the external obligations. -/
theorem quoteCore_of_obligations (W : World) (names : verified_arena.Arena env.NameKey)
    (h : CoreObligations names) : QuoteCore W names :=
  quoteCore W names (fun W => coreSpec W names h)

/-- The generated quotation block's simultaneous contracts, with evaluator contracts discharged. -/
theorem quoteSpec_of_obligations (W : World) (names : verified_arena.Arena env.NameKey)
    (h : CoreObligations names) : QuoteSpec W names Proof.Quote.functions :=
  quote_functions_spec names (fun W => coreSpec W names h) W

/-- Successful installer read-back follows from the generated evaluator and quotation proofs. -/
theorem readback_of_obligations (names : verified_arena.Arena env.NameKey)
    (h : CoreObligations names) : Inductive.Needs.Readback names :=
  Inductive.Needs.readback (fun W => quoteCore_of_obligations W names h)

end Kernel.Proof.Nbe
