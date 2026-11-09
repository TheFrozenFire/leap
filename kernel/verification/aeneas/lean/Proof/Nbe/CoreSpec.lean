import Proof.Nbe.ReductionFootprints
import Proof.Nbe.ConversionFootprints
import Proof.Nbe.UniverseSyntaxBT
import Proof.Nbe.AbsentArgumentsBC
import Proof.Nbe.CoreFootprints
import Proof.Nbe.DomainFootprintBE
import Proof.Nbe.AppFootprintBE
import Proof.Nbe.AppLoopFootprintBE
import Proof.Nbe.ApplyBE
import Proof.Nbe.ApplyFootprintBE
import Proof.Nbe.Bodies
import Proof.Nbe.CheckArgumentBT
import Proof.Nbe.UnorderedCacheReplayBC
import Proof.Nbe.ConstantPrimitiveBE
import Proof.Nbe.ConstLevelsPrimitiveBE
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
import Proof.Nbe.ProjectionHeadValueBT
import Proof.Nbe.KeyEnvironmentPrimitiveBE
import Proof.Nbe.KeyEnvPrefixBE
import Proof.Nbe.CoreApplications
import Proof.Nbe.CoreOrder
import Proof.Nbe.DeclaredSignature
import Proof.Nbe.StructuralNames
import Proof.Nbe.Delta
import Proof.Nbe.ElimsBE
import Proof.Nbe.ElimsFootprintBE
import Proof.Nbe.ElimsLoopFootprintBE
import Proof.Nbe.Eta
import Proof.Nbe.EtaClosure
import Proof.Nbe.EtaFields
import Proof.Nbe.Evaluation
import Proof.Nbe.FootprintBE
import Proof.Nbe.ImportLevelPrimitiveBE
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
import Proof.Nbe.LiteralPrimitiveBE
import Proof.Nbe.LocalFootprintBE
import Proof.Nbe.NamedPrimitiveBE
import Proof.Nbe.NeutralPrimitiveBE
import Proof.Nbe.NatConstructorBC
import Proof.Nbe.NatPredecessorBC
import Proof.Nbe.NatPrimitiveBE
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
import Proof.Nbe.SameClosureBC
import Proof.Nbe.ShiftRightBR
import Proof.Nbe.Signature
import Proof.Nbe.SpineDispatch
import Proof.Nbe.SpinePairs
import Proof.Nbe.StepDispatch
import Proof.Nbe.StringConstructorBE
import Proof.Nbe.StringConstructorFootprintBE
import Proof.Nbe.StringIteratorBE
import Proof.Nbe.StringListBE
import Proof.Nbe.StringListFootprintBE
import Proof.Nbe.StringLoopBE
import Proof.Nbe.StringLoopFootprintBE
import Proof.Nbe.StructureEta
import Proof.Nbe.SubstLevelPrimitiveBE
import Proof.Nbe.SubstListPrimitiveBE
import Proof.Nbe.SubstRootPrimitiveBR
import Proof.Nbe.TelescopeClosure
import Proof.Nbe.TelescopeSignature
import Proof.Nbe.TypingBodies
import Proof.Nbe.TypingCheckedBT
import Proof.Nbe.TypingConstBT
import Proof.Nbe.TypingSpineBT
import Proof.Nbe.TypingSpineLoopBT
import Proof.Nbe.TypingStringBT
import Proof.Nbe.Unit
import Proof.Nbe.LeadingArgsBR
import Proof.Nbe.DefinitionSyntaxBR
import Proof.Nbe.RuleSyntaxBR
import Proof.Inductive.ConstructorFieldBounds

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint Lean.Order

namespace Kernel.Proof.Nbe

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 10000000

/-- Empty-universe typing uses the general named-constant interner. -/
theorem namedEmpty_of_namedBT {W names} (h : NeedsBE.NamedSpec W names) :
    NamedEmptyBT W names := by
  intro self n levels v en G Δ hc hempty hi hname
  obtain ⟨G', Δ', hg, hf, hi', hx, hq⟩ := h self n levels v en hc G Δ [] hi hname
    (by rw [hempty]; exact .nil)
  refine ⟨G', Δ', hg, hf, hi', hx, fun r hr => ?_⟩
  obtain ⟨a, ha, hs, ho, hn⟩ := hq r hr
  exact ⟨a, ha, fun k _ => hs k, by rw [ho]; exact .refl _, fun _ _ _ _ _ => hn⟩

/-- Native empty-universe construction uses the general named interner. -/
theorem NeedsBR.namedEmpty_of_named {W names} (h : NeedsBE.NamedSpec W names) :
    NeedsBR.NamedEmptySpec W names := by
  intro self n out hc G Δ hi hname
  exact namedEmpty_of_namedBT h self n _ out.1 out.2 G Δ hc rfl hi hname

/-- Native numeral allocation uses the general numeral interner. -/
theorem NeedsBR.nat_of_nat {W names} (h : NeedsBE.NatSpec W names) :
    NeedsBR.NatSpec W names := by
  intro self n out hc G Δ hi
  obtain ⟨G', Δ', hg, hf, hi', hx, hq⟩ := h self n out.1 out.2 hc G Δ hi
  refine ⟨G', Δ', hg, hf, hi', hx, fun r hr => ?_⟩
  obtain ⟨ha, ho⟩ := hq r hr
  exact ⟨.nat n.val, ha, fun _ _ => trivial, by rw [ho]; exact .refl _, fun _ _ _ _ _ => rfl⟩

/-- Reduction's constant construction uses evaluation's class-fitting interner. -/
theorem NeedsBR.constant_of_constant {W names} (h : NeedsBE.ConstantSpec W names) :
    NeedsBR.ConstantSpec W names := by
  intro self n levels out hc G Δ us hi hname hlevels
  obtain ⟨⟨G', Δ', hg, hf, hi', hx, hq⟩, _⟩ := h self n levels out.1 out.2 hc G Δ us hi hname hlevels
  refine ⟨G', Δ', hg, hf, hi', hx, fun r hr => ?_⟩
  obtain ⟨c, hc, ha, ho⟩ := hq r hr
  exact ⟨.neutral (.const n us c) [], ha, fun _ _ => by simp [CVal.Below, CHead.Below, CElim.BelowAll],
    by rw [ho]; exact .refl _, fun _ _ _ _ _ => ⟨c, hc, rfl⟩⟩

/-- Typing's neutral extension uses evaluation's interning specification. -/
theorem neutralApp_of_neutralAppBT {W names} (h : NeedsBE.NeutralAppSpec W names) :
    NeutralAppBT W names := by
  intro self c e v en G Δ ch done ce o hc hi hval helim hco he ho
  exact h self c e v en hc G Δ ch done ce o hi hval helim ho hco
    (fun a h => by subst e; exact he)

/-- Typing's environment normalization uses evaluation's agreement certificate. -/
theorem keyEnv_of_keyEnvBT {W names} (h : NeedsBE.KeyEnvSpec W names) :
    KeyEnvBT W names := by
  intro self env e out G Δ σ hc hi he hb hu
  obtain ⟨G', Δ', hg, hf, hi', hx, hq⟩ := h self env e out hc G Δ σ hi he hb hu
  refine ⟨G', Δ', hg, hf, hi', hx, fun key hr => ?_⟩
  obtain ⟨τ, hτ, hbτ, hoτ, ha⟩ := hq key hr
  exact ⟨τ, hτ, hbτ, hoτ, ha.symm⟩

/-- Typing's string-literal interner follows from literal evaluation at its frozen node. -/
theorem stringLiteral_of_literalBT {W names} (h : NeedsBE.LiteralSpec W names) :
    StringLiteralBT W names := by
  intro self e s v en G Δ hc hi hn
  obtain ⟨⟨G', Δ', hg, hf, hi', hx, hq⟩, _⟩ := h self e v en hc G Δ hi (.inr ⟨s, hn⟩)
  refine ⟨G', Δ', hg, hf, hi', hx, fun r hr => ?_⟩
  obtain ⟨a, ha, hs, ho, hev⟩ := hq r hr
  have heval := hev (.mk id []) Δ' hi'.current trivial
  have heq : a = .str e := by cases heval <;> simp_all
  exact ⟨a, ha, fun k _ => hs k, by rw [ho]; exact .refl _, fun _ _ _ _ _ => heq⟩

/-- External primitive, syntax, reader and universe specifications used by the evaluator. -/
structure CoreObligations (names : verified_arena.Arena env.NameKey) : Prop where
  /-- A projected string expansion retains universe support after its actual weak-head reduction.
  No class requirement is imposed on the known `String.ofList` name. -/
  btStringExposureUniverse : ∀ W, (∃ G Δ en, Inv W G Δ names en) → StringExposureUniverse W
  /-- Query-oriented conversion is required where Rust may replay an unordered
  cache entry. The planned resolution is to migrate `appFullUses`,
  `appFullAvoids`, `letFull` and `SpineArgBT` to either-orientation conversion. -/
  bcOrientedCacheReplay : ∀ W, NeedsBC.OrientedCacheReplaySpec W names
  /-- Constant projection prefixes require the materialized head to retain the stored class.
  An uncached opaque head can re-materialize with a constructor tag after declaration extension;
  exact class transport through projection must be replaced by a justified semantic transport. -/
  btProjectionConstantHeadValue : ∀ W, ProjectionConstantHeadValueBT W names

/-- Every represented evaluator world inherits the installed constructor field bounds. -/
theorem constructorFieldsBound_of_inv (W : World) (names : verified_arena.Arena env.NameKey)
    (represented : ∃ G Δ en, Inv W G Δ names en) : NeedsBR.ConstructorFieldsBound W := by
  obtain ⟨G, Δ, en, inv⟩ := represented
  exact inv.world.constructorFieldsBound inv.world.constructorFields

private theorem coreSpec_of_no_inv {W names fs}
    (none : ¬ ∃ G Δ en, Inv W G Δ names en) : CoreSpec W names fs := by
  unfold CoreSpec
  repeat' first
    | exact False.elim (none ⟨_, _, _, by assumption⟩)
    | apply And.intro
    | intro

/-- Every evaluator body satisfies its contract under the simultaneous recursive contracts. -/
theorem core_body_cases (names : verified_arena.Arena env.NameKey) (h : CoreObligations names)
    (fs : Proof.Core.Functions) (W : World) (ih : CoreSpec W names fs)
    (typing : TypingFootprints W names fs) (reduction : ReductionFootprints W names fs) : CoreSpec W names (Proof.Core.body fs) := by
  classical
  by_cases valid : ∃ G Δ en, Inv W G Δ names en
  case neg => exact coreSpec_of_no_inv valid
  have hwhnf := reduction.whnfFootprint
  have hchecked := typing.checked
  exact ⟨
    under01Boolcongruent_stepclosure_body W names fs ih,
    congruent_step_closure_body W names fs ih,
    instantiate_body W names fs ih,
    infer_body W names fs ih typing.inferClosure (importLevel_of_invBT W names) (substLevel_of_invBT W names) (namedEmpty_of_namedBT (NeedsBE.named_spec W names)) (stringLiteral_of_literalBT (NeedsBE.literal_of_nat (NeedsBE.nat_spec W names))) (constLevels_of_invBT W names) (substList_of_invBT W names) (keyEnv_of_keyEnvBT (NeedsBE.keyEnv_spec W names)) (scopeIndependentInfer_of_representedStringExposureBT (h.btStringExposureUniverse W)) (inferAgreement_of_rigidFreeBT W),
    infer_closure_call_once_body W names fs ih,
    infer_compound_body W names fs ih,
    projection_type_body W names fs ih,
    projection_type_loop0_body W names fs ih,
    pi_apply_body W names fs ih,
    ty_pi_body W names fs ih,
    whnf_body W names fs ih reduction.whnfLoop,
    whnf_loop_body W names fs ih,
    step_body W names fs ih reduction.closure,
    step_closure_body W names fs ih (applyElims_of_core ih),
    quot_body W names fs ih (NeedsBR.leadingArgs_spec W names) (applyMany_of_core ih) (applyElims_of_core ih),
    apply_elims_body W names fs ih,
    apply_elims_loop_body W names fs ih,
    project_body W names fs ih (NeedsBE.neutralApp_spec W names),
    string_constructor_body W names fs ih (NeedsBE.named_spec W names),
    apply_body W names fs ih (NeedsBE.nat_spec W names) (NeedsBE.neutralApp_spec W names),
    eval_body W names fs ih,
    eval_leaf_body W names fs ih (NeedsBE.importLevel_spec W names) (NeedsBE.substLevel_spec W names) (NeedsBE.constLevels_spec W names) (NeedsBE.substList_spec W names) (NeedsBE.constant_spec W names) (NeedsBE.literal_of_nat (NeedsBE.nat_spec W names)),
    local_body W names fs ih,
    eval_memo_body W names fs ih (NeedsBE.keyEnv_spec W names) (keyEnvPrefix_of_keyEnv (NeedsBE.keyEnv_spec W names)),
    eval_memo_closure_1_body W names fs ih,
    eval_compound_body W names fs ih,
    eval_let_body W names fs ih,
    eval_let_loop_body W names fs ih,
    eval_app_body W names fs ih,
    eval_app_loop_body W names fs ih,
    eval_lam_args_body W names fs ih,
    eval_lam_args_loop_body W names fs ih,
    eval_memo_closure_body W names fs ih,
    string_list_body W names fs ih (NeedsBE.named_spec W names) (NeedsBE.stringIterator_spec),
    string_list_loop_body W names fs ih (NeedsBE.nat_spec W names),
    checked_type_body W names fs ih typing.checkedClosure,
    checked_type_closure_body W names fs ih,
    string_type_body W names fs ih (namedEmpty_of_namedBT (NeedsBE.named_spec W names)),
    conv_types_body W names fs ih,
    conv_body W names fs ih (NeedsBC.recordComparisons_spec W names),
    conv_loop0_body W names fs ih (NeedsBC.sameClosure_spec W names) (h.bcOrientedCacheReplay W),
    conv_closure_body W names fs ih,
    conv_step_body W names fs ih (NeedsBC.natPredecessor_spec W names),
    conv_cold_body W names fs ih (NeedsBC.natConstructor_spec W names),
    conv_unit_body W names fs ih,
    value_type_body W names fs ih (namedEmpty_of_namedBT (NeedsBE.named_spec W names)) typing.valueClosure,
    type_level_body W names fs ih,
    type_level_closure_call_once_body W names fs ih,
    type_level_closure_closure_call_once_body W names fs ih,
    lam_domain_correct W names fs ih,
    ⟨sort_level_body W names fs ih, sort_level_footprint_body W names fs hwhnf⟩,
    value_type_closure_call_once_body W names fs ih,
    spine_type_body W names fs ih (projectionHeadValue_of_constantBT W names (h.btProjectionConstantHeadValue W)),
    spine_type_loop_body W names fs ih (neutralApp_of_neutralAppBT (NeedsBE.neutralApp_spec W names)),
    ⟨pi_domain_body W names fs ih, pi_domain_footprint_body W names fs ih⟩,
    ⟨ty_value_body W names fs ih, ty_value_footprint_body W names fs ih⟩,
    ⟨head_type_body W names fs ih, head_type_footprint_body W names fs ih.const_type_footprint⟩,
    ⟨const_type_body W names fs ih (NeedsBR.substRoot_spec W names), const_type_footprint_body W names fs ih (NeedsBR.substRoot_spec W names)⟩,
    ⟨checked_head_type_body W names fs ih, checked_head_type_footprint_body W names fs ih.head_type_footprint⟩,
    conv_structure_eta_body W names fs ih,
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
    signature_body W names fs ih (NeedsBC.absentArguments_spec W names),
    declared_signature_body W names fs ih,
    telescope_signature_body W names fs ih,
    telescope_signature_closure_body W names fs ih,
    conv_delta_body W names fs ih,
    conv_spines_body W names fs ih,
    conv_spines_loop1_body W names fs ih,
    probe_spines_body W names fs ih,
    probe_spines_loop1_body W names fs ih,
    congruent_body W names fs ih (NeedsBC.sameClosure_spec W names) (h.bcOrientedCacheReplay W) (NeedsBC.recordCongruence_spec W names),
    congruent_step_body W names fs ih,
    congruent_step_loop_body W names fs ih,
    conv_pis_body W names fs ih,
    conv_pis_closure_body W names fs ih,
    checked_type_closure_closure_2_call_once_body W names fs ih,
    checked_type_closure_closure_1_call_once_body W names fs ih,
    checked_type_closure_closure_call_once_body W names fs ih,
    apply_many_body W names fs ih,
    apply_many_loop_body W names fs ih,
    same_family_instance_body W names fs ih,
    same_family_instance_loop_body W names fs ih,
    major_premise_body W names fs ih,
    major_premise_loop_body W names fs ih,
    iota_body W names fs ih (NeedsBR.leadingArgs_spec W names) (NeedsBC.natConstructor_spec W names) (NeedsBR.substRoot_spec W names) (NeedsBR.ruleSyntax_spec W names) (applyMany_of_core ih) (applyElims_of_core ih),
    structure_eta_body W names fs ih (NeedsBR.constant_of_constant (NeedsBE.constant_spec W names)) (applyMany_of_core ih) (constructorFieldsBound_of_inv W names valid),
    structure_eta_loop_body W names fs ih,
    proof_only_structure_body W names fs ih,
    proof_only_structure_loop_body W names fs ih,
    fields_are_proofs_body W names fs ih,
    fields_are_proofs_closure_body W names fs ih,
    k_constructor_body W names fs ih (NeedsBR.constant_of_constant (NeedsBE.constant_spec W names)) (applyMany_of_core ih),
    unfold_body W names fs ih (applyElims_of_core ih),
    definition_body W names fs ih (NeedsBR.substRoot_spec W names) (NeedsBR.definitionSyntax_spec W names),
    native_arithmetic_body W names fs ih (NeedsBR.nat_of_nat (NeedsBE.nat_spec W names)) (NeedsBR.namedEmpty_of_named (NeedsBE.named_spec W names)) (NeedsBR.shiftRight_spec),
    as_nat_body W names fs ih,
    as_nat_loop_body W names fs ih,
    projection_type_loop0_loop0_body W names fs ih (unusedValue_of_invBT W names),
    infer_compound_closure_1_call_once_body W names fs ih,
    infer_compound_closure_call_once_body W names fs ih,
    infer_compound_loop_body W names fs ih (unusedValue_of_invBT W names),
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
    string_list_loop_footprint_body W names fs ih (NeedsBE.nat_spec W names) hchecked,
    apply_footprint_body W names fs ih (NeedsBE.nat_spec W names) (NeedsBE.neutralApp_spec W names),
    project_footprint_body W names fs ih (NeedsBE.neutralApp_spec W names) hwhnf,
    string_constructor_footprint_body W names fs ih (NeedsBE.named_spec W names),
    string_list_footprint_body W names fs ih (NeedsBE.named_spec W names) (NeedsBE.stringIterator_spec) hchecked,
    lam_domain_footprint_body W names fs ih⟩

private theorem coreSpec_and_footprints (names : verified_arena.Arena env.NameKey)
    (h : CoreObligations names) :
    ∀ W, CoreSpec W names Proof.Core.functions ∧ CoreFootprints W names Proof.Core.functions ∧
      TypingFootprints W names Proof.Core.functions ∧ ReductionFootprints W names Proof.Core.functions ∧
      ConversionFootprints W names Proof.Core.functions := by
  apply Proof.Core.induct (fun fs => ∀ W, CoreSpec W names fs ∧ CoreFootprints W names fs ∧
    TypingFootprints W names fs ∧ ReductionFootprints W names fs ∧ ConversionFootprints W names fs)
  · apply admissible_pi
    intro W
    apply admissible_and
    · exact coreSpec_admissible W names
    · apply admissible_and
      · exact coreFootprints_admissible W names
      · apply admissible_and
        · exact typingFootprints_admissible W names
        · apply admissible_and
          · exact reductionFootprints_admissible W names
          · exact conversionFootprints_admissible W names
  · intro fs all W
    obtain ⟨ih, core, typing, reduction, conversion⟩ := all W
    have next := core_body_cases names h fs W ih typing reduction
    have hwhnf := reduction.whnfFootprint
    exact ⟨next,
      core_footprint_body_cases W names fs ih core (NeedsBR.substRoot_spec W names)
        (NeedsBR.definitionSyntax_spec W names) (NeedsBR.nat_of_nat (NeedsBE.nat_spec W names))
        (NeedsBR.namedEmpty_of_named (NeedsBE.named_spec W names)) NeedsBR.shiftRight_spec hwhnf,
      typing_footprint_body_cases ih typing (fun _ _ _ inv => inv.memoPrefixes)
        (namedEmpty_of_namedBT (NeedsBE.named_spec W names)) (keyEnv_of_keyEnvBT (NeedsBE.keyEnv_spec W names))
        (keyEnvPrefix_of_keyEnv (NeedsBE.keyEnv_spec W names)) (projectionHeadValue_of_constantBT W names (h.btProjectionConstantHeadValue W)) (neutralApp_of_neutralAppBT (NeedsBE.neutralApp_spec W names))
        hwhnf conversion.convTypes,
      reduction_footprint_body_cases ih next reduction core typing conversion.convTypes
        (NeedsBR.constant_of_constant (NeedsBE.constant_spec W names)) (constructorFieldsBound_of_inv W names),
      conversion_footprint_body_cases ih conversion typing hwhnf reduction.stepFootprint⟩

/-- The generated evaluator satisfies all its contracts in every declaration world. -/
theorem coreSpec (W : World) (names : verified_arena.Arena env.NameKey)
    (h : CoreObligations names) : CoreSpec W names Proof.Core.functions :=
  (coreSpec_and_footprints names h W).1

/-- The generated helpers preserve local prefixes in the evaluator's simultaneous induction. -/
theorem coreFootprints (W : World) (names : verified_arena.Arena env.NameKey)
    (h : CoreObligations names) : CoreFootprints W names Proof.Core.functions :=
  (coreSpec_and_footprints names h W).2.1

/-- Weak-head reduction preserves the local prefix of its input, including memo replay. -/
theorem whnfFootprint (W : World) (names : verified_arena.Arena env.NameKey)
    (h : CoreObligations names) : NeedsBE.WhnfFootprintSpec W names Proof.Core.functions :=
  (coreSpec_and_footprints names h W).2.2.2.1.whnfFootprint

/-- Checked type inference preserves the local prefix of its input, including memo replay. -/
theorem checkedTypeFootprint (W : World) (names : verified_arena.Arena env.NameKey)
    (h : CoreObligations names) : NeedsBE.CheckedTypeFootprintSpec W names Proof.Core.functions :=
  (coreSpec_and_footprints names h W).2.2.1.checked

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
