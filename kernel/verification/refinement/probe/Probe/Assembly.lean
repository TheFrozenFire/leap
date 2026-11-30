import Probe.Contracts

/-!
# Top-Level Assembly of the Step-One Evaluator Slice

Composes the 53-component mutual contract (`StepOneContract`) and the 18 outside-mutual checker
specifications into:
1. `eval_mutual_sound`: applies `eval_mutual_induct` with `admissible_StepOneContract` to obtain
   `StepOneContract W Kernel.nbe.reduction.Engine.scoped_whnf.mutual` from the 53 step obligations,
   and projects concrete specifications for the extracted `Kernel.nbe.Engine.*` definitions.
2. `SliceStore.transport`: transports `SliceStore` across any monotone world step
   `WorldCompat W₁ W₂` (alongside `StoreInv.transport`).
3. Discharge of all syntactic step-one input guards (`StepOneEvalExpr`, `StepOneInferExpr`,
   `¬ HasFree`, `¬ LooseIn`, `NoFutureRefs`) for the five concrete payloads (`P`, `idProp`, `D`,
   `GoodTranscript`, `BadTranscript`).
4. `stepOne_threeRow_assembly`: chains `check.check_declaration` across `P`, `idProp`, and `D` on
   a single threaded `Store` and `Terms`, carrying `StoreInv` and `SliceStore` across worlds via
   `StoreInv.transport` / `SliceStore.transport` and producing the `StepDecl` `TypedRead` and
   typing conclusions at each declaring predecessor via `CheckDeclPost.toStepDeclReads`.
5. `goodTranscript_assembly` and `badTranscript_assembly` (including `badTranscript_ok_imply_sort0_in_sort0`):
   discharges the positive and negative `M1Witnesses` (`D : Type := Prop` and `D : Prop := Prop`),
   preserving `TermsPrefixStable`, `StoreExtends`, `StoreInv`, and `SliceStore` on `Err`.
-/

open Aeneas Aeneas.Std Metalean Leap.EndStatement Leap.Refinement.Levels Leap.Refinement.Terms
open Probe.Mutual

namespace Probe

/-! ### 1. Mutual Fixed-Point Induction Assembly (`eval_mutual_induct`) -/

/-- The 53 step obligations for `StepOneContract W` under `stepFn_all`. -/
structure StepOneSteps (W : EvalWorld) : Prop where
  eval : ∀ x, StepOneContract W x → EvalSpec W (step_eval x)
  eval_leaf : ∀ x, StepOneContract W x → EvalLeafSpec W (step_eval_leaf x)
  eval_memo : ∀ x, StepOneContract W x → EvalMemoSpec W (step_eval_memo x)
  eval_memo_c2 : ∀ x, StepOneContract W x → EvalMemoC2Spec W (step_eval_memo_c2 x)
  eval_compound : ∀ x, StepOneContract W x → EvalCompoundSpec W (step_eval_compound x)
  whnf : ∀ x, StepOneContract W x → WhnfSpec W (step_whnf x)
  whnf_walk : ∀ x, StepOneContract W x → WhnfWalkSpec W (step_whnf_walk x)
  whnf_walk_loop0 : ∀ x, StepOneContract W x → WhnfWalkLoop0Spec W (step_whnf_walk_loop0 x)
  step : ∀ x, StepOneContract W x → StepSpec W (step_step x)
  step_c : ∀ x, StepOneContract W x → StepCSpec W (step_step_c x)
  lam_domain : ∀ x, StepOneContract W x → LamDomainSpec W (step_lam_domain x)
  pi_domain : ∀ x, StepOneContract W x → PiDomainSpec W (step_pi_domain x)
  ty_pi : ∀ x, StepOneContract W x → TyPiSpec W (step_ty_pi x)
  ty_value : ∀ x, StepOneContract W x → TyValueSpec W (step_ty_value x)
  pi_apply : ∀ x, StepOneContract W x → PiApplySpec W (step_pi_apply x)
  instantiate : ∀ x, StepOneContract W x → InstantiateSpec W (step_instantiate x)
  const_type : ∀ x, StepOneContract W x → ConstTypeSpec W (step_const_type x)
  value_type : ∀ x, StepOneContract W x → ValueTypeSpec W (step_value_type x)
  head_type : ∀ x, StepOneContract W x → HeadTypeSpec W (step_head_type x)
  source_sort_level : ∀ x, StepOneContract W x → SourceSortLevelSpec W (step_source_sort_level x)
  sort_level : ∀ x, StepOneContract W x → SortLevelSpec W (step_sort_level x)
  value_sort_level : ∀ x, StepOneContract W x → ValueSortLevelSpec W (step_value_sort_level x)
  type_level : ∀ x, StepOneContract W x → TypeLevelSpec W (step_type_level x)
  type_level_c : ∀ x, StepOneContract W x → TypeLevelCSpec W (step_type_level_c x)
  type_level_cc : ∀ x, StepOneContract W x → TypeLevelCCSpec W (step_type_level_cc x)
  is_prop_type : ∀ x, StepOneContract W x → IsPropTypeSpec W (step_is_prop_type x)
  is_prop_type_c : ∀ x, StepOneContract W x → IsPropTypeCSpec W (step_is_prop_type_c x)
  is_prop_type_cc : ∀ x, StepOneContract W x → IsPropTypeCCSpec W (step_is_prop_type_cc x)
  infer : ∀ x, StepOneContract W x → InferSpec W (step_infer x)
  infer_c2 : ∀ x, StepOneContract W x → InferC2Spec W (step_infer_c2 x)
  infer_compound : ∀ x, StepOneContract W x → InferCompoundSpec W (step_infer_compound x)
  infer_compound_loop1 : ∀ x, StepOneContract W x → InferCompoundLoop1Spec W (step_infer_compound_loop1 x)
  infer_compound_c2 : ∀ x, StepOneContract W x → InferCompoundC2Spec W (step_infer_compound_c2 x)
  infer_compound_c4 : ∀ x, StepOneContract W x → InferCompoundC4Spec W (step_infer_compound_c4 x)
  check_argument : ∀ x, StepOneContract W x → CheckArgumentSpec W (step_check_argument x)
  conv_types : ∀ x, StepOneContract W x → ConvTypesSpec W (step_conv_types x)
  conv : ∀ x, StepOneContract W x → ConvSpec W (step_conv x)
  conv_loop0 : ∀ x, StepOneContract W x → ConvLoop0Spec W (step_conv_loop0 x)
  conv_c : ∀ x, StepOneContract W x → ConvCSpec W (step_conv_c x)
  conv_step : ∀ x, StepOneContract W x → ConvStepSpec W (step_conv_step x)
  conv_pis : ∀ x, StepOneContract W x → ConvPisSpec W (step_conv_pis x)
  conv_pis_c : ∀ x, StepOneContract W x → ConvPisCSpec W (step_conv_pis_c x)
  conv_pis_c_loop : ∀ x, StepOneContract W x → ConvPisCLoopSpec W (step_conv_pis_c_loop x)
  conv_spines : ∀ x, StepOneContract W x → ConvSpinesSpec W (step_conv_spines x)
  conv_cold : ∀ x, StepOneContract W x → ConvColdSpec W (step_conv_cold x)
  proof_irrelevant : ∀ x, StepOneContract W x → ProofIrrelevantSpec W (step_proof_irrelevant x)
  static_proof : ∀ x, StepOneContract W x → StaticProofSpec W (step_static_proof x)
  signature : ∀ x, StepOneContract W x → SignatureSpec W (step_signature x)
  declared_signature : ∀ x, StepOneContract W x → DeclaredSignatureSpec W (step_declared_signature x)
  telescope_signature : ∀ x, StepOneContract W x → TelescopeSignatureSpec W (step_telescope_signature x)
  telescope_signature_c : ∀ x, StepOneContract W x → TelescopeSignatureCSpec W (step_telescope_signature_c x)
  conv_structure_eta : ∀ x, StepOneContract W x → ConvStructureEtaSpec W (step_conv_structure_eta x)
  conv_unit : ∀ x, StepOneContract W x → ConvUnitSpec W (step_conv_unit x)

/-- Master fixed-point theorem for the 53-component slice: discharges `StepOneContract W` for the
actual extracted mutual fixpoint from `StepOneSteps W` via `eval_mutual_induct` and
`admissible_StepOneContract`. -/
theorem eval_mutual_sound (W : EvalWorld) (hsteps : StepOneSteps W) :
    StepOneContract W Kernel.nbe.reduction.Engine.scoped_whnf.mutual := by
  apply eval_mutual_induct (StepOneContract W) (admissible_StepOneContract W)
  intro x hx
  exact {
    eval := proj_eval_step_eq x ▸ hsteps.eval x hx
    eval_leaf := proj_eval_leaf_step_eq x ▸ hsteps.eval_leaf x hx
    eval_memo := proj_eval_memo_step_eq x ▸ hsteps.eval_memo x hx
    eval_memo_c2 := proj_eval_memo_c2_step_eq x ▸ hsteps.eval_memo_c2 x hx
    eval_compound := proj_eval_compound_step_eq x ▸ hsteps.eval_compound x hx
    whnf := proj_whnf_step_eq x ▸ hsteps.whnf x hx
    whnf_walk := proj_whnf_walk_step_eq x ▸ hsteps.whnf_walk x hx
    whnf_walk_loop0 := proj_whnf_walk_loop0_step_eq x ▸ hsteps.whnf_walk_loop0 x hx
    step := proj_step_step_eq x ▸ hsteps.step x hx
    step_c := proj_step_c_step_eq x ▸ hsteps.step_c x hx
    lam_domain := proj_lam_domain_step_eq x ▸ hsteps.lam_domain x hx
    pi_domain := proj_pi_domain_step_eq x ▸ hsteps.pi_domain x hx
    ty_pi := proj_ty_pi_step_eq x ▸ hsteps.ty_pi x hx
    ty_value := proj_ty_value_step_eq x ▸ hsteps.ty_value x hx
    pi_apply := proj_pi_apply_step_eq x ▸ hsteps.pi_apply x hx
    instantiate := proj_instantiate_step_eq x ▸ hsteps.instantiate x hx
    const_type := proj_const_type_step_eq x ▸ hsteps.const_type x hx
    value_type := proj_value_type_step_eq x ▸ hsteps.value_type x hx
    head_type := proj_head_type_step_eq x ▸ hsteps.head_type x hx
    source_sort_level := proj_source_sort_level_step_eq x ▸ hsteps.source_sort_level x hx
    sort_level := proj_sort_level_step_eq x ▸ hsteps.sort_level x hx
    value_sort_level := proj_value_sort_level_step_eq x ▸ hsteps.value_sort_level x hx
    type_level := proj_type_level_step_eq x ▸ hsteps.type_level x hx
    type_level_c := proj_type_level_c_step_eq x ▸ hsteps.type_level_c x hx
    type_level_cc := proj_type_level_cc_step_eq x ▸ hsteps.type_level_cc x hx
    is_prop_type := proj_is_prop_type_step_eq x ▸ hsteps.is_prop_type x hx
    is_prop_type_c := proj_is_prop_type_c_step_eq x ▸ hsteps.is_prop_type_c x hx
    is_prop_type_cc := proj_is_prop_type_cc_step_eq x ▸ hsteps.is_prop_type_cc x hx
    infer := proj_infer_step_eq x ▸ hsteps.infer x hx
    infer_c2 := proj_infer_c2_step_eq x ▸ hsteps.infer_c2 x hx
    infer_compound := proj_infer_compound_step_eq x ▸ hsteps.infer_compound x hx
    infer_compound_loop1 := proj_infer_compound_loop1_step_eq x ▸ hsteps.infer_compound_loop1 x hx
    infer_compound_c2 := proj_infer_compound_c2_step_eq x ▸ hsteps.infer_compound_c2 x hx
    infer_compound_c4 := proj_infer_compound_c4_step_eq x ▸ hsteps.infer_compound_c4 x hx
    check_argument := proj_check_argument_step_eq x ▸ hsteps.check_argument x hx
    conv_types := proj_conv_types_step_eq x ▸ hsteps.conv_types x hx
    conv := proj_conv_step_eq x ▸ hsteps.conv x hx
    conv_loop0 := proj_conv_loop0_step_eq x ▸ hsteps.conv_loop0 x hx
    conv_c := proj_conv_c_step_eq x ▸ hsteps.conv_c x hx
    conv_step := proj_conv_step_step_eq x ▸ hsteps.conv_step x hx
    conv_pis := proj_conv_pis_step_eq x ▸ hsteps.conv_pis x hx
    conv_pis_c := proj_conv_pis_c_step_eq x ▸ hsteps.conv_pis_c x hx
    conv_pis_c_loop := proj_conv_pis_c_loop_step_eq x ▸ hsteps.conv_pis_c_loop x hx
    conv_spines := proj_conv_spines_step_eq x ▸ hsteps.conv_spines x hx
    conv_cold := proj_conv_cold_step_eq x ▸ hsteps.conv_cold x hx
    proof_irrelevant := proj_proof_irrelevant_step_eq x ▸ hsteps.proof_irrelevant x hx
    static_proof := proj_static_proof_step_eq x ▸ hsteps.static_proof x hx
    signature := proj_signature_step_eq x ▸ hsteps.signature x hx
    declared_signature := proj_declared_signature_step_eq x ▸ hsteps.declared_signature x hx
    telescope_signature := proj_telescope_signature_step_eq x ▸ hsteps.telescope_signature x hx
    telescope_signature_c := proj_telescope_signature_c_step_eq x ▸ hsteps.telescope_signature_c x hx
    conv_structure_eta := proj_conv_structure_eta_step_eq x ▸ hsteps.conv_structure_eta x hx
    conv_unit := proj_conv_unit_step_eq x ▸ hsteps.conv_unit x hx
  }

/-- Extracted concrete entry-point projections from `eval_mutual_sound`. -/
theorem eval_sound (W : EvalWorld) (h : StepOneSteps W) :
    EvalSpec W Kernel.nbe.Engine.eval :=
  proj_eval_mutual ▸ (eval_mutual_sound W h).eval

theorem infer_sound (W : EvalWorld) (h : StepOneSteps W) :
    InferSpec W Kernel.nbe.Engine.infer :=
  proj_infer_mutual ▸ (eval_mutual_sound W h).infer

theorem sort_level_sound (W : EvalWorld) (h : StepOneSteps W) :
    SortLevelSpec W Kernel.nbe.Engine.sort_level :=
  proj_sort_level_mutual ▸ (eval_mutual_sound W h).sort_level

theorem source_sort_level_sound (W : EvalWorld) (h : StepOneSteps W) :
    SourceSortLevelSpec W Kernel.nbe.Engine.source_sort_level :=
  proj_source_sort_level_mutual ▸ (eval_mutual_sound W h).source_sort_level

theorem conv_types_sound (W : EvalWorld) (h : StepOneSteps W) :
    ConvTypesSpec W Kernel.nbe.Engine.conv_types :=
  proj_conv_types_mutual ▸ (eval_mutual_sound W h).conv_types

theorem lam_domain_sound (W : EvalWorld) (h : StepOneSteps W) :
    LamDomainSpec W Kernel.nbe.Engine.lam_domain :=
  proj_lam_domain_mutual ▸ (eval_mutual_sound W h).lam_domain

theorem instantiate_sound (W : EvalWorld) (h : StepOneSteps W) :
    InstantiateSpec W Kernel.nbe.Engine.instantiate :=
  proj_instantiate_mutual ▸ (eval_mutual_sound W h).instantiate

/-- Bundle of the 18 outside-mutual checker specifications at world `W`. -/
structure StepOneOutsideSpecs (W : EvalWorld) : Prop where
  engineNew : EngineNewSpec W
  limitRecursion : LimitRecursionSpec W
  checkConstant : CheckConstantSpec W
  substRoot : SubstRootSpec W
  levelEq : LevelEqSpec W
  isLevelZero : IsLevelZeroSpec W
  evalTerm : EvalTermSpec W
  inferTerm : InferTermSpec W
  typesAgree : TypesAgreeSpec W
  quote : QuoteSpec W
  quoteBody : QuoteBodySpec W
  readBack : ReadBackSpec W
  checkTelescope : CheckTelescopeSpec W
  checkDeclType : CheckDeclTypeSpec W
  checkValue : CheckValueSpec W
  checkDeclValue : CheckDeclValueSpec W
  checkTyped : CheckTypedSpec W
  checkDecl : CheckDeclSpec W

/-! ### 2. `SliceStore.transport` Across `WorldCompat` -/

theorem TermsPrefixStable.trans {t₁ t₂ t₃ : Kernel.term.Terms}
    (h₁₂ : TermsPrefixStable t₁ t₂) (h₂₃ : TermsPrefixStable t₂ t₃) :
    TermsPrefixStable t₁ t₃ :=
  ⟨fun i nd h => h₂₃.1 i nd (h₁₂.1 i nd h),
   fun i md h => h₂₃.2.1 i md (h₁₂.2.1 i md h),
   fun i lv h => h₂₃.2.2 i lv (h₁₂.2.2 i lv h)⟩

theorem StepOneEvalExpr.hasNode {W : EvalWorld} {env : Kernel.env.Environment} {e : U32}
    (h : StepOneEvalExpr W env e) : ∃ nd, W.nodes e.val = some nd := by
  cases h with
  | bound hn => exact ⟨_, hn⟩
  | sort hn => exact ⟨_, hn⟩
  | constOpaque hn _ => exact ⟨_, hn⟩
  | pi hn _ _ _ => exact ⟨_, hn⟩

theorem StepOneInferExpr.hasNode {W : EvalWorld} {env : Kernel.env.Environment} {e : U32}
    (h : StepOneInferExpr W env e) : ∃ nd, W.nodes e.val = some nd := by
  cases h with
  | bound hn => exact ⟨_, hn⟩
  | sort hn => exact ⟨_, hn⟩
  | constMono hn => exact ⟨_, hn⟩
  | lam hn _ _ _ _ => exact ⟨_, hn⟩
  | pi hn _ _ _ _ => exact ⟨_, hn⟩
  | app hn _ _ _ _ _ => exact ⟨_, hn⟩

theorem StepOneEvalExpr.hasFree_reflect {W₁ W₂ : EvalWorld} {env : Kernel.env.Environment}
    (hW : WorldCompat W₁ W₂) {e : U32} (he : StepOneEvalExpr W₁ env e)
    (hf : HasFree W₂.nodes e) : HasFree W₁.nodes e := by
  induction he with
  | bound hn =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hf <;> simp_all
  | sort hn =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hf <;> simp_all
  | constOpaque hn _ =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hf <;> simp_all
  | pi hn _ _ _ ihd ihb =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hf with
    | piDom hn' hfd =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .piDom hn (ihd hfd)
    | piBody hn' hfb =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .piBody hn (ihb hfb)
    | _ => simp_all

theorem StepOneInferExpr.hasFree_reflect {W₁ W₂ : EvalWorld} {env : Kernel.env.Environment}
    (hW : WorldCompat W₁ W₂) {e : U32} (he : StepOneInferExpr W₁ env e)
    (hf : HasFree W₂.nodes e) : HasFree W₁.nodes e := by
  induction he with
  | bound hn =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hf <;> simp_all
  | sort hn =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hf <;> simp_all
  | constMono hn =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hf <;> simp_all
  | lam hn _ _ _ _ ihd ihb =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hf with
    | lamDom hn' hfd =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .lamDom hn (ihd hfd)
    | lamBody hn' hfb =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .lamBody hn (ihb hfb)
    | _ => simp_all
  | pi hn _ _ _ _ ihd ihb =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hf with
    | piDom hn' hfd =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .piDom hn (ihd hfd)
    | piBody hn' hfb =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .piBody hn (ihb hfb)
    | _ => simp_all
  | app hn _ _ _ _ _ ihf iha =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hf with
    | appL hn' hff =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .appL hn (ihf hff)
    | appR hn' hfa =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .appR hn (iha hfa)
    | _ => simp_all

theorem StepOneEvalExpr.constIn_reflect {W₁ W₂ : EvalWorld} {env : Kernel.env.Environment}
    (hW : WorldCompat W₁ W₂) {e c : U32} (he : StepOneEvalExpr W₁ env e)
    (hc : ConstIn W₂.nodes e c) : ConstIn W₁.nodes e c := by
  induction he with
  | bound hn =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hc <;> simp_all
  | sort hn =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hc <;> simp_all
  | constOpaque hn _ =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hc with
    | const hn' =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .const hn
    | _ => simp_all
  | pi hn _ _ _ ihd ihb =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hc with
    | piDom hn' hcd =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .piDom hn (ihd hcd)
    | piBody hn' hcb =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .piBody hn (ihb hcb)
    | _ => simp_all

theorem StepOneInferExpr.constIn_reflect {W₁ W₂ : EvalWorld} {env : Kernel.env.Environment}
    (hW : WorldCompat W₁ W₂) {e c : U32} (he : StepOneInferExpr W₁ env e)
    (hc : ConstIn W₂.nodes e c) : ConstIn W₁.nodes e c := by
  induction he with
  | bound hn =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hc <;> simp_all
  | sort hn =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hc <;> simp_all
  | constMono hn =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hc with
    | const hn' =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .const hn
    | _ => simp_all
  | lam hn _ _ _ _ ihd ihb =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hc with
    | lamDom hn' hcd =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .lamDom hn (ihd hcd)
    | lamBody hn' hcb =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .lamBody hn (ihb hcb)
    | _ => simp_all
  | pi hn _ _ _ _ ihd ihb =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hc with
    | piDom hn' hcd =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .piDom hn (ihd hcd)
    | piBody hn' hcb =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .piBody hn (ihb hcb)
    | _ => simp_all
  | app hn _ _ _ _ _ ihf iha =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hc with
    | appL hn' hcf =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .appL hn (ihf hcf)
    | appR hn' hca =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .appR hn (iha hca)
    | _ => simp_all

theorem StepOneInferExpr.looseIn_reflect {W₁ W₂ : EvalWorld} {env : Kernel.env.Environment}
    (hW : WorldCompat W₁ W₂) {e : U32} {i : Nat} (he : StepOneInferExpr W₁ env e)
    (hl : LooseIn W₂.nodes e i) : LooseIn W₁.nodes e i := by
  induction he generalizing i with
  | bound hn =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hl with
    | bound hn' =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .bound hn
    | _ => simp_all
  | sort hn =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hl <;> simp_all
  | constMono hn =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hl <;> simp_all
  | lam hn _ _ _ _ ihd ihb =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hl with
    | lamDom hn' hld =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .lamDom hn (ihd hld)
    | lamBody hn' hlb =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .lamBody hn (ihb hlb)
    | _ => simp_all
  | pi hn _ _ _ _ ihd ihb =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hl with
    | piDom hn' hld =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .piDom hn (ihd hld)
    | piBody hn' hlb =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .piBody hn (ihb hlb)
    | _ => simp_all
  | app hn _ _ _ _ _ ihf iha =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hl with
    | appL hn' hlf =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .appL hn (ihf hlf)
    | appR hn' hla =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .appR hn (iha hla)
    | _ => simp_all

theorem StepOneEvalExpr.monoWorld {W₁ W₂ : EvalWorld} {env : Kernel.env.Environment}
    (hW : WorldCompat W₁ W₂) {e : U32} (h : StepOneEvalExpr W₁ env e) :
    StepOneEvalExpr W₂ env e := by
  induction h with
  | bound hn => exact .bound (hW.nodesExt _ _ hn)
  | sort hn => exact .sort (hW.nodesExt _ _ hn)
  | constOpaque hn hk => exact .constOpaque (hW.nodesExt _ _ hn) hk
  | @pi e d b hn hnf hd hb ihd ihb =>
    exact .pi (hW.nodesExt _ _ hn)
      (fun hf => hnf ((StepOneEvalExpr.pi hn hnf hd hb).hasFree_reflect hW hf)) ihd ihb

theorem StepOneInferExpr.monoWorld {W₁ W₂ : EvalWorld} {env : Kernel.env.Environment}
    (hW : WorldCompat W₁ W₂) {e : U32} (h : StepOneInferExpr W₁ env e) :
    StepOneInferExpr W₂ env e := by
  induction h with
  | bound hn => exact .bound (hW.nodesExt _ _ hn)
  | sort hn => exact .sort (hW.nodesExt _ _ hn)
  | constMono hn => exact .constMono (hW.nodesExt _ _ hn)
  | @lam e d b hn hnf hde hdi hbi ihd ihb =>
    exact .lam (hW.nodesExt _ _ hn)
      (fun hf => hnf ((StepOneInferExpr.lam hn hnf hde hdi hbi).hasFree_reflect hW hf))
      (hde.monoWorld hW) ihd ihb
  | @pi e d b hn hnf hde hdi hbi ihd ihb =>
    exact .pi (hW.nodesExt _ _ hn)
      (fun hf => hnf ((StepOneInferExpr.pi hn hnf hde hdi hbi).hasFree_reflect hW hf))
      (hde.monoWorld hW) ihd ihb
  | @app e f a hn hnf hne hf ha hae ihf iha =>
    refine .app (hW.nodesExt _ _ hn)
      (fun hf' => hnf ((StepOneInferExpr.app hn hnf hne hf ha hae).hasFree_reflect hW hf'))
      ?_ ihf iha (hae.monoWorld hW)
    intro d b hlam
    obtain ⟨nd, hnd⟩ := hf.hasNode
    have hnd₂ := hW.nodesExt _ _ hnd
    rw [hnd₂] at hlam
    cases Option.some.inj hlam
    exact hne d b hnd

/-- Transport of `SliceStore` across any monotone world step `WorldCompat W₁ W₂`. -/
theorem SliceStore.transport {W₁ W₂ : EvalWorld} {env : Kernel.env.Environment}
    {s : Kernel.nbe.Store} (hs : SliceStore W₁ env s) (hW : WorldCompat W₁ W₂) :
    SliceStore W₂ env s := by
  rcases hW.envExt with ⟨_, hEnv⟩
  have hres := hEnv.resolveExt
  intro i hi
  have h0 := hs i hi
  cases hval : (s.vals.val[i]'hi).val with
  | Unused => trivial
  | «Sort» _ => trivial
  | Pi dom envId body =>
    simp only [hval] at h0 ⊢
    rcases h0 with ⟨hd, hb, hnfd, hnfb, hnfrd, hnfrb⟩
    refine ⟨hd.monoWorld hW, hb.monoWorld hW,
      fun hf => hnfd (hd.hasFree_reflect hW hf),
      fun hf => hnfb (hb.hasFree_reflect hW hf),
      fun cname hc hget => ?_,
      fun cname hc hget => ?_⟩
    · obtain ⟨occ, hocc⟩ := hnfrd cname (hd.constIn_reflect hW hc) hget
      exact ⟨occ, hres cname occ hocc⟩
    · obtain ⟨occ, hocc⟩ := hnfrb cname (hb.constIn_reflect hW hc) hget
      exact ⟨occ, hres cname occ hocc⟩
  | LamType dom envId body =>
    simp only [hval] at h0 ⊢
    rcases h0 with ⟨hb, hnfb, hnfrb, hrig⟩
    refine ⟨hb.monoWorld hW,
      fun hf => hnfb (hb.hasFree_reflect hW hf),
      fun cname hc hget => ?_,
      fun k sub get hden j u hj hloose hget =>
        hrig k sub get hden j u hj (hb.looseIn_reflect hW hloose) hget⟩
    obtain ⟨occ, hocc⟩ := hnfrb cname (hb.constIn_reflect hW hc) hget
    exact ⟨occ, hres cname occ hocc⟩
  | Neutral hd sp =>
    simp only [hval] at h0 ⊢
    cases hd with
    | Var _ _ => exact h0
    | Const cname lsIdx cls =>
      cases cls with
      | Opaque =>
        rcases h0 with ⟨hsp, hls, hnoFut⟩
        exact ⟨hsp, hls, fun hget => let ⟨occ, hocc⟩ := hnoFut hget; ⟨occ, hres cname occ hocc⟩⟩
      | _ => exact h0
    | _ => exact h0
  | Lam _ _ _ => simp only [hval] at h0 ⊢
  | Nat _ => simp only [hval] at h0 ⊢
  | Str _ => simp only [hval] at h0 ⊢

/-! ### 3. Guard Discharge for the Five Concrete Step-One Payloads -/

private theorem sort_no_free {W : EvalWorld} {e l : U32} (h : W.nodes e.val = some (.«Sort» l)) :
    ¬ HasFree W.nodes e := by
  intro hf; cases hf <;> simp_all

private theorem sort_closed {W : EvalWorld} {e l : U32} (h : W.nodes e.val = some (.«Sort» l)) :
    ∀ i, ¬ LooseIn W.nodes e i := by
  intro i hl; cases hl <;> simp_all

private theorem sort_no_future {W : EvalWorld} {env : Kernel.env.Environment} {e l : U32}
    (h : W.nodes e.val = some (.«Sort» l)) : NoFutureRefs W env e := by
  intro c hc; cases hc <;> simp_all

private theorem pi_sorts_guards {W : EvalWorld} {env : Kernel.env.Environment}
    {ePi eDom eBody l₁ l₂ : U32}
    (hPi : W.nodes ePi.val = some (.Pi eDom eBody))
    (hDom : W.nodes eDom.val = some (.«Sort» l₁))
    (hBody : W.nodes eBody.val = some (.«Sort» l₂)) :
    StepOneEvalExpr W env ePi ∧
    StepOneInferExpr W env ePi ∧
    ¬ HasFree W.nodes ePi ∧
    NoFutureRefs W env ePi ∧
    (∀ i, ¬ LooseIn W.nodes ePi i) := by
  have hnf : ¬ HasFree W.nodes ePi := by
    intro hf
    cases hf with
    | piDom hn hfd => rw [hPi] at hn; cases Option.some.inj hn; exact sort_no_free hDom hfd
    | piBody hn hfb => rw [hPi] at hn; cases Option.some.inj hn; exact sort_no_free hBody hfb
    | _ => simp_all
  refine ⟨.pi hPi hnf (.sort hDom) (.sort hBody),
    .pi hPi hnf (.sort hDom) (.sort hDom) (.sort hBody),
    hnf, ?_, ?_⟩
  · intro c hc
    cases hc with
    | piDom hn hcd => rw [hPi] at hn; cases Option.some.inj hn; exact sort_no_future hDom c hcd
    | piBody hn hcb => rw [hPi] at hn; cases Option.some.inj hn; exact sort_no_future hBody c hcb
    | _ => simp_all
  · intro i hl
    cases hl with
    | piDom hn hld => rw [hPi] at hn; cases Option.some.inj hn; exact sort_closed hDom i hld
    | piBody hn hlb => rw [hPi] at hn; cases Option.some.inj hn; exact sort_closed hBody (i + 1) hlb
    | _ => simp_all

private theorem lam_id_guards {W : EvalWorld} {env : Kernel.env.Environment}
    {eLam eDom eB0 l : U32}
    (hLam : W.nodes eLam.val = some (.Lam eDom eB0))
    (hDom : W.nodes eDom.val = some (.«Sort» l))
    (hB0 : W.nodes eB0.val = some (.Bound 0#u32)) :
    StepOneInferExpr W env eLam ∧
    ¬ HasFree W.nodes eLam ∧
    NoFutureRefs W env eLam ∧
    (∀ i, ¬ LooseIn W.nodes eLam i) := by
  have hnf : ¬ HasFree W.nodes eLam := by
    intro hf
    cases hf with
    | lamDom hn hfd => rw [hLam] at hn; cases Option.some.inj hn; exact sort_no_free hDom hfd
    | lamBody hn hfb => rw [hLam] at hn; cases Option.some.inj hn; cases hfb <;> simp_all
    | _ => simp_all
  refine ⟨.lam hLam hnf (.sort hDom) (.sort hDom) (.bound hB0), hnf, ?_, ?_⟩
  · intro c hc
    cases hc with
    | lamDom hn hcd => rw [hLam] at hn; cases Option.some.inj hn; exact sort_no_future hDom c hcd
    | lamBody hn hcb => rw [hLam] at hn; cases Option.some.inj hn; cases hcb <;> simp_all
    | _ => simp_all
  · intro i hl
    cases hl with
    | lamDom hn hld => rw [hLam] at hn; cases Option.some.inj hn; exact sort_closed hDom i hld
    | lamBody hn hlb =>
      rw [hLam] at hn; cases Option.some.inj hn
      have hne : i + 1 ≠ 0 := Nat.succ_ne_zero i
      generalize hj : i + 1 = j at hlb hne
      cases hlb with
      | bound hn' =>
        rw [hB0] at hn'; cases Option.some.inj hn'
        exact hne rfl
      | _ => simp_all
    | _ => simp_all

private theorem app_consts_guards {W : EvalWorld} {env : Kernel.env.Environment}
    {eApp eF eA cF cA : U32}
    (hApp : W.nodes eApp.val = some (.App eF eA))
    (hF : W.nodes eF.val = some (.Const cF none))
    (hA : W.nodes eA.val = some (.Const cA none))
    (hAOpaque : ∀ d, Kernel.env.Environment.get env cA = Result.ok (core.result.Result.Ok d) →
      d.kind = .Axiom ∨ d.kind = .Opaque)
    (hFRes : (∃ d, Kernel.env.Environment.get env cF = Result.ok (core.result.Result.Ok d)) →
      ∃ occ, W.B.resolve cF = some occ)
    (hARes : (∃ d, Kernel.env.Environment.get env cA = Result.ok (core.result.Result.Ok d)) →
      ∃ occ, W.B.resolve cA = some occ) :
    StepOneInferExpr W env eApp ∧
    ¬ HasFree W.nodes eApp ∧
    NoFutureRefs W env eApp ∧
    (∀ i, ¬ LooseIn W.nodes eApp i) := by
  have hnf : ¬ HasFree W.nodes eApp := by
    intro hf
    cases hf with
    | appL hn hff => rw [hApp] at hn; cases Option.some.inj hn; cases hff <;> simp_all
    | appR hn hfa => rw [hApp] at hn; cases Option.some.inj hn; cases hfa <;> simp_all
    | _ => simp_all
  refine ⟨.app hApp hnf (fun _ _ hlam => by rw [hF] at hlam; cases hlam)
    (.constMono hF) (.constMono hA) (.constOpaque hA hAOpaque), hnf, ?_, ?_⟩
  · intro c hc hget
    cases hc with
    | appL hn hcf =>
      rw [hApp] at hn; cases Option.some.inj hn
      cases hcf with
      | const hn' => rw [hF] at hn'; cases Option.some.inj hn'; exact hFRes hget
      | _ => simp_all
    | appR hn hca =>
      rw [hApp] at hn; cases Option.some.inj hn
      cases hca with
      | const hn' => rw [hA] at hn'; cases Option.some.inj hn'; exact hARes hget
      | _ => simp_all
    | _ => simp_all
  · intro i hl
    cases hl with
    | appL hn hlf => rw [hApp] at hn; cases Option.some.inj hn; cases hlf <;> simp_all
    | appR hn hla => rw [hApp] at hn; cases Option.some.inj hn; cases hla <;> simp_all
    | _ => simp_all

/-! ### 4. Threaded Three-Row Assembly (`P` → `idProp` → `D`) via `StoreInv.transport` -/

/-- End-to-end assembly of the three-row run (`axiom P : Prop`, `def idProp : (Q : Prop) → Prop :=
fun Q : Prop => Q`, `def D : Prop := idProp P`) on a single threaded `Store` and `Terms`.
Transports `StoreInv` and `SliceStore` across the declaring-predecessor extensions
`W₀.withArenas t₁ ⟶ W₁` and `W₁.withArenas t₂ ⟶ W₂`, and yields the exact `TypedRead` and typing
obligations required by `StepDeclCore` at each predecessor. -/
theorem stepOne_threeRow_assembly
    {env : Kernel.env.Environment}
    {t₀ t₁ t₂ t₃ : Kernel.term.Terms}
    {store₀ store₁ store₂ store₃ : Kernel.nbe.Store}
    {W₀ W₁ W₂ : EvalWorld}
    {dP dId dD : Kernel.env.Decl}
    {valId valD : U32}
    {lim₀ lim₁ lim₂ : Kernel.limits.Limits}
    -- Outside-mutual specs at the three declaring predecessors
    (hSpec₀ : StepOneOutsideSpecs W₀)
    (hSpec₁ : StepOneOutsideSpecs W₁)
    (hSpec₂ : StepOneOutsideSpecs W₂)
    -- Initial store and terms at W₀
    (hStore₀ : StoreInv W₀ store₀)
    (hSlice₀ : SliceStore W₀ env store₀)
    (hDecl₀ : EnvDeclSound W₀ env)
    (hDecls₀ : StepOneEnvDecls W₀ env)
    (hNodes₀ : ∀ i, arenaCell t₀.scope.nodes i = W₀.nodes i)
    (hMeta₀ : ∀ i, arenaCell t₀.scope.meta i = W₀.meta i)
    (hLevWF₀ : LevelArenaWF t₀.u.levels)
    (hSrcLev₀ : ∀ i, arenaCell t₀.u.levels i = W₀.srcLevels i)
    (hMetaWF₀ : MetaWF W₀)
    -- Declaration 1: `axiom P : Prop`
    (hP_params : dP.params.val = W₀.ps)
    (hP_unsafe : dP.unsafe_ = W₀.unsafe_)
    (hP_partial : dP.partial = W₀.partial_)
    {lP : U32} (hP_ty : W₀.nodes dP.ty.val = some (.«Sort» lP))
    (hRunP : Kernel.check.check_declaration t₀ env store₀ dP none false lim₀ =
      Result.ok (t₁, store₁, .Ok ()))
    -- World step after installing `P`: `W₀.withArenas t₁ ⟶ W₁`
    (hStep01 : WorldCompat (W₀.withArenas t₁) W₁)
    (hDecl₁ : EnvDeclSound W₁ env)
    (hDecls₁ : StepOneEnvDecls W₁ env)
    (hNodes₁ : ∀ i, arenaCell t₁.scope.nodes i = W₁.nodes i)
    (hMeta₁ : ∀ i, arenaCell t₁.scope.meta i = W₁.meta i)
    (hSrcLev₁ : ∀ i, arenaCell t₁.u.levels i = W₁.srcLevels i)
    (hMetaWF₁ : MetaWF W₁)
    -- Declaration 2: `def idProp : (Q : Prop) → Prop := fun Q : Prop => Q`
    (hId_params : dId.params.val = W₁.ps)
    (hId_unsafe : dId.unsafe_ = W₁.unsafe_)
    (hId_partial : dId.partial = W₁.partial_)
    {ePiDom ePiBody lPi₁ lPi₂ eLamDom eB0 lLam : U32}
    (hId_ty : W₁.nodes dId.ty.val = some (.Pi ePiDom ePiBody))
    (hId_tyDom : W₁.nodes ePiDom.val = some (.«Sort» lPi₁))
    (hId_tyBody : W₁.nodes ePiBody.val = some (.«Sort» lPi₂))
    (hId_val : W₁.nodes valId.val = some (.Lam eLamDom eB0))
    (hId_valDom : W₁.nodes eLamDom.val = some (.«Sort» lLam))
    (hId_valB0 : W₁.nodes eB0.val = some (.Bound 0#u32))
    (hRunId : Kernel.check.check_declaration t₁ env store₁ dId (some valId) false lim₁ =
      Result.ok (t₂, store₂, .Ok ()))
    -- World step after installing `idProp`: `W₁.withArenas t₂ ⟶ W₂`
    (hStep12 : WorldCompat (W₁.withArenas t₂) W₂)
    (hDecl₂ : EnvDeclSound W₂ env)
    (hDecls₂ : StepOneEnvDecls W₂ env)
    (hNodes₂ : ∀ i, arenaCell t₂.scope.nodes i = W₂.nodes i)
    (hMeta₂ : ∀ i, arenaCell t₂.scope.meta i = W₂.meta i)
    (hSrcLev₂ : ∀ i, arenaCell t₂.u.levels i = W₂.srcLevels i)
    (hMetaWF₂ : MetaWF W₂)
    -- Declaration 3: `def D : Prop := idProp P`
    (hD_params : dD.params.val = W₂.ps)
    (hD_unsafe : dD.unsafe_ = W₂.unsafe_)
    (hD_partial : dD.partial = W₂.partial_)
    {lD eIdC ePC cId cP : U32}
    (hD_ty : W₂.nodes dD.ty.val = some (.«Sort» lD))
    (hD_val : W₂.nodes valD.val = some (.App eIdC ePC))
    (hD_valF : W₂.nodes eIdC.val = some (.Const cId none))
    (hD_valA : W₂.nodes ePC.val = some (.Const cP none))
    (hP_opaque : ∀ d, Kernel.env.Environment.get env cP = Result.ok (core.result.Result.Ok d) →
      d.kind = .Axiom ∨ d.kind = .Opaque)
    (hId_res : ∃ occ, W₂.B.resolve cId = some occ)
    (hP_res : ∃ occ, W₂.B.resolve cP = some occ)
    (hRunD : Kernel.check.check_declaration t₂ env store₂ dD (some valD) false lim₂ =
      Result.ok (t₃, store₃, .Ok ())) :
    -- Preserved terms/store across all three checks
    TermsPrefixStable t₀ t₃ ∧
    StoreExtends store₀ store₃ ∧
    StoreInv (W₂.withArenas t₃) store₃ ∧
    SliceStore (W₂.withArenas t₃) env store₃ ∧
    -- StepDecl typed reads at W₀ (for P), W₁ (for idProp), W₂ (for D)
    (∃ (A : Expr W₀.ζ W₀.ps.length 0) (u : Level W₀.ps.length),
      TypedRead W₀.E W₀.K W₀.B W₀.nodes W₀.srcLevels W₀.ps W₀.hnodup .nil (fun _ => none) dP.ty A (.sort u) ∧
      (W₀.E[.nil] ⊢[W₀.K] A : .sort u)) ∧
    (∃ (A : Expr W₁.ζ W₁.ps.length 0) (u : Level W₁.ps.length) (v : Expr W₁.ζ W₁.ps.length 0),
      TypedRead W₁.E W₁.K W₁.B W₁.nodes W₁.srcLevels W₁.ps W₁.hnodup .nil (fun _ => none) dId.ty A (.sort u) ∧
      TypedRead W₁.E W₁.K W₁.B W₁.nodes W₁.srcLevels W₁.ps W₁.hnodup .nil (fun _ => none) valId v A ∧
      (W₁.E[.nil] ⊢[W₁.K] A : .sort u) ∧ (W₁.E[.nil] ⊢[W₁.K] v : A)) ∧
    (∃ (A : Expr W₂.ζ W₂.ps.length 0) (u : Level W₂.ps.length) (v : Expr W₂.ζ W₂.ps.length 0),
      TypedRead W₂.E W₂.K W₂.B W₂.nodes W₂.srcLevels W₂.ps W₂.hnodup .nil (fun _ => none) dD.ty A (.sort u) ∧
      TypedRead W₂.E W₂.K W₂.B W₂.nodes W₂.srcLevels W₂.ps W₂.hnodup .nil (fun _ => none) valD v A ∧
      (W₂.E[.nil] ⊢[W₂.K] A : .sort u) ∧ (W₂.E[.nil] ⊢[W₂.K] v : A)) := by
  -- 1. Check P
  obtain ⟨ht01, hLevWF₁, _, hs01, hStore₁', hSlice₁', hPostP⟩ :=
    hSpec₀.checkDecl t₀ env store₀ dP none false lim₀
      hStore₀ hSlice₀ hDecl₀ hDecls₀ hNodes₀ hMeta₀ hLevWF₀ hSrcLev₀ hMetaWF₀
      hP_params hP_unsafe hP_partial
      (.sort hP_ty) (.sort hP_ty) (sort_no_free hP_ty) (sort_no_future hP_ty) (sort_closed hP_ty)
      (fun _ h => by cases h)
      t₁ store₁ (.Ok ()) hRunP
  obtain ⟨A_P, u_P, htrP, htyP, _, _⟩ := (hPostP rfl).toStepDeclReads
  -- 2. Transport store₁ from W₀.withArenas t₁ to W₁ via StoreInv.transport & SliceStore.transport
  have hStore₁ : StoreInv W₁ store₁ := hStore₁'.transport hStep01
  have hSlice₁ : SliceStore W₁ env store₁ := hSlice₁'.transport hStep01
  -- 3. Check idProp
  obtain ⟨hIdTyE, hIdTyI, hIdTyNF, hIdTyNFR, hIdTyCl⟩ :=
    pi_sorts_guards (env := env) hId_ty hId_tyDom hId_tyBody
  obtain ⟨hIdValI, hIdValNF, hIdValNFR, hIdValCl⟩ :=
    lam_id_guards (env := env) hId_val hId_valDom hId_valB0
  obtain ⟨ht12, hLevWF₂, _, hs12, hStore₂', hSlice₂', hPostId⟩ :=
    hSpec₁.checkDecl t₁ env store₁ dId (some valId) false lim₁
      hStore₁ hSlice₁ hDecl₁ hDecls₁ hNodes₁ hMeta₁ hLevWF₁ hSrcLev₁ hMetaWF₁
      hId_params hId_unsafe hId_partial
      hIdTyE hIdTyI hIdTyNF hIdTyNFR hIdTyCl
      (fun val h => by cases Option.some.inj h; exact ⟨hIdValI, hIdValNF, hIdValNFR, hIdValCl⟩)
      t₂ store₂ (.Ok ()) hRunId
  obtain ⟨A_Id, u_Id, htrIdTy, htyIdTy, _, htrIdValFn⟩ := (hPostId rfl).toStepDeclReads
  obtain ⟨v_Id, htrIdVal, htyIdVal⟩ := htrIdValFn valId rfl
  -- 4. Transport store₂ from W₁.withArenas t₂ to W₂ via StoreInv.transport & SliceStore.transport
  have hStore₂ : StoreInv W₂ store₂ := hStore₂'.transport hStep12
  have hSlice₂ : SliceStore W₂ env store₂ := hSlice₂'.transport hStep12
  -- 5. Check D
  obtain ⟨hDValI, hDValNF, hDValNFR, hDValCl⟩ :=
    app_consts_guards hD_val hD_valF hD_valA hP_opaque (fun _ => hId_res) (fun _ => hP_res)
  obtain ⟨ht23, _, _, hs23, hStore₃', hSlice₃', hPostD⟩ :=
    hSpec₂.checkDecl t₂ env store₂ dD (some valD) false lim₂
      hStore₂ hSlice₂ hDecl₂ hDecls₂ hNodes₂ hMeta₂ hLevWF₂ hSrcLev₂ hMetaWF₂
      hD_params hD_unsafe hD_partial
      (.sort hD_ty) (.sort hD_ty) (sort_no_free hD_ty) (sort_no_future hD_ty) (sort_closed hD_ty)
      (fun val h => by cases Option.some.inj h; exact ⟨hDValI, hDValNF, hDValNFR, hDValCl⟩)
      t₃ store₃ (.Ok ()) hRunD
  obtain ⟨A_D, u_D, htrDTy, htyDTy, _, htrDValFn⟩ := (hPostD rfl).toStepDeclReads
  obtain ⟨v_D, htrDVal, htyDVal⟩ := htrDValFn valD rfl
  exact ⟨(ht01.trans ht12).trans ht23, (hs01.trans hs12).trans hs23, hStore₃', hSlice₃',
    ⟨A_P, u_P, htrP, htyP⟩,
    ⟨A_Id, u_Id, v_Id, htrIdTy, htrIdVal, htyIdTy, htyIdVal⟩,
    ⟨A_D, u_D, v_D, htrDTy, htrDVal, htyDTy, htyDVal⟩⟩

/-! ### 5. Positive and Negative `M1Witnesses` Assembly (`GoodTranscript` & `BadTranscript`) -/

/-- Assembly of `GoodTranscript` (`def D : Type := Prop`): returns `StepDecl` `TypedRead` and
typing obligations together with preserved `TermsPrefixStable`, `StoreExtends`, `StoreInv`, and
`SliceStore`. -/
theorem goodTranscript_assembly
    {env : Kernel.env.Environment} {t t' : Kernel.term.Terms}
    {store store' : Kernel.nbe.Store} {W : EvalWorld}
    {d : Kernel.env.Decl} {valProp : U32} {lim : Kernel.limits.Limits}
    (hSpec : StepOneOutsideSpecs W)
    (hStore : StoreInv W store) (hSlice : SliceStore W env store)
    (hDecl : EnvDeclSound W env) (hDecls : StepOneEnvDecls W env)
    (hNodes : ∀ i, arenaCell t.scope.nodes i = W.nodes i)
    (hMeta : ∀ i, arenaCell t.scope.meta i = W.meta i)
    (hLevWF : LevelArenaWF t.u.levels)
    (hSrcLev : ∀ i, arenaCell t.u.levels i = W.srcLevels i)
    (hMetaWF : MetaWF W)
    (hParams : d.params.val = W.ps) (hUnsafe : d.unsafe_ = W.unsafe_) (hPartial : d.partial = W.partial_)
    {lType lProp : U32}
    (hTy : W.nodes d.ty.val = some (.«Sort» lType))
    (hVal : W.nodes valProp.val = some (.«Sort» lProp))
    (hRun : Kernel.check.check_declaration t env store d (some valProp) false lim =
      Result.ok (t', store', .Ok ())) :
    TermsPrefixStable t t' ∧
    StoreExtends store store' ∧
    StoreInv (W.withArenas t') store' ∧
    SliceStore (W.withArenas t') env store' ∧
    ∃ (A : Expr W.ζ W.ps.length 0) (u : Level W.ps.length) (v : Expr W.ζ W.ps.length 0),
      TypedRead W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup .nil (fun _ => none) d.ty A (.sort u) ∧
      TypedRead W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup .nil (fun _ => none) valProp v A ∧
      (W.E[.nil] ⊢[W.K] A : .sort u) ∧ (W.E[.nil] ⊢[W.K] v : A) := by
  obtain ⟨ht, _, _, hs, hStore', hSlice', hPost⟩ :=
    hSpec.checkDecl t env store d (some valProp) false lim
      hStore hSlice hDecl hDecls hNodes hMeta hLevWF hSrcLev hMetaWF
      hParams hUnsafe hPartial
      (.sort hTy) (.sort hTy) (sort_no_free hTy) (sort_no_future hTy) (sort_closed hTy)
      (fun val h => by
        cases Option.some.inj h
        exact ⟨.sort hVal, sort_no_free hVal, sort_no_future hVal, sort_closed hVal⟩)
      t' store' (.Ok ()) hRun
  obtain ⟨A, u, htrTy, htyTy, _, htrValFn⟩ := (hPost rfl).toStepDeclReads
  obtain ⟨v, htrVal, htyVal⟩ := htrValFn valProp rfl
  exact ⟨ht, hs, hStore', hSlice', A, u, v, htrTy, htrVal, htyTy, htyVal⟩

/-- Assembly of `BadTranscript` (`def D : Prop := Prop`): on `Err`, preserves `TermsPrefixStable`
(including across `error.attach`), `LevelArenaWF`, `MetaWF`, `StoreExtends`, `StoreInv`, and
`SliceStore`; and any hypothetical `Ok ()` would force `W.E[.nil] ⊢[W.K] .sort .zero : .sort .zero`. -/
theorem badTranscript_assembly
    {env : Kernel.env.Environment} {t t' : Kernel.term.Terms}
    {store store' : Kernel.nbe.Store} {W : EvalWorld}
    {d : Kernel.env.Decl} {valProp : U32} {lim : Kernel.limits.Limits}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hSpec : StepOneOutsideSpecs W)
    (hStore : StoreInv W store) (hSlice : SliceStore W env store)
    (hDecl : EnvDeclSound W env) (hDecls : StepOneEnvDecls W env)
    (hNodes : ∀ i, arenaCell t.scope.nodes i = W.nodes i)
    (hMeta : ∀ i, arenaCell t.scope.meta i = W.meta i)
    (hLevWF : LevelArenaWF t.u.levels)
    (hSrcLev : ∀ i, arenaCell t.u.levels i = W.srcLevels i)
    (hMetaWF : MetaWF W)
    (hParams : d.params.val = W.ps) (hUnsafe : d.unsafe_ = W.unsafe_) (hPartial : d.partial = W.partial_)
    {lZero : U32}
    (hZero : W.srcLevels lZero.val = some .Zero)
    (hTy : W.nodes d.ty.val = some (.«Sort» lZero))
    (hVal : W.nodes valProp.val = some (.«Sort» lZero))
    (hRun : Kernel.check.check_declaration t env store d (some valProp) false lim =
      Result.ok (t', store', r)) :
    TermsPrefixStable t t' ∧
    LevelArenaWF t'.u.levels ∧
    MetaWF (W.withArenas t') ∧
    StoreExtends store store' ∧
    StoreInv (W.withArenas t') store' ∧
    SliceStore (W.withArenas t') env store' ∧
    (r = .Ok () →
      W.E[.nil] ⊢[W.K] (Expr.sort Level.zero : Expr W.ζ W.ps.length 0) :
        (Expr.sort Level.zero : Expr W.ζ W.ps.length 0)) := by
  obtain ⟨ht, hLevWF', hMetaWF', hs, hStore', hSlice', hPost⟩ :=
    hSpec.checkDecl t env store d (some valProp) false lim
      hStore hSlice hDecl hDecls hNodes hMeta hLevWF hSrcLev hMetaWF
      hParams hUnsafe hPartial
      (.sort hTy) (.sort hTy) (sort_no_free hTy) (sort_no_future hTy) (sort_closed hTy)
      (fun val h => by
        cases Option.some.inj h
        exact ⟨.sort hVal, sort_no_free hVal, sort_no_future hVal, sort_closed hVal⟩)
      t' store' r hRun
  refine ⟨ht, hLevWF', hMetaWF', hs, hStore', hSlice', fun hr => ?_⟩
  obtain ⟨A, u, htrTy, _, _, htrValFn⟩ := (hPost hr).toStepDeclReads
  obtain ⟨v, htrVal, htyVal⟩ := htrValFn valProp rfl
  have hAeq : A = .sort .zero := by
    cases htrTy.1 with
    | sort hn hu =>
      rw [hTy] at hn; cases Option.some.inj hn
      have hz : UnivDenotes W.srcLevels W.ps W.hnodup lZero .zero :=
        ⟨.zero, .zero hZero, rfl⟩
      rw [UnivDenotes.functional hu hz]
    | _ => simp_all
  have hveq : v = .sort .zero := by
    cases htrVal.1 with
    | sort hn hu =>
      rw [hVal] at hn; cases Option.some.inj hn
      have hz : UnivDenotes W.srcLevels W.ps W.hnodup lZero .zero :=
        ⟨.zero, .zero hZero, rfl⟩
      rw [UnivDenotes.functional hu hz]
    | _ => simp_all
  rw [hAeq, hveq] at htyVal
  exact htyVal

end Probe
