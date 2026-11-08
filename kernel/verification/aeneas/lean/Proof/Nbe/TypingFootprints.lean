import Proof.Nbe.InferFootprintBT
import Proof.Nbe.InferCompoundFootprintBT
import Proof.Nbe.CheckedCallbackFootprintBT
import Proof.Nbe.CheckedTypePrefix
import Proof.Nbe.ValueTypeFootprintBT
import Proof.Nbe.ProjectionFootprintBT
import Proof.Nbe.PropFootprintBT
import Proof.Nbe.ConversionFootprint
import Proof.Nbe.UnitFootprint

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 30000
set_option synthInstance.maxSize 1000000000000000
set_option maxSynthPendingDepth 256
set_option maxHeartbeats 4000000

/-- Per-function prefix contracts for the typing side of the evaluator block. -/
structure TypingFootprints (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop where
  instantiate : Val2FootprintContract W names (Proof.Core.instantiate fs)
  infer : InferFootprintContract W names (Proof.Core.infer fs)
  inferClosure : InferFootprintContract W names (fun self check env e =>
    Proof.Core.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once fs (check, env, e) self)
  inferCompound : InferFootprintContract W names (Proof.Core.infer_compound fs)
  inferLoop : InferLoopFootprintContract W names (Proof.Core.infer_compound_loop fs)
  inferLamBinder : InferBinderFootprintContract W names (fun self env body a =>
    Proof.Core.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once fs (env, body) (self, a))
  inferPiBinder : ∀ check, InferLevelBinderFootprintContract W names (fun self env body a =>
    Proof.Core.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Failure.call_once fs (env, check, body) (self, a))
  checked : ValFootprintContract W names (Proof.Core.checked_type fs)
  checkedClosure : ValFootprintContract W names (fun self v =>
    Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFailure.call_once fs v self)
  checkedLamBinder : InferBinderFootprintContract W names (fun self env body a =>
    Proof.Core.checked_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once fs (env, body) (self, a))
  checkedPiBinder : InferLevelBinderFootprintContract W names (fun self env body a =>
    Proof.Core.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Failure.call_once fs (env, body) (self, a))
  checkedTypeBinder : ValueBinderLevelFootprintContract W names (fun self p x =>
    Proof.Core.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once fs p (self, x))
  value : ValFootprintContract W names (Proof.Core.value_type fs)
  valueClosure : SpineTypeFootprintContractBT W names false (fun self h sp =>
    Proof.Core.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once fs (h, sp) self)
  string : StringTypeFootprintContractBT W names (Proof.Core.string_type fs)
  tyPi : TyPiFootprintContract W names (Proof.Core.ty_pi fs)
  piApply : PiApplyFootprintContract W names (Proof.Core.pi_apply fs)
  argument : CheckArgumentFootprintContract W names (Proof.Core.check_argument fs)
  projection : ProjectionTypeFootprintContract W names (Proof.Core.projection_type fs)
  projectionParams : ProjectionParamsFootprintContractBT W names (Proof.Core.projection_type_loop0 fs)
  projectionFields : ProjectionFieldsFootprintContractBT W names (Proof.Core.projection_type_loop0_loop0 fs)
  spine : ∀ check, SpineTypeFootprintContractBT W names check (fun self h sp => Proof.Core.spine_type fs self h sp check)
  spineLoop : SpineLoopFootprintContract W names (Proof.Core.spine_type_loop fs)
  level : ScalarFootprintContract W names (Proof.Core.type_level fs)
  levelClosure : ScalarFootprintContract W names (fun self v =>
    Proof.Core.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once fs v self)
  levelBinder : ValueBinderLevelFootprintContract W names (fun self p x =>
    Proof.Core.type_level.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once fs p (self, x))
  prop : ScalarFootprintContract W names (Proof.Core.is_prop_type fs)
  propClosure : ScalarFootprintContract W names (fun self p =>
    Proof.Core.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFailure.call_once fs p self)
  propBinder : Scalar2FootprintContract W names (fun self p x =>
    Proof.Core.is_prop_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once fs p (self, x))
  bodyType : Val2FootprintContract W names (Proof.Core.body_type fs)
  unit : Scalar2FootprintContract W names (Proof.Core.conv_unit fs)

/-- Typing prefix contracts persist at least upper bounds of approximation chains. -/
theorem typingFootprints_admissible (W : World) (names : verified_arena.Arena env.NameKey) :
    Lean.Order.admissible (TypingFootprints W names) := by
  intro c chain ih
  constructor
  · have clause := Proof.Core.instantiate.admissible
        (fun fn => Val2FootprintContract W names (fn))
        (by simp only [Val2FootprintContract]; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).instantiate)
  · have clause := Proof.Core.infer.admissible
        (fun fn => InferFootprintContract W names (fn))
        (by simp only [InferFootprintContract, EvalFootprintContract]; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).infer)
  · have clause := Proof.Core.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once.admissible
        (fun fn => InferFootprintContract W names (fun self check env e =>
    fn (check, env, e) self))
        (by simp only [InferFootprintContract, EvalFootprintContract]; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).inferClosure)
  · have clause := Proof.Core.infer_compound.admissible
        (fun fn => InferFootprintContract W names (fn))
        (by simp only [InferFootprintContract, EvalFootprintContract]; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).inferCompound)
  · have clause := Proof.Core.infer_compound_loop.admissible
        (fun fn => InferLoopFootprintContract W names (fn))
        (by simp only [InferLoopFootprintContract]; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).inferLoop)
  · have clause := Proof.Core.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once.admissible
        (fun fn => InferBinderFootprintContract W names (fun self env body a =>
    fn (env, body) (self, a)))
        (by simp only [InferBinderFootprintContract]; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).inferLamBinder)
  · have clause := Proof.Core.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Failure.call_once.admissible
        (fun fn => ∀ check, InferLevelBinderFootprintContract W names (fun self env body a =>
    fn (env, check, body) (self, a)))
        (by simp only [InferLevelBinderFootprintContract]; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).inferPiBinder)
  · have clause := Proof.Core.checked_type.admissible
        (fun fn => ValFootprintContract W names (fn))
        (by simp only [ValFootprintContract]; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).checked)
  · have clause := Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFailure.call_once.admissible
        (fun fn => ValFootprintContract W names (fun self v =>
    fn v self))
        (by simp only [ValFootprintContract]; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).checkedClosure)
  · have clause := Proof.Core.checked_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once.admissible
        (fun fn => InferBinderFootprintContract W names (fun self env body a =>
    fn (env, body) (self, a)))
        (by simp only [InferBinderFootprintContract]; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).checkedLamBinder)
  · have clause := Proof.Core.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Failure.call_once.admissible
        (fun fn => InferLevelBinderFootprintContract W names (fun self env body a =>
    fn (env, body) (self, a)))
        (by simp only [InferLevelBinderFootprintContract]; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).checkedPiBinder)
  · have clause := Proof.Core.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once.admissible
        (fun fn => ValueBinderLevelFootprintContract W names (fun self p x =>
    fn p (self, x)))
        (by simp only [ValueBinderLevelFootprintContract]; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).checkedTypeBinder)
  · have clause := Proof.Core.value_type.admissible
        (fun fn => ValFootprintContract W names (fn))
        (by simp only [ValFootprintContract]; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).value)
  · have clause := Proof.Core.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once.admissible
        (fun fn => SpineTypeFootprintContractBT W names false (fun self h sp =>
    fn (h, sp) self))
        (by simp only [SpineTypeFootprintContractBT]; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).valueClosure)
  · have clause := Proof.Core.string_type.admissible
        (fun fn => StringTypeFootprintContractBT W names (fn))
        (by simp only [StringTypeFootprintContractBT]; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).string)
  · have clause := Proof.Core.ty_pi.admissible
        (fun fn => TyPiFootprintContract W names (fn))
        (by
          unfold TyPiFootprintContract
          apply Lean.Order.admissible_and <;> admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).tyPi)
  · have clause := Proof.Core.pi_apply.admissible
        (fun fn => PiApplyFootprintContract W names (fn))
        (by
          unfold PiApplyFootprintContract ApplyTermFootprintContractBT
          apply Lean.Order.admissible_and
          · admissible_ok_imp
          apply Lean.Order.admissible_and <;> admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).piApply)
  · have clause := Proof.Core.check_argument.admissible
        (fun fn => CheckArgumentFootprintContract W names (fn))
        (by simp only [CheckArgumentFootprintContract]; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).argument)
  · have clause := Proof.Core.projection_type.admissible
        (fun fn => ProjectionTypeFootprintContract W names (fn))
        (by simp only [ProjectionTypeFootprintContract, Val2FootprintContract]; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).projection)
  · have clause := Proof.Core.projection_type_loop0.admissible
        (fun fn => ProjectionParamsFootprintContractBT W names (fn))
        (by simp only [ProjectionParamsFootprintContractBT]; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).projectionParams)
  · have clause := Proof.Core.projection_type_loop0_loop0.admissible
        (fun fn => ProjectionFieldsFootprintContractBT W names (fn))
        (by simp only [ProjectionFieldsFootprintContractBT]; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).projectionFields)
  · have clause := Proof.Core.spine_type.admissible
        (fun fn => ∀ check, SpineTypeFootprintContractBT W names check (fun self h sp => fn self h sp check))
        (by simp only [SpineTypeFootprintContractBT]; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).spine)
  · have clause := Proof.Core.spine_type_loop.admissible
        (fun fn => SpineLoopFootprintContract W names (fn))
        (by simp only [SpineLoopFootprintContract]; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).spineLoop)
  · have clause := Proof.Core.type_level.admissible
        (fun fn => ScalarFootprintContract W names (fn))
        (by simp only [ScalarFootprintContract]; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).level)
  · have clause := Proof.Core.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once.admissible
        (fun fn => ScalarFootprintContract W names (fun self v =>
    fn v self))
        (by simp only [ScalarFootprintContract]; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).levelClosure)
  · have clause := Proof.Core.type_level.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once.admissible
        (fun fn => ValueBinderLevelFootprintContract W names (fun self p x =>
    fn p (self, x)))
        (by simp only [ValueBinderLevelFootprintContract]; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).levelBinder)
  · have clause := Proof.Core.is_prop_type.admissible
        (fun fn => ScalarFootprintContract W names (fn))
        (by simp only [ScalarFootprintContract]; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).prop)
  · have clause := Proof.Core.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFailure.call_once.admissible
        (fun fn => ScalarFootprintContract W names (fun self p =>
    fn p self))
        (by simp only [ScalarFootprintContract]; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).propClosure)
  · have clause := Proof.Core.is_prop_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once.admissible
        (fun fn => Scalar2FootprintContract W names (fun self p x =>
    fn p (self, x)))
        (by simp only [Scalar2FootprintContract]; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).propBinder)
  · have clause := Proof.Core.body_type.admissible
        (fun fn => Val2FootprintContract W names (fn))
        (by simp only [Val2FootprintContract]; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).bodyType)
  · have clause := Proof.Core.conv_unit.admissible
        (fun fn => Scalar2FootprintContract W names (fn))
        (by simp only [Scalar2FootprintContract]; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).unit)

/-- Typing body cases use only their simultaneous prefix clauses, memo certificates and conversion's prefix clause. -/
theorem typing_footprint_body_cases {W names fs} (ih : CoreSpec W names fs)
    (foot : TypingFootprints W names fs)
    (memos : ∀ G Δ en, Inv W G Δ names en → MemoPrefixes W (Rd.ofEngine names en))
    (named : NamedEmptyBT W names) (key : KeyEnvBT W names)
    (keyPrefix : NeedsBE.KeyEnvPrefixSpec W names) (headValue : ProjectionHeadValueBT W names)
    (neutralApp : NeutralAppBT W names)
    (whnf : ValFootprintContract W names (Proof.Core.whnf fs))
    (conv : Scalar2FootprintContract W names (Proof.Core.conv_types fs)) :
    TypingFootprints W names (Proof.Core.body fs) where
  instantiate := instantiate_footprint_body W names fs ih.eval_footprint foot.infer
  infer := infer_footprint_body ih memos named key keyPrefix foot.value foot.checked foot.string foot.inferClosure
  inferClosure := infer_closure_footprint_body foot.inferCompound
  inferCompound := infer_compound_footprint_body ih foot.infer ih.sort_level_footprint conv
    foot.inferLoop foot.projection foot.inferLamBinder foot.inferPiBinder
  inferLoop := infer_compound_loop_footprint_body W names fs ih (unusedValue_of_invBT W names)
    foot.tyPi foot.piApply foot.argument foot.inferLoop
  inferLamBinder := infer_compound_closure_footprint_body W names fs foot.infer
  inferPiBinder := fun check => infer_compound_closure_1_footprint_body ih foot.infer ih.sort_level_footprint check
  checked := by
    intro self v out call G Δ a inv read below usable n prefixes within
    exact (checked_type_prefix_body W names fs ih
      (valuePrefix_of_footprint memos ih.checked_type_closure_call_once foot.checkedClosure)
      self v out call G Δ a inv read below usable (memos G Δ self inv) n prefixes within).1
  checkedClosure := checked_type_closure_footprint_body ih foot.infer foot.value foot.checked foot.string
    (foot.spine true) foot.checkedLamBinder foot.checkedPiBinder foot.checkedTypeBinder
  checkedLamBinder := checked_type_closure_closure_footprint_body W names fs foot.infer
  checkedPiBinder := checked_type_closure_closure_1_footprint_body ih foot.infer ih.sort_level_footprint
  checkedTypeBinder := checked_type_closure_closure_2_footprint_body ih foot.instantiate foot.checked ih.sort_level_footprint
  value := value_type_footprint_body W names fs ih named memos foot.valueClosure foot.level foot.string
  valueClosure := foot.spine false
  string := string_type_footprint_body W names fs ih named foot.checked conv
  tyPi := ty_pi_footprint_body ih whnf
  piApply := pi_apply_footprint_body foot.instantiate
  argument := check_argument_footprint_body ih foot.infer conv
  projection := projection_type_footprint_body W names fs ih whnf foot.prop foot.projectionParams
  projectionParams := projection_type_loop0_footprint_body W names fs ih foot.tyPi foot.piApply
    foot.projectionFields foot.projectionParams
  projectionFields := projection_type_loop0_loop0_footprint_body W names fs ih (unusedValue_of_invBT W names)
    foot.tyPi foot.piApply foot.prop foot.projectionFields
  spine := spine_type_footprint_body ih headValue foot.spineLoop
  spineLoop := spine_type_loop_footprint_body ih neutralApp foot.tyPi foot.piApply foot.checked conv
    foot.projection foot.spineLoop
  level := type_level_footprint_body foot.levelClosure
  levelClosure := type_level_closure_footprint_body ih whnf foot.value ih.sort_level_footprint foot.level foot.levelBinder
  levelBinder := type_level_closure_closure_footprint_body ih foot.instantiate foot.level
  prop := is_prop_type_footprint_body ih whnf foot.propClosure
  propClosure := is_prop_type_closure_footprint_body ih foot.value ih.sort_level_footprint foot.propBinder
  propBinder := is_prop_type_binder_footprint_body ih foot.instantiate foot.prop
  bodyType := body_type_footprint_body foot.infer
  unit := conv_unit_footprint_body ih foot.value whnf conv

end Kernel.Proof.Nbe
