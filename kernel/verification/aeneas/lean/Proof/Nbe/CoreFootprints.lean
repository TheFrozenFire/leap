import Proof.Nbe.UnfoldFootprint
import Proof.Nbe.EtaFieldsFootprint
import Proof.Nbe.HeadFootprintBT
import Proof.Nbe.LocalStepFootprint
import Proof.Nbe.MaterializeFootprintBT
import Proof.Nbe.SortFootprintBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint Lean.Order

namespace Kernel.Proof.Nbe

set_option maxSynthPendingDepth 256
set_option synthInstance.maxSize 1000000000000000

/-- Prefix guarantees for recursive evaluator helpers, established together with the evaluator contracts. -/
def CoreFootprints (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ConstTypeFootprintContract W names (Proof.Core.const_type fs) ∧
  HeadTypeFootprintContract W names (Proof.Core.head_type fs) ∧
  HeadTypeFootprintContract W names (Proof.Core.checked_head_type fs) ∧
  TyValueFootprintContract W names fs ∧ PiDomainFootprintContract W names fs ∧
  ScalarFootprintContract W names (Proof.Core.sort_level fs) ∧
  LocalStepFootprintContract W names
    (Proof.Core.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultOptionVFailure.call_once fs) ∧
  DefinitionFootprintContract W names (Proof.Core.definition fs) ∧
  ScalarFootprintContract W names (Proof.Core.as_nat fs) ∧
  AsNatLoopFootprintContract W names (Proof.Core.as_nat_loop fs) ∧
  ConstStepFootprintContract W names (fun cls => cls = .Definition)
    (fun self n _ sp => Proof.Core.native_arithmetic fs self n sp) ∧
  UnfoldFootprintContract W names (Proof.Core.unfold fs) ∧
  EtaFieldsFootprintContract W names (Proof.Core.structure_eta_loop fs)

/-- Footprint guarantees are preserved at least upper bounds of approximation chains. -/
theorem coreFootprints_admissible (W : World) (names : verified_arena.Arena env.NameKey) :
    admissible (CoreFootprints W names) := by
  unfold CoreFootprints
  apply admissible_and
  · exact Proof.Core.const_type.admissible (ConstTypeFootprintContract W names)
      (by unfold ConstTypeFootprintContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.head_type.admissible (HeadTypeFootprintContract W names)
      (by unfold HeadTypeFootprintContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.checked_head_type.admissible (HeadTypeFootprintContract W names)
      (by unfold HeadTypeFootprintContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.ty_value.admissible
      (fun fn => ValFootprintContract W names (fun self v => fn self (.Value v)) ∧
        EvalFootprintContract W names (fun self env e => fn self (.Term env e)))
      (by
        apply admissible_and
        · unfold ValFootprintContract; admissible_ok_imp
        · unfold EvalFootprintContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.pi_domain.admissible
      (fun fn => (∀ b, EvalFootprintContract W names (fun self env d => fn self (.Term env d b))) ∧
        (∀ env b, ValFootprintContract W names (fun self p => fn self (.Closure p env b))) ∧
        ValFootprintContract W names (fun self p => fn self (.Value p)))
      (by
        apply admissible_and
        · apply admissible_pi; intro b
          unfold EvalFootprintContract; admissible_ok_imp
        apply admissible_and
        · apply admissible_pi; intro env; apply admissible_pi; intro b
          unfold ValFootprintContract; admissible_ok_imp
        · unfold ValFootprintContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.sort_level.admissible (ScalarFootprintContract W names)
      (by unfold ScalarFootprintContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultOptionVFailure.call_once.admissible
      (LocalStepFootprintContract W names)
      (by unfold LocalStepFootprintContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.definition.admissible (DefinitionFootprintContract W names)
      (by unfold DefinitionFootprintContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.as_nat.admissible (ScalarFootprintContract W names)
      (by unfold ScalarFootprintContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.as_nat_loop.admissible (AsNatLoopFootprintContract W names)
      (by unfold AsNatLoopFootprintContract ScalarFootprintContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.native_arithmetic.admissible
      (fun fn => ConstStepFootprintContract W names (fun cls => cls = .Definition)
        (fun self n _ sp => fn self n sp))
      (by unfold ConstStepFootprintContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.unfold.admissible (UnfoldFootprintContract W names)
      (by unfold UnfoldFootprintContract; admissible_ok_imp)
  exact Proof.Core.structure_eta_loop.admissible (EtaFieldsFootprintContract W names)
    (by unfold EtaFieldsFootprintContract; admissible_ok_imp)

/-- Each generated helper preserves its prefix under the simultaneous semantic and footprint hypotheses. -/
theorem core_footprint_body_cases (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) (foot : CoreFootprints W names fs)
    (root : SubstRootBT W names)
    (hsyntax : NeedsBR.DefinitionSyntaxSpec W names)
    (hnat : NeedsBR.NatSpec W names) (hnamed : NeedsBR.NamedEmptySpec W names)
    (hshift : NeedsBR.ShiftRightSpec)
    (whnf : ValFootprintContract W names (Proof.Core.whnf fs)) : CoreFootprints W names (Proof.Core.body fs) :=
  ⟨const_type_footprint_body W names fs ih root,
    head_type_footprint_body W names fs foot.1,
    checked_head_type_footprint_body W names fs foot.2.1,
    ty_value_footprint_body W names fs ih, pi_domain_footprint_body W names fs ih,
    sort_level_footprint_body W names fs whnf, local_step_footprint_body W names fs ih,
    definition_footprint_body W names fs ih root hsyntax,
    as_nat_footprint_body W names fs foot.2.2.2.2.2.2.2.2.2.1,
    as_nat_loop_footprint_body W names fs ih whnf foot.2.2.2.2.2.2.2.2.2.1,
    native_arithmetic_footprint_body W names fs ih foot.2.2.2.2.2.2.2.2.1 hnat hnamed hshift,
    unfold_footprint_body W names fs ih foot.2.2.2.2.2.2.2.2.2.2.1 foot.2.2.2.2.2.2.2.1,
    structure_eta_loop_footprint_body W names fs ih foot.2.2.2.2.2.2.2.2.2.2.2.2⟩

end Kernel.Proof.Nbe
