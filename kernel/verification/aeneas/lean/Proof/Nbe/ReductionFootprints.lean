import Proof.Nbe.CoreFootprints
import Proof.Nbe.TypingFootprints
import Proof.Nbe.CoreApplications
import Proof.Nbe.NatConstructorBC
import Proof.Nbe.WhnfPrefix
import Proof.Nbe.StepPrefix
import Proof.Nbe.StepDispatchFootprint
import Proof.Nbe.IotaFootprint
import Proof.Nbe.QuotFootprint
import Proof.Nbe.FamilyFootprint
import Proof.Nbe.ConvActionFootprint
import Proof.Nbe.LeadingArgsBR
import Proof.Nbe.RuleSyntaxBR
import Proof.Nbe.SubstRootPrimitiveBR

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint Lean.Order

namespace Kernel.Proof.Nbe

set_option synthInstance.maxSize 1000000000000000
set_option maxSynthPendingDepth 256
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

/-- Recursive prefix contracts proved simultaneously with the evaluator. -/
structure ReductionFootprints (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop where
  whnf : ValuePrefixContract W names (Proof.Core.whnf fs)
  whnfLoop : WhnfLoopPrefixContract W names (Proof.Core.whnf_loop fs)
  step : StepPrefixContract W names (Proof.Core.step fs)
  closure : StepClosurePrefixContract W names (Proof.Core.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultOptionVFailure.call_once fs)
  iota : ConstStepFootprintContract W names (fun cls => cls = .Recursor) (Proof.Core.iota fs)
  quot : ConstStepFootprintContract W names (fun cls => cls = .QuotLift ∨ cls = .QuotInd) (Proof.Core.quot fs)
  major : MajorFootprintContract W names fs
  majorLoop : MajorLoopFootprintContract W names fs
  family : Scalar2FootprintContract W names (Proof.Core.same_family_instance fs)
  familyLoop : FamilyLoopFootprintContract W names (Proof.Core.same_family_instance_loop fs)
  k : KFootprintContract W names fs
  eta : EtaFootprintContract W names (Proof.Core.structure_eta fs)
  proofOnly : ProofOnlyFootprintContract W names (Proof.Core.proof_only_structure fs)
  proofLoop : ProofOnlyLoopFootprintContract W names (Proof.Core.proof_only_structure_loop fs)
  fields : ScalarFootprintContract W names (Proof.Core.fields_are_proofs fs)
  fieldsBinder : Scalar2FootprintContract W names (fun self p x => Proof.Core.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once fs p (self, x))

/-- Prefix clauses persist at limits of evaluator approximation chains. -/
theorem reductionFootprints_admissible (W : World) (names : verified_arena.Arena env.NameKey) :
    admissible (ReductionFootprints W names) := by
  intro c chain ih
  constructor
  · have clause := Proof.Core.whnf.admissible
        (fun fn => ValuePrefixContract W names (fn))
        (by unfold ValuePrefixContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).whnf)
  · have clause := Proof.Core.whnf_loop.admissible
        (fun fn => WhnfLoopPrefixContract W names (fn))
        (by unfold WhnfLoopPrefixContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).whnfLoop)
  · have clause := Proof.Core.step.admissible
        (fun fn => StepPrefixContract W names (fn))
        (by unfold StepPrefixContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).step)
  · have clause := Proof.Core.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultOptionVFailure.call_once.admissible
        (fun fn => StepClosurePrefixContract W names (fn))
        (by unfold StepClosurePrefixContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).closure)
  · have clause := Proof.Core.iota.admissible
        (fun fn => ConstStepFootprintContract W names (fun cls => cls = .Recursor) (fn))
        (by unfold ConstStepFootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).iota)
  · have clause := Proof.Core.quot.admissible
        (fun fn => ConstStepFootprintContract W names (fun cls => cls = .QuotLift ∨ cls = .QuotInd) (fn))
        (by unfold ConstStepFootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).quot)
  · have clause := Proof.Core.major_premise.admissible
        (fun fn => ∀ self constant levels pre out,
    fn self constant levels pre = ok out →
    ∀ G Δ us args key o, Inv W G Δ names self → (Rd.ofEngine names self).LvlsReads levels us →
      key Δ.depth → o.Allows Δ → ArgsIn (Rd.ofEngine names self) G key o pre.val args →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → (∀ a ∈ args, a.LocalPrefix W n) →
        PrefixPost W names n self out)
        (by admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).major)
  · have clause := Proof.Core.major_premise_loop.admissible
        (fun fn => ∀ iter self constant levels ty out,
    fn iter self constant levels ty = ok out →
    ∀ G Δ T args key o, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) ty T →
      ScopedBy key T → UsableBy o (G.handles.val ty) → key Δ.depth → o.Allows Δ →
      ArgsIn (Rd.ofEngine names self) G key o (iter.slice.val.drop iter.i) args →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → T.LocalPrefix W n →
        (∀ a ∈ args, a.LocalPrefix W n) →
        PrefixPost W names n self (match out with | .inl p | .inr p => p))
        (by admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).majorLoop)
  · have clause := Proof.Core.same_family_instance.admissible
        (fun fn => Scalar2FootprintContract W names (fn))
        (by unfold Scalar2FootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).family)
  · have clause := Proof.Core.same_family_instance_loop.admissible
        (fun fn => FamilyLoopFootprintContract W names (fn))
        (by unfold FamilyLoopFootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).familyLoop)
  · have clause := Proof.Core.k_constructor.admissible
        (fun fn => ∀ induct params self major out, fn self induct params major = ok out →
    ∀ G Δ m, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) major m →
      m.Below Δ.depth → G.UsableVal Δ major → ∀ n,
      StorePrefixInv W (Rd.ofEngine names self) → m.LocalPrefix W n →
      StepFootprintPost W names n self out)
        (by admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).k)
  · have clause := Proof.Core.structure_eta.admissible
        (fun fn => EtaFootprintContract W names (fn))
        (by unfold EtaFootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).eta)
  · have clause := Proof.Core.proof_only_structure.admissible
        (fun fn => ProofOnlyFootprintContract W names (fn))
        (by unfold ProofOnlyFootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).proofOnly)
  · have clause := Proof.Core.proof_only_structure_loop.admissible
        (fun fn => ProofOnlyLoopFootprintContract W names (fn))
        (by unfold ProofOnlyLoopFootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).proofLoop)
  · have clause := Proof.Core.fields_are_proofs.admissible
        (fun fn => ScalarFootprintContract W names (fn))
        (by unfold ScalarFootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).fields)
  · have clause := Proof.Core.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once.admissible
        (fun fn => Scalar2FootprintContract W names (fun self p x => fn p (self, x)))
        (by unfold Scalar2FootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).fieldsBinder)

/-- Weak-head memo certificates supply the ordinary unary footprint. -/
theorem ReductionFootprints.whnfFootprint {W names fs} (h : ReductionFootprints W names fs) :
    ValFootprintContract W names (Proof.Core.whnf fs) := by
  intro self v out call G Δ a inv read below usable n prefixes within
  exact (h.whnf self v out call G Δ a inv read below usable inv.memoPrefixes n prefixes within).1

/-- Reduction memo certificates supply the ordinary optional-reduct footprint. -/
theorem ReductionFootprints.stepFootprint {W names fs} (h : ReductionFootprints W names fs) :
    StepFootprintContract W names (Proof.Core.step fs) := by
  intro self v out call G Δ a inv read below usable n prefixes within
  obtain ⟨foot, pre, _, result⟩ := h.step self v out call G Δ a inv read below usable inv.memoPrefixes n prefixes within
  exact ⟨foot, pre, result⟩

/-- Reduction callbacks compose their recursive prefix contracts and record bounded memo writes. -/
theorem reduction_footprint_body_cases {W names fs} (ih : CoreSpec W names fs)
    (next : CoreSpec W names (Proof.Core.body fs)) (foot : ReductionFootprints W names fs)
    (core : CoreFootprints W names fs) (typing : TypingFootprints W names fs)
    (conv : Scalar2FootprintContract W names (Proof.Core.conv_types fs))
    (constant : NeedsBR.ConstantSpec W names)
    (fieldsBound : (∃ G Δ en, Inv W G Δ names en) → NeedsBR.ConstructorFieldsBound W) :
    ReductionFootprints W names (Proof.Core.body fs) where
  whnf := whnf_prefix_body W names fs ih foot.whnfLoop
  whnfLoop := whnf_loop_prefix_body W names fs ih foot.step foot.whnfLoop
  step := step_prefix_body W names fs ih foot.closure
  closure := by
    intro head sp v self out call G Δ a inv raw read below usable _ n prefixes within
    obtain ⟨footprint, pre, result⟩ := step_closure_footprint_body W names fs ih core.2.2.2.2.2.1
      foot.iota foot.quot head sp v self out call G Δ a inv raw read below usable n prefixes within
    obtain ⟨_, _, _, _, invout, _, _⟩ := next.step_closure_call_once head sp v self out call G Δ a inv raw read below usable
    exact ⟨footprint, pre, invout.memoPrefixes, result⟩
  iota := iota_footprint_body W names fs ih (NeedsBR.leadingArgs_spec W names)
    (NeedsBC.natConstructor_spec W names) (NeedsBR.substRoot_spec W names) (NeedsBR.ruleSyntax_spec W names)
    (applyMany_of_core ih) (applyElims_of_core ih) foot.k foot.eta foot.whnfFootprint foot.major typing.value
    ih.sort_level_footprint typing.checked foot.family
  quot := quot_footprint_body W names fs ih (NeedsBR.leadingArgs_spec W names) (applyMany_of_core ih)
    (applyElims_of_core ih) foot.whnfFootprint typing.checked foot.major foot.family
  major := major_premise_footprint_body W names fs ih ih.const_type_footprint foot.majorLoop
  majorLoop := major_premise_loop_footprint_body W names fs ih foot.whnfFootprint typing.instantiate foot.majorLoop
  family := same_family_instance_footprint_body W names fs ih foot.whnfFootprint foot.familyLoop
  familyLoop := same_family_instance_loop_footprint_body W names fs ih conv foot.familyLoop
  k := k_constructor_footprint_body W names fs ih constant (applyMany_of_core ih)
    typing.value foot.whnfFootprint conv
  eta := by
    intro self induct major out call G Δ m inv
    exact structure_eta_footprint_body W names fs ih constant (applyMany_of_core ih)
      (fieldsBound ⟨G, Δ, self, inv⟩) typing.value foot.whnfFootprint typing.prop foot.proofOnly core.2.2.2.2.2.2
      self induct major out call G Δ m inv
  proofOnly := proof_only_structure_footprint_body W names fs ih ih.const_type_footprint foot.proofLoop
  proofLoop := proof_only_structure_loop_footprint_body W names fs ih foot.whnfFootprint typing.instantiate foot.fields foot.proofLoop
  fields := fields_are_proofs_footprint_body W names fs ih foot.whnfFootprint typing.prop foot.fieldsBinder
  fieldsBinder := fields_are_proofs_binder_footprint_body ih typing.instantiate foot.fields

end Kernel.Proof.Nbe
