import Proof.Nbe.EtaStructureFootprint
import Proof.Nbe.ColdFootprint
import Proof.Nbe.LambdaFootprint
import Proof.Nbe.EtaConversionFootprint
import Proof.Nbe.ProbeSpineFootprint
import Proof.Nbe.TypingFootprints

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint Lean.Order

namespace Kernel.Proof.Nbe

set_option synthInstance.maxSize 1000000000000000
set_option maxSynthPendingDepth 256
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

/-- Recursive prefix contracts proved simultaneously with the evaluator. -/
structure ConversionFootprints (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop where
  conv : Scalar2FootprintContract W names (Proof.Core.conv fs)
  closure : ConvStepFootprintContract W names (fun self x y => Proof.Core.conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFailure.call_once fs (x, y) self)
  convTypes : Scalar2FootprintContract W names (Proof.Core.conv_types fs)
  loop : ConvLoopFootprintContract W names (Proof.Core.conv_loop0 fs)
  step : ConvStepFootprintContract W names (Proof.Core.conv_step fs)
  delta : ConvStepFootprintContract W names (Proof.Core.conv_delta fs)
  cold : ConvStepFootprintContract W names (Proof.Core.conv_cold fs)
  congruent : CongruentFootprintContract W names (Proof.Core.congruent fs)
  congruentStep : CongruentFootprintContract W names (Proof.Core.congruent_step fs)
  congruentLoop : CongruentLoopFootprint W names fs
  under : UnderCongruentFootprint W names (Proof.Core.under01Boolcongruent_stepclosure fs)
  callback : CongruentCallbackFootprint W names (Proof.Core.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFailure.call_once fs)
  pis : Scalar2FootprintContract W names (Proof.Core.conv_pis fs)
  piCallback : Scalar3FootprintContract W names (fun self p q x => Proof.Core.conv_pis.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFailure.call_once fs (p, q) (self, x))
  lambdas : Scalar2FootprintContract W names (Proof.Core.conv_lambdas fs)
  lambdaCallback : Scalar3FootprintContract W names (fun self p q x => Proof.Core.conv_lambdas.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFailure.call_once fs (p, q) (self, x))
  eta : Scalar2FootprintContract W names (Proof.Core.conv_eta fs)
  etaCallback : Scalar3FootprintContract W names (fun self p q x => Proof.Core.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFailure.call_once fs (p, q) (self, x))
  structureEta : Scalar2FootprintContract W names (Proof.Core.conv_structure_eta fs)
  structureLoop : EtaCompareLoopFootprint W names fs
  spines : Scalar2FootprintContract W names (Proof.Core.conv_spines fs)
  spineLoop : ConvSpinesLoopFootprint W names (Proof.Core.conv_spines_loop1 fs)
  probe : Scalar2FootprintContract W names (Proof.Core.probe_spines fs)
  probeLoop : ProbeSpinesLoopFootprint W names (Proof.Core.probe_spines_loop1 fs)
  staticProof : StaticProofFootprintContract W names (Proof.Core.static_proof fs)
  proof : Scalar2FootprintContract W names (Proof.Core.proof_irrelevant fs)
  signature : SignatureFootprintContract W names (Proof.Core.signature fs)
  declaredSignature : DeclaredSignatureFootprintContract W names (Proof.Core.declared_signature fs)
  telescope : TelescopeFootprintContract W names (Proof.Core.telescope_signature fs)
  telescopeBinder : TelescopeBinderFootprintContract W names (Proof.Core.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFailure.call_once fs)

/-- Prefix clauses persist at limits of evaluator approximation chains. -/
theorem conversionFootprints_admissible (W : World) (names : verified_arena.Arena env.NameKey) :
    admissible (ConversionFootprints W names) := by
  intro c chain ih
  constructor
  · have clause := Proof.Core.conv.admissible
        (fun fn => Scalar2FootprintContract W names (fn))
        (by unfold Scalar2FootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).conv)
  · have clause := Proof.Core.conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFailure.call_once.admissible
        (fun fn => ConvStepFootprintContract W names (fun self x y => fn (x, y) self))
        (by unfold ConvStepFootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).closure)
  · have clause := Proof.Core.conv_types.admissible
        (fun fn => Scalar2FootprintContract W names (fn))
        (by unfold Scalar2FootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).convTypes)
  · have clause := Proof.Core.conv_loop0.admissible
        (fun fn => ConvLoopFootprintContract W names (fn))
        (by unfold ConvLoopFootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).loop)
  · have clause := Proof.Core.conv_step.admissible
        (fun fn => ConvStepFootprintContract W names (fn))
        (by unfold ConvStepFootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).step)
  · have clause := Proof.Core.conv_delta.admissible
        (fun fn => ConvStepFootprintContract W names (fn))
        (by unfold ConvStepFootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).delta)
  · have clause := Proof.Core.conv_cold.admissible
        (fun fn => ConvStepFootprintContract W names (fn))
        (by unfold ConvStepFootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).cold)
  · have clause := Proof.Core.congruent.admissible
        (fun fn => CongruentFootprintContract W names (fn))
        (by unfold CongruentFootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).congruent)
  · have clause := Proof.Core.congruent_step.admissible
        (fun fn => CongruentFootprintContract W names (fn))
        (by unfold CongruentFootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).congruentStep)
  · have clause := Proof.Core.congruent_step_loop.admissible
        (fun fn => ∀ self x y budget h sx h1 sy sx1 sy1 sx2 sy2 e1 s s1 e2 out,
    fn self x y budget h sx h1 sy sx1 sy1 sx2 sy2 e1 s s1 e2 = ok out →
    ∀ G Δ xs ys o, Inv W G Δ names self → Reads (Rd.ofEngine names self) .spine sx2 xs →
      Reads (Rd.ofEngine names self) .spine sy2 ys → xs.length = ys.length →
      CElim.BelowAll Δ.depth xs → CElim.BelowAll Δ.depth ys →
      UsableBy o (G.handles.spine sx2) → UsableBy o (G.handles.spine sy2) → o.Allows Δ →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) →
      CElim.LocalPrefixAll W n xs → CElim.LocalPrefixAll W n ys →
      LocalFootprint n self (congruentLoopEngine out) ∧
        StorePrefixInv W (Rd.ofEngine names (congruentLoopEngine out)))
        (by admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).congruentLoop)
  · have clause := Proof.Core.under01Boolcongruent_stepclosure.admissible
        (fun fn => UnderCongruentFootprint W names (fn))
        (by unfold UnderCongruentFootprint; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).under)
  · have clause := Proof.Core.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFailure.call_once.admissible
        (fun fn => CongruentCallbackFootprint W names (fn))
        (by unfold CongruentCallbackFootprint; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).callback)
  · have clause := Proof.Core.conv_pis.admissible
        (fun fn => Scalar2FootprintContract W names (fn))
        (by unfold Scalar2FootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).pis)
  · have clause := Proof.Core.conv_pis.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFailure.call_once.admissible
        (fun fn => Scalar3FootprintContract W names (fun self p q x => fn (p, q) (self, x)))
        (by unfold Scalar3FootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).piCallback)
  · have clause := Proof.Core.conv_lambdas.admissible
        (fun fn => Scalar2FootprintContract W names (fn))
        (by unfold Scalar2FootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).lambdas)
  · have clause := Proof.Core.conv_lambdas.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFailure.call_once.admissible
        (fun fn => Scalar3FootprintContract W names (fun self p q x => fn (p, q) (self, x)))
        (by unfold Scalar3FootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).lambdaCallback)
  · have clause := Proof.Core.conv_eta.admissible
        (fun fn => Scalar2FootprintContract W names (fn))
        (by unfold Scalar2FootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).eta)
  · have clause := Proof.Core.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFailure.call_once.admissible
        (fun fn => Scalar3FootprintContract W names (fun self p q x => fn (p, q) (self, x)))
        (by unfold Scalar3FootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).etaCallback)
  · have clause := Proof.Core.conv_structure_eta.admissible
        (fun fn => Scalar2FootprintContract W names (fn))
        (by unfold Scalar2FootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).structureEta)
  · have clause := Proof.Core.conv_structure_eta_loop.admissible
        (fun fn => ∀ iter self x y c sp induct params fields tx ty args e s s1 e1 s2 s3 e2 s4 s5 e3 out,
    fn iter self x y c sp induct params fields tx ty args e s s1 e1 s2 s3 e2 s4 s5 e3 = ok out →
    ∀ G Δ X vs key o, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) x X →
      ScopedBy key X → UsableBy o (G.handles.val x) → key Δ.depth → o.Allows Δ →
      ArgsIn (Rd.ofEngine names self) G key o args.data.val vs →
      iter.end = fields → vs.length = params.val + fields.val → fields.val ≤ U32.max →
      (∃ nm, Spec.CNameReads (Rd.ofEngine names self).environment induct nm) →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → X.LocalPrefix W n →
      (∀ a ∈ vs, a.LocalPrefix W n) →
      LocalFootprint n self (match out with | .inl en => en | .inr p => p.2) ∧
        StorePrefixInv W (Rd.ofEngine names (match out with | .inl en => en | .inr p => p.2)))
        (by admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).structureLoop)
  · have clause := Proof.Core.conv_spines.admissible
        (fun fn => Scalar2FootprintContract W names (fn))
        (by unfold Scalar2FootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).spines)
  · have clause := Proof.Core.conv_spines_loop1.admissible
        (fun fn => ConvSpinesLoopFootprint W names (fn))
        (by unfold ConvSpinesLoopFootprint; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).spineLoop)
  · have clause := Proof.Core.probe_spines.admissible
        (fun fn => Scalar2FootprintContract W names (fn))
        (by unfold Scalar2FootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).probe)
  · have clause := Proof.Core.probe_spines_loop1.admissible
        (fun fn => ProbeSpinesLoopFootprint W names (fn))
        (by unfold ProbeSpinesLoopFootprint; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).probeLoop)
  · have clause := Proof.Core.static_proof.admissible
        (fun fn => StaticProofFootprintContract W names (fn))
        (by unfold StaticProofFootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).staticProof)
  · have clause := Proof.Core.proof_irrelevant.admissible
        (fun fn => Scalar2FootprintContract W names (fn))
        (by unfold Scalar2FootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).proof)
  · have clause := Proof.Core.signature.admissible
        (fun fn => SignatureFootprintContract W names (fn))
        (by unfold SignatureFootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).signature)
  · have clause := Proof.Core.declared_signature.admissible
        (fun fn => DeclaredSignatureFootprintContract W names (fn))
        (by unfold DeclaredSignatureFootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).declaredSignature)
  · have clause := Proof.Core.telescope_signature.admissible
        (fun fn => TelescopeFootprintContract W names (fn))
        (by unfold TelescopeFootprintContract ScalarFootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).telescope)
  · have clause := Proof.Core.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFailure.call_once.admissible
        (fun fn => TelescopeBinderFootprintContract W names (fn))
        (by unfold TelescopeBinderFootprintContract Scalar2FootprintContract; admissible_ok_imp)
    exact clause c chain (fun fs member => (ih fs member).telescopeBinder)

/-- Conversion body cases use the recursive typing, reduction and comparison prefix clauses. -/
theorem conversion_footprint_body_cases {W names fs} (ih : CoreSpec W names fs)
    (foot : ConversionFootprints W names fs) (typing : TypingFootprints W names fs)
    (whnf : ValFootprintContract W names (Proof.Core.whnf fs))
    (step : StepFootprintContract W names (Proof.Core.step fs)) :
    ConversionFootprints W names (Proof.Core.body fs) where
  conv := conv_footprint_body foot.loop
  closure := foot.step
  convTypes := conv_types_footprint_body foot.conv
  loop := conv_loop0_footprint_body ih foot.closure foot.loop
  step := conv_step_footprint_body ih foot.lambdas foot.pis foot.spines foot.delta foot.cold
  delta := conv_delta_footprint_body ih step foot.congruent foot.spines foot.probe foot.proof foot.cold
  cold := conv_cold_footprint_body ih whnf foot.lambdas foot.eta foot.structureEta typing.unit foot.proof
  congruent := congruent_footprint_body foot.congruentStep
  congruentStep := congruent_step_footprint_body ih foot.congruent foot.under foot.congruentLoop
  congruentLoop := congruent_step_loop_footprint_body ih foot.congruent foot.congruentLoop
  under := under_congruent_footprint_body foot.callback
  callback := congruent_step_closure_footprint_body ih typing.instantiate foot.congruent
  pis := conv_pis_footprint_body ih foot.piCallback foot.conv
  piCallback := conv_pis_closure_footprint_body ih typing.instantiate foot.conv
  lambdas := conv_lambdas_footprint_body ih foot.lambdaCallback foot.conv
  lambdaCallback := conv_lambdas_closure_footprint_body ih typing.bodyType foot.conv foot.convTypes
  eta := conv_eta_footprint_body ih typing.value whnf foot.conv foot.etaCallback
  etaCallback := conv_eta_closure_footprint_body ih typing.bodyType typing.checked foot.conv foot.convTypes
  structureEta := conv_structure_eta_footprint_body W names fs ih typing.value foot.convTypes foot.structureLoop
  structureLoop := conv_structure_eta_loop_footprint_body ih foot.conv foot.structureLoop
  spines := conv_spines_footprint_body ih foot.signature foot.spineLoop
  spineLoop := conv_spines_loop1_footprint_body ih foot.conv foot.spineLoop
  probe := probe_spines_footprint_body ih foot.signature foot.probeLoop foot.spines
  probeLoop := probe_spines_loop1_footprint_body ih foot.conv foot.probeLoop
  staticProof := static_proof_footprint_body foot.signature
  proof := proof_irrelevant_footprint_body ih foot.staticProof typing.value typing.prop foot.convTypes
  signature := signature_footprint_body ih foot.declaredSignature
  declaredSignature := declared_signature_footprint_body ih foot.telescope
  telescope := telescope_signature_footprint_body ih typing.level whnf foot.telescopeBinder
  telescopeBinder := telescope_signature_closure_footprint_body ih typing.instantiate foot.telescope

end Kernel.Proof.Nbe
