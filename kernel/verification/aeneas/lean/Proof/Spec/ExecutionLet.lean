import Proof.Spec.ExecutionContracts
import Proof.Spec.ExecutionTerms
import Proof.Nbe.Evaluation

open Aeneas Aeneas.Std Result ConLeche Proof.Fixpoint

namespace Kernel.Proof.ModelConstruction
open Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

universe v
variable {V : Type v} {source : Reading V}

/-- The generated optimized let loop composes recursive provenance on the
actual value and pushed capture, through an arbitrary further let chain.
The replay keeps discarded annotations in source support and every captured
cell, and preserves the companion cache on success and Rust error. -/
theorem eval_let_loop_dependency_body {history W names fs}
    (matching : ReadingMatches W source)
    (termsWF : Terms.TermsWF source.t source.env source.locals)
    (evaluate : DependencyEvalSemantics history W source names (Proof.Core.eval fs))
    (loop : DependencyLetSemantics history W source names
      (fun self env value body => Proof.Core.eval_let_loop fs value self env body)) :
    DependencyLetSemantics history W source names
      (fun self env value body => Proof.Core.eval_let_loop (Proof.Core.body fs) value self env body) := by
  intro self env value body out called ghost frame capture term type invariant cache
    represented below usable termScope stored
  dsimp only [Proof.Core.eval_let_loop, Proof.Core.body] at called
  obtain ⟨⟨result, valueEngine⟩, valueCall, called⟩ := bind_eq_ok called
  obtain ⟨valueGhost, valueFrame, valueGhosts, valueFrames, valueInvariant, valueStorage,
    valueCache, valueFlow, valuePost⟩ := evaluate self env value _ valueCall ghost frame capture invariant cache
      represented below usable (termScope.sub stored (by simp [nodeChildren]))
  cases result with
  | Err err =>
    cases Result.ok_injective called
    exact ⟨valueGhost, valueFrame, valueGhosts, valueFrames, valueInvariant, valueStorage,
      valueCache, valueFlow, fun _ success => by cases success⟩
  | Ok handle =>
    obtain ⟨bound, boundRead, boundBelow, boundOrigin, boundOrdinary, boundDependency⟩ := valuePost handle rfl
    have sameOrigin := valueGhosts.envOrigin represented
    have envUsable : valueGhost.UsableEnv valueFrame env := by
      change (valueGhost.handles.env env).Allows valueFrame
      rw [sameOrigin]
      exact valueFrames.allows usable
    have boundUsable : valueGhost.UsableVal valueFrame handle :=
      boundOrigin valueFrame (valueFrames.allows (LocalOrigin.join_allows usable (termOrigin_allows W frame value)))
    obtain ⟨⟨pushed, engine⟩, extended, called⟩ := bind_eq_ok called
    obtain ⟨storage, ready, captured, _, _, envs, table, rfl, old, fresh, slots, returned⟩ :=
      extend_spec names valueEngine env handle pushed engine capture bound valueInvariant.store.extended
        extended (represented.mono valueStorage) boundRead
    obtain ⟨pushedGhost, pushedInvariant, pushedGhosts, scopes, locals, values, pushedUsable, pushedOrigin⟩ :=
      valueInvariant.extend storage ready ((extend_clearable valueInvariant.clearable extended).extended)
        old fresh slots returned (EnvRep.isSome (represented.mono valueStorage)) boundRead.isSome
        envUsable boundUsable
    have pushedStorage := storage.issued (EvaluatorIssuance.of_eq rfl rfl scopes locals rfl values rfl)
    have pushedCache := valueCache.mono storage pushedGhosts rfl
    obtain ⟨view, viewed, called⟩ := bind_eq_ok called
    obtain ⟨node, indexed, called⟩ := bind_eq_ok called
    have bodyStored := pushedInvariant.world.terms view body node viewed indexed
    have valueOrigin : (ghost.termOrigin W frame env value).Refines (ghost.termOrigin W frame env term) :=
      LocalOrigin.Refines.join (LocalOrigin.Refines.join_left _ _)
        ((termOrigin_subterm (fun free => HasFree.sub stored (by simp [nodeChildren]) free)).trans
          (LocalOrigin.Refines.join_right usable (termOrigin_allows W frame term)))
    have envOrigin : (pushedGhost.handles.env pushed).Refines (ghost.termOrigin W frame env term) := by
      apply pushedOrigin.trans
      apply LocalOrigin.Refines.join
      · rw [sameOrigin]
        exact LocalOrigin.Refines.join_left _ _
      · exact boundOrigin.trans valueOrigin
    have bodyOrigin : (pushedGhost.termOrigin W valueFrame pushed body).Refines
        (ghost.termOrigin W frame env term) := by
      apply LocalOrigin.Refines.join envOrigin
      rw [valueFrames.term_origin_eq]
      exact (termOrigin_subterm (fun free => HasFree.sub stored (by simp [nodeChildren]) free)).trans
        (LocalOrigin.Refines.join_right usable (termOrigin_allows W frame term))
    have pushedBelow : (capture.push bound).Below valueFrame.depth := by
      rw [valueFrames.depth]
      exact below.push (boundBelow frame.depth below)
    have bodyScope : TermScoped W valueFrame.termLocals.length body := by
      rw [valueFrames.termLocals]
      exact termScope.sub stored (by simp [nodeChildren])
    have bodyPost : DependencyEnginePost history W source names pushedGhost valueFrame
        { valueEngine with s := { valueEngine.s with envs := envs, extended := table } } out
        (fun _ => DependencyEvalOut history W source (capture.push bound) body
          (pushedGhost.termOrigin W valueFrame pushed body)) := by
      split at called
      · exact loop _ _ _ _ out called pushedGhost valueFrame (capture.push bound) body _
          pushedInvariant pushedCache captured pushedBelow pushedUsable bodyScope bodyStored
      all_goals
        exact evaluate _ _ _ out called pushedGhost valueFrame (capture.push bound)
          pushedInvariant pushedCache captured pushedBelow pushedUsable bodyScope
    obtain ⟨laterGhost, laterFrame, ghosts, frames, valid, laterStorage, laterCache, flow, post⟩ := bodyPost
    refine ⟨laterGhost, laterFrame, valueGhosts.trans (pushedGhosts.trans ghosts pushedStorage) valueStorage,
      valueFrames.trans frames, valid, valueStorage.trans (pushedStorage.trans laterStorage), laterCache, valueFlow.trans flow,
      fun returned success => ?_⟩
    obtain ⟨result, resultRead, resultBelow, resultOrigin, resultOrdinary, resultDependency⟩ := post returned success
    have growth : LocalTable.Grows valueGhost.locals laterGhost.locals :=
      (pushedGhosts.trans ghosts pushedStorage).locals
    have valueOrdinary := (boundOrdinary.restrict valueOrigin).grow growth
    have valueDependency := (boundDependency.restrict valueOrigin).grow growth
    refine ⟨result, resultRead, fun k scopedCapture =>
      resultBelow k (scopedCapture.push (boundBelow k scopedCapture)), resultOrigin.trans bodyOrigin, ?_, ?_⟩
    · intro replay current permitted
      exact .letE stored (valueOrdinary replay current permitted)
        (resultOrdinary replay current (bodyOrigin replay permitted))
    · intro root replay current permitted frameSupport captureSupport termSupport
      have valueSupport := supported_node_child matching termsWF stored
        (child := value) (by simp [nodeChildren]) termSupport
      have bodySupport := supported_node_child matching termsWF stored
        (child := body) (by simp [nodeChildren]) termSupport
      have valueChecked := valueDependency root replay current permitted frameSupport captureSupport valueSupport
      have boundSupport := (supported_eval_parts valueChecked.formSupport).2.2
      have bodyChecked := resultDependency root replay current (bodyOrigin replay permitted) frameSupport
        (captureSupport.capture_push boundSupport) bodySupport
      exact scoped_eval_let stored captureSupport termSupport valueChecked bodyChecked

/-- The optimized let entry point delegates to the same companion loop
contract, retaining its source node and all error-state cache evidence. -/
theorem eval_let_dependency_body {history W names fs}
    (loop : DependencyLetSemantics history W source names
      (fun self env value body => Proof.Core.eval_let_loop fs value self env body)) :
    DependencyLetSemantics history W source names (Proof.Core.eval_let (Proof.Core.body fs)) := by
  intro self env value body out called
  exact loop self env value body out called

end Kernel.Proof.ModelConstruction
