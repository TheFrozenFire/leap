import Proof.Spec.ExecutionContracts
import Proof.Spec.ExecutionCodes
import Proof.Nbe.ApplyBE

open Aeneas Aeneas.Std Result ConLeche Proof.Fixpoint

namespace Kernel.Proof.ModelConstruction
open Nbe

universe v
variable {V : Type v} {source : Reading V}

/-- Actual beta application reaches a recursive evaluator call with the same
final output, supported pushed capture and suspended body, and the existing
memo provenance. The prefix post retains the ordinary invariant and origins;
the recursive evaluator discharges the remaining callback. -/
theorem apply_beta_execution_inputs {history root W names ghost frame self function argument
    domain capture body value out fs}
    (invariant : Inv W ghost frame names self)
    (cache : EvalSupportCache history W source ghost (Rd.ofEngine names self))
    (functionRead : ReadsVal (Rd.ofEngine names self) function (.lam domain capture body))
    (argumentRead : ReadsVal (Rd.ofEngine names self) argument value)
    (functionBound : (CVal.lam domain capture body).Below frame.depth)
    (argumentBound : value.Below frame.depth)
    (functionUsable : ghost.UsableVal frame function)
    (argumentUsable : ghost.UsableVal frame argument)
    (functionSupport : Supported source
      (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.value (.lam domain capture body)))
    (argumentSupport : Supported source
      (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.value value))
    (called : Proof.Core.apply (Proof.Core.body fs) self function argument = ok out) :
    ∃ engine env, EnginePost W names ghost frame self (.Ok env, engine)
      (fun laterFrame laterGhost store actualEnv =>
        Proof.Core.eval fs engine actualEnv body = ok out ∧
        EnvRep store actualEnv (capture.push value) ∧
        (capture.push value).Below laterFrame.depth ∧ laterGhost.UsableEnv laterFrame actualEnv ∧
        TermScoped W laterFrame.termLocals.length body ∧
        Supported source
          (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.capture (capture.push value)) ∧
        Supported source
          (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.term body) ∧
        EvalSupportCache history W source laterGhost store ∧
        (laterGhost.termOrigin W laterFrame actualEnv body).Refines (ghost.pairOrigin function argument)) := by
  cases functionRead with
  | lam slot environment =>
    have parts := invariant.handles.lam_parts slot
    dsimp only [Proof.Core.apply, Proof.Core.body] at called
    obtain ⟨view, viewed, called⟩ := bind_eq_ok called
    obtain ⟨node, indexed, called⟩ := bind_eq_ok called
    have actual := view_val_slot (names := names) viewed indexed
    rw [slot] at actual
    cases actual
    obtain ⟨⟨env, engine⟩, extended, called⟩ := bind_eq_ok called
    obtain ⟨storage, ready, captured, _, _, envs, table, rfl, old, fresh, slots, returned⟩ :=
      extend_spec names self _ argument env engine capture value invariant.store.extended extended
        environment argumentRead
    obtain ⟨laterGhost, valid, ghosts, scopes, locals, values, usable, origin⟩ :=
      invariant.extend storage ready ((extend_clearable invariant.clearable extended).extended)
        old fresh slots returned (EnvRep.isSome environment) argumentRead.isSome (parts.1 _ functionUsable) argumentUsable
    have issued := storage.issued (EvaluatorIssuance.of_eq rfl rfl scopes locals rfl values rfl)
    have pairUsable := LocalOrigin.join_allows functionUsable argumentUsable
    have fromFunction : (ghost.handles.val function).Refines (ghost.pairOrigin function argument) :=
      LocalOrigin.Refines.join_left _ _
    have fromArgument : (ghost.handles.val argument).Refines (ghost.pairOrigin function argument) :=
      LocalOrigin.Refines.join_right functionUsable argumentUsable
    have recursiveOrigin :
        (laterGhost.termOrigin W frame env body).Refines (ghost.pairOrigin function argument) := by
      apply LocalOrigin.Refines.join (origin.trans (LocalOrigin.Refines.join
        (parts.1.trans fromFunction) fromArgument))
      exact termOrigin_refines pairUsable (fun free => fromFunction.ne_independent (parts.2 free))
    obtain ⟨domainSupport, captureSupport, bodySupport⟩ := functionSupport.lam_parts
    refine ⟨_, env, laterGhost, frame, ghosts, .refl _, valid, issued, fun actualEnv success => ?_⟩
    cases success
    exact ⟨called, captured, functionBound.push argumentBound, usable,
      (invariant.termScopes.closures function _ slot functionUsable).2,
      captureSupport.capture_push argumentSupport, bodySupport, cache.mono storage ghosts rfl,
      recursiveOrigin⟩

/-- The generated beta branch composes the recursive evaluator's companion
contract at its actual pushed capture. It preserves memo provenance on
errors, and on success replays the original result at every supported root
and origin-compatible frame. -/
theorem apply_beta_dependency_body {history W names ghost frame self function argument
    domain capture body value out fs}
    (evaluate : DependencyEvalSemantics history W source names (Proof.Core.eval fs))
    (invariant : Inv W ghost frame names self)
    (cache : EvalSupportCache history W source ghost (Rd.ofEngine names self))
    (functionRead : ReadsVal (Rd.ofEngine names self) function (.lam domain capture body))
    (argumentRead : ReadsVal (Rd.ofEngine names self) argument value)
    (functionBound : (CVal.lam domain capture body).Below frame.depth)
    (argumentBound : value.Below frame.depth)
    (functionUsable : ghost.UsableVal frame function)
    (argumentUsable : ghost.UsableVal frame argument)
    (called : Proof.Core.apply (Proof.Core.body fs) self function argument = ok out) :
    DependencyEnginePost history W source names ghost frame self out
      (fun laterFrame laterGhost =>
        ValOut (fun k => (CVal.lam domain capture body).Below k ∧ value.Below k)
          (ghost.pairOrigin function argument)
          (fun replay result =>
            Derives W replay (.apply (.lam domain capture body) value result) ∧
            ∀ root,
              Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n)
                (.frame replay) →
              Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n)
                (.value (.lam domain capture body)) →
              Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n)
                (.value value) →
              DependencyDerives history root W source replay
                (.apply (.lam domain capture body) value result)) laterFrame laterGhost) := by
  cases functionRead with
  | lam slot environment =>
    have parts := invariant.handles.lam_parts slot
    dsimp only [Proof.Core.apply, Proof.Core.body] at called
    obtain ⟨view, viewed, called⟩ := bind_eq_ok called
    obtain ⟨node, indexed, called⟩ := bind_eq_ok called
    have actual := view_val_slot (names := names) viewed indexed
    rw [slot] at actual
    cases actual
    obtain ⟨⟨env, engine⟩, extended, called⟩ := bind_eq_ok called
    obtain ⟨storage, ready, captured, _, _, envs, table, rfl, old, fresh, slots, returned⟩ :=
      extend_spec names self _ argument env engine capture value invariant.store.extended extended
        environment argumentRead
    obtain ⟨extendedGhost, valid, ghosts, scopes, locals, values, usable, origin⟩ :=
      invariant.extend storage ready ((extend_clearable invariant.clearable extended).extended)
        old fresh slots returned (EnvRep.isSome environment) argumentRead.isSome
        (parts.1 _ functionUsable) argumentUsable
    have issued := storage.issued (EvaluatorIssuance.of_eq rfl rfl scopes locals rfl values rfl)
    have pairUsable := LocalOrigin.join_allows functionUsable argumentUsable
    have fromFunction : (ghost.handles.val function).Refines (ghost.pairOrigin function argument) :=
      LocalOrigin.Refines.join_left _ _
    have fromArgument : (ghost.handles.val argument).Refines (ghost.pairOrigin function argument) :=
      LocalOrigin.Refines.join_right functionUsable argumentUsable
    have recursiveOrigin :
        (extendedGhost.termOrigin W frame env body).Refines (ghost.pairOrigin function argument) := by
      apply LocalOrigin.Refines.join (origin.trans (LocalOrigin.Refines.join
        (parts.1.trans fromFunction) fromArgument))
      exact termOrigin_refines pairUsable (fun free => fromFunction.ne_independent (parts.2 free))
    obtain ⟨laterGhost, laterFrame, recursiveGhosts, frames, finalInvariant, recursiveStorage,
      finalCache, flow, post⟩ := evaluate _ env body out called extendedGhost frame
        (capture.push value) valid (cache.mono storage ghosts rfl) captured
        (functionBound.push argumentBound) usable
        (invariant.termScopes.closures function _ slot functionUsable).2
    refine ⟨laterGhost, laterFrame, ghosts.trans recursiveGhosts issued, frames, finalInvariant,
      issued.trans recursiveStorage, finalCache, flow, fun handle success => ?_⟩
    obtain ⟨result, represented, bounded, resultOrigin, ordinary, dependency⟩ := post handle success
    refine ⟨result, represented, fun k bound => bounded k (bound.1.push bound.2),
      resultOrigin.trans recursiveOrigin, ?_⟩
    intro replay current permitted parameters scope
    have recursivePermitted := recursiveOrigin replay permitted
    refine ⟨.beta (ordinary replay current recursivePermitted), ?_⟩
    intro root frameSupport functionSupport argumentSupport
    obtain ⟨_, captureSupport, bodySupport⟩ := functionSupport.lam_parts
    exact scoped_beta functionSupport argumentSupport
      (dependency root replay current recursivePermitted frameSupport
        (captureSupport.capture_push argumentSupport) bodySupport)

end Kernel.Proof.ModelConstruction
