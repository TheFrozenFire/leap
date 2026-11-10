import Proof.Spec.ExecutionMemo
import Proof.Spec.ExecutionFrameSupport
import Proof.Nbe.GuardBE

open Aeneas Aeneas.Std Result ConLeche Proof.Fixpoint

namespace Kernel.Proof.ModelConstruction
open Nbe

universe v
variable {V : Type v} {source : Reading V}

/-- An execution postcondition with evaluation-memo provenance on the same
output ghost as the ordinary invariant. The cache is retained on Rust error
as well as success, so a caller can continue after a failed check. Frame
support flows from the input frame to the same actual output frame. -/
def DependencyEnginePost (history : Spec.DeclHistory) (W : World) (source : Reading V)
    (names : verified_arena.Arena env.NameKey) (ghost : Ghost) (frame : Ctx)
    (self : nbe.Engine) {α : Type} (out : core.result.Result α nbe.Failure × nbe.Engine)
    (post : Ctx → Ghost → Rd → α → Prop) : Prop :=
  ∃ laterGhost laterFrame,
    GhostExtends ghost laterGhost (Rd.ofEngine names self) ∧ FrameGrows frame laterFrame ∧
    Inv W laterGhost laterFrame names out.2 ∧
    EngineExtends ghost laterGhost (Rd.ofEngine names self) (Rd.ofEngine names out.2) ∧
    EvalSupportCache history W source laterGhost (Rd.ofEngine names out.2) ∧
    DependencyFrameFlow history source frame laterFrame ∧
    ∀ value, out.1 = .Ok value → post laterFrame laterGhost (Rd.ofEngine names out.2) value

/-- Forgetting companion memo provenance retains the ordinary execution post. -/
theorem DependencyEnginePost.forget {history W names ghost frame self α}
    {out : core.result.Result α nbe.Failure × nbe.Engine} {post}
    (execution : DependencyEnginePost history W source names ghost frame self out post) :
    EnginePost W names ghost frame self out post := by
  obtain ⟨laterGhost, laterFrame, ghosts, frames, invariant, storage, _, _, result⟩ := execution
  exact ⟨laterGhost, laterFrame, ghosts, frames, invariant, storage, result⟩

/-- The actual evaluation result, with ordinary and dependency-scoped replay
at the same origin and local table. -/
def DependencyEvalOut (history : Spec.DeclHistory) (W : World) (source : Reading V)
    (capture : CEnv) (term : U32) (origin : LocalOrigin)
    (ghost : Ghost) (store : Rd) (handle : nbe.V) : Prop :=
  ∃ result, ReadsVal store handle result ∧ ScopedBy capture.Below result ∧
    UsableBy origin (ghost.handles.val handle) ∧
    EvalEvidence W ghost.locals origin capture term result ∧
    DependencyEvalEvidence history W source ghost.locals origin capture term result

/-- The recursive evaluator's companion contract. A successful result keeps
its actual reading, ordinary replay, bounds and origin, and a support
transformer for every declaration root. This is an induction contract, not
an assumption on accepted histories. -/
def DependencyEvalSemantics (history : Spec.DeclHistory) (W : World) (source : Reading V)
    (names : verified_arena.Arena env.NameKey)
    (evaluate : nbe.Engine → nbe.EnvId → U32 →
      Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self env term out, evaluate self env term = ok out →
    ∀ ghost frame capture, Inv W ghost frame names self →
      EvalSupportCache history W source ghost (Rd.ofEngine names self) →
      EnvRep (Rd.ofEngine names self) env capture → capture.Below frame.depth →
      ghost.UsableEnv frame env → TermScoped W frame.termLocals.length term →
      DependencyEnginePost history W source names ghost frame self out
        (fun _ => DependencyEvalOut history W source capture term (ghost.termOrigin W frame env term))

/-- The optimized let evaluator's induction contract retains the complete
source let, including its discarded type annotation, for every replay root. -/
def DependencyLetSemantics (history : Spec.DeclHistory) (W : World) (source : Reading V)
    (names : verified_arena.Arena env.NameKey)
    (evaluate : nbe.Engine → nbe.EnvId → U32 → U32 →
      Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self env value body out, evaluate self env value body = ok out →
    ∀ ghost frame capture term type, Inv W ghost frame names self →
      EvalSupportCache history W source ghost (Rd.ofEngine names self) →
      EnvRep (Rd.ofEngine names self) env capture → capture.Below frame.depth →
      ghost.UsableEnv frame env → TermScoped W frame.termLocals.length term →
      W.node term = some (.Let type value body) →
      DependencyEnginePost history W source names ghost frame self out
        (fun _ => DependencyEvalOut history W source capture term (ghost.termOrigin W frame env term))

/-- Lazy local lookup retains the ordinary local reading and the companion
cache through evaluation of its annotation and joint local allocation. -/
def DependencyLocalSemantics (history : Spec.DeclHistory) (W : World) (source : Reading V)
    (names : verified_arena.Arena env.NameKey)
    (lookup : nbe.Engine → U32 → Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self index out, lookup self index = ok out →
    ∀ ghost frame, Inv W ghost frame names self →
      EvalSupportCache history W source ghost (Rd.ofEngine names self) →
      DependencyEnginePost history W source names ghost frame self out
        (fun laterFrame laterGhost => ValOut (fun _ => True) (.dependent frame.context)
          (fun replay result => ∃ entry, replay.locals index.val = some entry ∧
            result = entry.code index.val) laterFrame laterGhost)

/-- A recursion guard preserves both replay transformers and the companion
memo invariant, including its early-error branch. -/
theorem guarded_dependency_eval_contract {history W names T}
    (fn : core.ops.function.FnOnce T nbe.Engine
      (core.result.Result nbe.V nbe.Failure × nbe.Engine))
    (capture : nbe.EnvId → U32 → T)
    (callback : DependencyEvalSemantics history W source names
      (fun self env term => fn.call_once (capture env term) self)) :
    DependencyEvalSemantics history W source names
      (fun self env term => nbe.Engine.guarded fn self (capture env term)) := by
  intro self env term out called ghost frame substitution invariant cache represented below usable termScope
  unfold nbe.Engine.guarded at called
  obtain ⟨depth, _, called⟩ := bind_eq_ok called
  split at called
  · obtain ⟨depth', _, called⟩ := bind_eq_ok called
    obtain ⟨_, _, called⟩ := bind_eq_ok called
    obtain ⟨_, _, called⟩ := bind_eq_ok called
    cases Result.ok_injective called
    exact ⟨ghost, frame, .refl _ _, .refl _, invariant.recursionDepth depth', .refl _,
      cache, .refl _ _ _, fun _ success => by cases success⟩
  · obtain ⟨⟨result, engine⟩, invoked, called⟩ := bind_eq_ok called
    obtain ⟨laterGhost, laterFrame, ghosts, frames, valid, storage, laterCache, flow, post⟩ :=
      callback { self with depth } env term _ invoked ghost frame substitution
        (invariant.recursionDepth depth) cache represented below usable termScope
    obtain ⟨depth', _, called⟩ := bind_eq_ok called
    cases Result.ok_injective called
    exact ⟨laterGhost, laterFrame, ghosts, frames, valid.recursionDepth depth', storage,
      laterCache, flow, post⟩

end Kernel.Proof.ModelConstruction
