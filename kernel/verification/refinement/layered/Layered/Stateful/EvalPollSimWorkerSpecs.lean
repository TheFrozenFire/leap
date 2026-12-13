import Layered.Stateful.EvalPollSim
import Layered.Stateful.Flush
import LeapRefinement.Host.Twin.Bodies.L014_0
import LeapRefinement.Host.Twin.Bodies.L015_1
import LeapRefinement.Host.Twin.Bodies.L017_1
import LeapRefinement.Host.Twin.Bodies.L018_1
import LeapRefinement.Transfer.Twin.NbeViewImpl

/-!
# Step 4 Worker Pre-Verdict Physical Run Theorems (`EvalPollSimWorkerSpecs`)

Open public theorem heads and proved run-bound helpers for the seven pre-verdict `nbe.Engine`
calls made by `WorkerTypedP` (`nbe.rs:6650-6858`) and `nbe.diagnostic.exception_loop0`
(`Funs.lean:49034, 49121`), called directly by M4 worker proofs (`67025527ef`):

1. `nbe.Engine.eval` (`engine_eval_worker_phys_runP` — expression bound recovered from the run)
2. `nbe.Engine.infer` (`engine_infer_worker_phys_runP` — expression bound premise)
3. `nbe.Engine.conv_types` (`engine_conv_types_worker_phys_runP` — not `defeq`)
4. `nbe.Engine.quote` (`engine_quote_worker_phys_runP` — `TermsPrefix`, `scope.strs` preserved,
   quoted expression bound on `.Ok`)
5. `nbe.Engine.check_telescope` (`engine_check_telescope_worker_phys_runP`)
6. `nbe.Engine.check_value` (`engine_check_value_worker_phys_runP`)
7. `nbe.Engine.ty_value` (`engine_ty_value_worker_phys_runP` — split `.Value` identity vs `.Term`
   `eval`, recovering `e.val < termLen en.t.scope` from the returning run without changing `TyAt`)

Design invariants agreed with review:
- **Interner-free worker names (`WorkerEngineNamesOK`)**: mirrors `EngineNamesOK` (`EngineFrame.lean:51-61`)
  except `keys : FlushNameKeysOK en.env` (`Flush.lean:23-34`) in place of `NameKeysOK en.env`,
  because checking snapshots leave `name_intern` empty. Signed `EnginePhysRunPost` is preserved
  unchanged alongside the interner-free implication, `EvalTransferWF en'`, and `NamesKey.of en' = NamesKey.of en`.
- **No blanket `nbe.V` slot bound on `.Ok`**: `eval` of `Sort 0` returns `s.prop_val` without a
  `vals` bounds check (`nbe.rs:3152-3154`) and `lookup` returns `node.value` (`nbe.rs:1511`).
  Value/environment handle bounds come from `Inv` + `ReadsVal`/`EnvRep` on the same `WorkerTypedP` subrun.
- **No `ErrorImportP` / `ErrorPhysOK` / `TermStringsUtf8` coupling**: `quote` preserves `scope.strs`,
  and the caller composes `ErrorImportP.error_attach_phys_frameP` across `nbe.diagnostic.verdict`.
- **Unconditional on `.Ok`/`.Err` with no `AllFalsePolls`**: every spec holds on any returning run
  over a legal cursor `used` (covering both normal and cancelled exits).
- **Direct theorem heads (no `…Spec` hypothesis passing, `67025527ef`)**: callers apply these
  seven theorems directly so the proof audit tracks the open supplier dependency.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Leap.Refinement.Terms Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Host.Transfer Leap.Statement Leap.EndStatement
open Layered.Sim Layered.Terms Layered.Check Layered.Nbe.Physical
open Layered.Stateful Layered.Stateful.EvalPollSim

namespace Layered.Stateful.EvalPollSim

/-! ### 1. Interner-free worker names invariant and shared postcondition -/

/-- Interner-free physical name-boundedness for a worker checking snapshot (`FlushNameKeysOK`
instead of `NameKeysOK`, since `env.Environment.snapshot_for_checking` leaves `name_intern` empty).
Covers `TermNamesIn` (all nodes and `t.u.levels`), `StoreNamesOK` (including `lvlNames` and
`valNames`), `EnvRows`, `EnvNamesIn`, `FlushNameKeysOK`, `KnownNamesIn`, `ContextNamesIn`,
`params`, and `failureNames`. -/
structure WorkerEngineNamesOK (rows : U32 → Option env.Decl) (en : nbe.Engine) : Prop where
  tNames       : TermNamesIn en.t en.env.names
  storeNames   : StoreNamesOK en.s en.env.names
  envRows      : EnvRows en.env rows
  envNames     : EnvNamesIn rows (arenaLen en.env.names)
  keys         : FlushNameKeysOK en.env
  known        : KnownNamesIn en.known en.env.names
  ctxNames     : ContextNamesIn en.context en.env.names
  params       : ∀ p ∈ en.params.val, p.val < arenaLen en.env.names
  failureNames : ∀ f, en.failure = some f → FailureNamesOK f en.env.names

/-- Full `EngineNamesOK` immediately implies the interner-free `WorkerEngineNamesOK`. -/
theorem EngineNamesOK.toWorker {rows : U32 → Option env.Decl} {en : nbe.Engine}
    (h : EngineNamesOK rows en) : WorkerEngineNamesOK rows en where
  tNames       := h.tNames
  storeNames   := h.storeNames
  envRows      := h.envRows
  envNames     := h.envNames
  keys         := Layered.Stateful.NameKeysOK.flush h.keys
  known        := h.known
  ctxNames     := h.ctxNames
  params       := h.params
  failureNames := h.failureNames

/-- Shared both-exit postcondition for the seven pre-verdict worker physical run frames:
keeps signed `EnginePhysRunPost` unchanged and adds the interner-free `WorkerEngineNamesOK`
implication, `EvalTransferWF en'`, and `NamesKey.of en' = NamesKey.of en`. -/
def WorkerEnginePhysRunPost (rows : U32 → Option env.Decl) (en en' : nbe.Engine) : Prop :=
  EnginePhysRunPost rows en en' ∧
  (WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows en') ∧
  EvalTransferWF en' ∧
  NamesKey.of en' = NamesKey.of en

/-! ### 2. Proved run-form expression bound supplier for `eval` and `ty_value (.Term ...)` -/

/-- Run-form port of `evalBound` (`EngineFrame.lean:1549-1556`): any returning run of
`nbe.Engine.eval en env1 e` on a legal cursor `q` evaluates `Engine.view` and `View.impl.packed`
before any cancellation poll, so `e.val < termLen en.t.scope` holds on both `.Ok` and `.Err`
with no caller premise and no assumption on later polls. -/
theorem engine_eval_bound_of_run {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32} {res : core.result.Result nbe.V nbe.Fail}
    (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).entry q = .ok ((res, en'), rest)) :
    e.val < termLen en.t.scope := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.eq_body] at hrun
  obtain ⟨calls, _, hstep⟩ := Body.mutual_local_run _ hrun
  change (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.member (en, env1, e)).evalWith calls
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.member (en, env1, e)).entry q =
    .ok ((res, en'), rest) at hstep
  unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.member at hstep
  obtain ⟨view, hview, hstep⟩ := bind_lift_ok hstep
  obtain ⟨pn, _, hpn, _⟩ := bind_body_ok hstep
  have hv := nbe.Engine.view.phys_kept en.t en view hview hp.terms hp.keeps
  have hsrc := Leap.Host.Transfer.nbe.View.impl.packed_src
    (hv.1 ▸ hp.terms.store.terms.store.packed) hleg hpn
  exact hp.terms.store.terms.store.packed.some_lt (view_packed_cell hsrc hv hp.terms)

/-- Run-form expression bound for the `.Term env1 e` arm of `nbe.Engine.ty_value`: recovers
`e.val < termLen en.t.scope` from the returning run without strengthening `TyAt`. -/
theorem engine_ty_value_term_bound_of_run {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32} {res : core.result.Result nbe.V nbe.Fail}
    (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value en (.Term env1 e)).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value en (.Term env1 e)).entry q =
      .ok ((res, en'), rest)) :
    e.val < termLen en.t.scope := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.eq_body] at hrun
  obtain ⟨calls, hcalls, hstep⟩ := Body.mutual_local_run _ hrun
  change (Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.member (en, .Term env1 e)).evalWith calls
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.member (en, .Term env1 e)).entry q =
    .ok ((res, en'), rest) at hstep
  unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.member at hstep
  dsimp only at hstep
  have hcall := hcalls 31 (en, env1, e) _ _ _ (MBody.evalWith_call_ok hstep)
  exact engine_eval_bound_of_run hp hleg
    (by rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.eq_body]; exact hcall)

/-! ### 3. The seven pre-verdict worker physical run theorems -/

/-- Worker pre-verdict physical run frame for `nbe.Engine.eval en env1 e` (`stateful-layer-plan.md` §4 row 4–5).
Drops the `e.val < termLen en.t.scope` premise (supplied unconditionally from any returning run
by `engine_eval_bound_of_run`). Leaves `en.t` unchanged; makes no blanket `nbe.V` slot claim. -/
theorem engine_eval_worker_phys_runP {own : Option InputId} {used : Cursor pureSignature}
    {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32}
    {res : core.result.Result nbe.V nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).entry used = .ok ((res, en'), [])) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  sorry

/-- Worker pre-verdict physical run frame for `nbe.Engine.infer en check1 env1 e` (`stateful-layer-plan.md` §4 row 4–5).
Takes the expression bound `e.val < termLen en.t.scope`. Leaves `en.t` unchanged; makes no
blanket `nbe.V` slot claim. -/
theorem engine_infer_worker_phys_runP {own : Option InputId} {used : Cursor pureSignature}
    {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId}
    {e : U32} {res : core.result.Result nbe.V nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en) (he : e.val < termLen en.t.scope)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.infer en check1 env1 e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.infer en check1 env1 e).entry used =
      .ok ((res, en'), [])) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  sorry

/-- Worker pre-verdict physical run frame for `nbe.Engine.conv_types en x y` (`stateful-layer-plan.md` §4 row 4–5).
Leaves `en.t` unchanged. -/
theorem engine_conv_types_worker_phys_runP {own : Option InputId} {used : Cursor pureSignature}
    {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {x y : nbe.V}
    {res : core.result.Result Bool nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types en x y).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types en x y).entry used =
      .ok ((res, en'), [])) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  sorry

/-- Worker pre-verdict physical run frame for `nbe.Engine.quote en v` (`stateful-layer-plan.md` §4 row 4–5).
Preserves `TermsPrefix` (via `EnginePhysRunPost`), leaves `scope.strs` unchanged (for
`TermStringsUtf8` across `error_attach_phys_frameP`), and bounds the quoted expression on `.Ok`. -/
theorem engine_quote_worker_phys_runP {own : Option InputId} {used : Cursor pureSignature}
    {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {v : nbe.V}
    {res : core.result.Result U32 nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote en v).entry used = .ok ((res, en'), [])) :
    WorkerEnginePhysRunPost rows en en' ∧
      en'.t.scope.strs = en.t.scope.strs ∧
      (∀ e, res = .Ok e → e.val < termLen en'.t.scope) := by
  sorry

/-- Worker pre-verdict physical run frame for `nbe.Engine.check_telescope en ty` (`stateful-layer-plan.md` §4 row 4–5).
Takes `ty.val < termLen en.t.scope`. Leaves `en.t` unchanged. -/
theorem engine_check_telescope_worker_phys_runP {own : Option InputId} {used : Cursor pureSignature}
    {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {ty : U32}
    {res : core.result.Result U32 nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en) (hty : ty.val < termLen en.t.scope)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_telescope en ty).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_telescope en ty).entry used =
      .ok ((res, en'), [])) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  sorry

/-- Worker pre-verdict physical run frame for `nbe.Engine.check_value en value ty` (`stateful-layer-plan.md` §4 row 4–5).
Takes `value.val < termLen en.t.scope` and `ty.val < termLen en.t.scope`. Leaves `en.t` unchanged. -/
theorem engine_check_value_worker_phys_runP {own : Option InputId} {used : Cursor pureSignature}
    {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {value ty : U32}
    {res : core.result.Result Bool nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hval : value.val < termLen en.t.scope) (hty : ty.val < termLen en.t.scope)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_value en value ty).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_value en value ty).entry used =
      .ok ((res, en'), [])) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  sorry

/-- Worker pre-verdict physical run frame for `nbe.Engine.ty_value en ty` (`stateful-layer-plan.md` §4 row 4–5,
called by `nbe.diagnostic.exception_loop0`, `Funs.lean:49034, 49121`).
Splits `.Value` (identity) vs `.Term` (`eval`), recovering `e.val < termLen en.t.scope` from the
returning run via `engine_ty_value_term_bound_of_run` with no caller premise and no change to `TyAt`.
Leaves `en.t` unchanged; makes no blanket `nbe.V` slot claim. -/
theorem engine_ty_value_worker_phys_runP {own : Option InputId} {used : Cursor pureSignature}
    {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {ty : nbe.Ty}
    {res : core.result.Result nbe.V nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value en ty).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value en ty).entry used = .ok ((res, en'), [])) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t ∧
      (∀ v, ty = .Value v → res = .Ok v ∧ en' = en) := by
  cases ty with
  | Value v =>
    rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.eq_body] at hrun
    obtain ⟨calls, _, hstep⟩ := Body.mutual_local_run _ hrun
    change (Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.member (en, .Value v)).evalWith calls
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.member (en, .Value v)).entry used =
      .ok ((res, en'), []) at hstep
    unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.member at hstep
    dsimp only at hstep
    obtain ⟨heq, _⟩ := MBody.evalWith_lift_ok hstep
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective heq)
    exact ⟨⟨⟨hp, TermsPrefix.refl _, rfl, rfl, id⟩, id, hwf, rfl⟩, rfl,
      fun _ hv => ⟨congrArg core.result.Result.Ok (nbe.Ty.Value.inj hv), rfl⟩⟩
  | Term env1 e =>
    rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.eq_body] at hrun
    obtain ⟨calls, hcalls, hstep⟩ := Body.mutual_local_run _ hrun
    change (Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.member (en, .Term env1 e)).evalWith calls
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.member (en, .Term env1 e)).entry used =
      .ok ((res, en'), []) at hstep
    unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.member at hstep
    dsimp only at hstep
    have hcall := hcalls 31 (en, env1, e) _ _ _ (MBody.evalWith_call_ok hstep)
    obtain ⟨hpost, ht⟩ := engine_eval_worker_phys_runP (rows := rows) hwf hp hleg
      (by rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.eq_body]; exact hcall)
    exact ⟨hpost, ht, fun _ hv => by cases hv⟩

end Layered.Stateful.EvalPollSim
