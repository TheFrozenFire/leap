import Layered.Stateful.EvalPollSimArbitrary
import Layered.Stateful.EngineKeyFrame
import Layered.Stateful.EngineNamesCore
import Layered.Stateful.EvalPollSim
import Layered.Stateful.Flush
import LeapRefinement.Host.Twin.Bodies.L014_0
import LeapRefinement.Host.Twin.Bodies.L015_1
import LeapRefinement.Host.Twin.Bodies.L017_1
import LeapRefinement.Host.Twin.Bodies.L018_1
import LeapRefinement.Transfer.Twin.NbeViewImpl

/-!
# Step 4 Worker Pre-Verdict Physical Run Theorems (`EvalPollSimWorkerSpecs`)

Public theorem heads and run-bound helper for the eight pre-verdict `nbe.Engine`
calls made by `WorkerTypedP`, `nbe.diagnostic.exception_loop0`, and `Checker.reduce` through
`weak_head`. The M4 worker and query proofs apply these theorems directly.

1. `nbe.Engine.eval` (`engine_eval_worker_phys_runP` — expression bound recovered from the run)
2. `nbe.Engine.infer` (`engine_infer_worker_phys_runP`)
3. `nbe.Engine.conv_types` (`engine_conv_types_worker_phys_runP` — not `defeq`)
4. `nbe.Engine.quote` (`engine_quote_worker_phys_runP` in `WorkerVerdictPhysP` — `TermsPrefix`,
   `scope.strs` preserved, quoted expression bound on `.Ok`)
5. `nbe.Engine.check_telescope` (`engine_check_telescope_worker_phys_runP` in `WorkerPhysWiringP`)
6. `nbe.Engine.check_value` (`engine_check_value_worker_phys_runP` in `WorkerPhysWiringP`)
7. `nbe.Engine.ty_value` (`engine_ty_value_worker_phys_runP` — split `.Value` identity vs `.Term`
   delegating directly to `engine_eval_worker_phys_runP`)
8. `nbe.Engine.whnf` (`engine_whnf_worker_phys_runP` — weak-head reduction for `Checker.reduce`)

Design invariants:
- **Interner-free worker names (`WorkerEngineNamesOK`)**: mirrors `EngineNamesOK`
  except `keys : FlushNameKeysOK en.env` (`Flush.lean:23-34`) in place of `NameKeysOK en.env`,
  because checking snapshots leave `name_intern` empty. Signed `EnginePhysRunPost` is preserved
  unchanged alongside the interner-free implication, `EvalTransferWF en'`, and `NamesKey.of en' = NamesKey.of en`.
- **No blanket `nbe.V` slot bound on `.Ok`**: `eval` of `Sort 0` returns `s.prop_val` without a
  `vals` bounds check (`nbe.rs:3152-3154`) and `lookup` returns `node.value` (`nbe.rs:1511`).
  Value/environment handle bounds come from `Inv` + `ReadsVal`/`EnvRep` on the same `WorkerTypedP` subrun.
- **No `ErrorImportP` / `ErrorPhysOK` / `TermStringsUtf8` coupling**: `quote` preserves `scope.strs`,
  and the caller composes `ErrorImportP.error_attach_phys_frameP` across `nbe.diagnostic.verdict`.
- **Unconditional on `.Ok`/`.Err` with no `AllFalsePolls`**: each theorem holds on any returning run
  over a legal cursor `used` (covering both normal and cancelled exits).
- **Direct theorem heads (no `…Spec` hypothesis passing)**: callers apply these
  eight theorems directly so the proof audit tracks the open supplier dependency.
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

/-- Shared both-exit postcondition for the eight pre-verdict worker physical run frames:
keeps signed `EnginePhysRunPost` unchanged and adds the interner-free `WorkerEngineNamesOK`
implication, `EvalTransferWF en'`, and `NamesKey.of en' = NamesKey.of en`. -/
def WorkerEnginePhysRunPost (rows : U32 → Option env.Decl) (en en' : nbe.Engine) : Prop :=
  EnginePhysRunPost rows en en' ∧
  (WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows en') ∧
  EvalTransferWF en' ∧
  NamesKey.of en' = NamesKey.of en

/-! ### 2. Proved run-form expression bound supplier for `eval` -/

/-- A returning run of `nbe.Engine.eval en env1 e` on a legal cursor reads the packed node for `e`
before polling. The node read gives the expression bound on both success and failure. -/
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

/-! ### 3. Pre-verdict worker physical run theorems -/

section WorkerSteps
open Layered.Stateful.EvalPollSim.WF
open Layered.Stateful.EvalPollSim.L014
open Leap.Host.Twin.Body.Kernel.nbe
open Lean Meta Elab Term

-- Use the generated source frame's input and output predicates on the Twin tuple.
-- The Twin run supplies the execution evidence. A source evaluation equation would
-- exclude arbitrary poll replies, so retain only the obligations following it.
private meta def workerPredicate (owner kind : Name) (x out : Expr) : MetaM Expr := do
  let src := owner.replacePrefix `Leap.Host.Twin.Body.Kernel `Kernel
  let getter := `Proof.Core ++ src.replacePrefix `Kernel.nbe.Engine .anonymous
  let some pred := (← getConstInfo (getter ++ kind)).value? | throwError "expected {kind} for {getter}"
  let fn := mkApp (mkConst getter) (mkConst ``Proof.Core.functions)
  let arity ← forallTelescope (← inferType fn) fun xs _ => pure xs.size
  let args ← unpackTuple x arity
  let frame := pred.bindingBody!.instantiate1 (mkConst ``Proof.Core.functions)
  withLocalDeclD frame.bindingName! frame.bindingDomain! fun context => do
    let mut body := frame.bindingBody!.instantiate1 context
    for arg in args.push out do
      unless body.isForall && (← isDefEq body.bindingDomain! (← inferType arg)) do
        throwError "unexpected argument in {getter} {kind}: {arg}"
      body := body.bindingBody!.instantiate1 arg
    unless body.isForall && body.bindingDomain!.isAppOf ``Eq && !body.bindingBody!.hasLooseBVars do
      throwError "expected equation followed by frame for {getter}"
    mkForallFVars #[context] body.bindingBody!

local elab "worker_table " kind:ident : term => do
  let fin := mkApp (mkConst ``Fin) (mkNatLit 147)
  let m ← withLocalDeclD `i fin fun i => do
    mkArrow (mkApp (mkConst ``In) i) (← mkArrow (mkApp (mkConst ``Out) i) (mkSort .zero))
      >>= fun body => mkLambdaFVars #[i] body
  buildFin147 m fun owner => do
    let idx := Lean.mkConst (owner ++ `index)
    withLocalDeclD `x (← whnf (mkApp (mkConst ``In) idx)) fun x => do
    withLocalDeclD `out (← whnf (mkApp (mkConst ``Out) idx)) fun out => do
      mkLambdaFVars #[x, out] (← workerPredicate owner kind.getId x out)

private def workerPhys : (i : Fin 147) → In i → Out i → Prop := worker_table phys_frame
private def workerNames : (i : Fin 147) → In i → Out i → Prop := worker_table names_frame
private def workerKey : (i : Fin 147) → In i → Out i → Prop := worker_table key_frame

open ArbL014 RecL014

-- Prefix consumption and the fixed fields let the next call use the actual suffix.
-- The three implications preserve term handles, name bounds and the name key.
private def workerSpec (own : Option InputId) (t : term.Terms) (e : env.Environment) (c : synthetic.Context)
    (i : Fin 147) (x : In i) (q : Cursor pureSignature) (w : Out i) (rest : Cursor pureSignature) : Prop :=
  (∃ pre, q = pre ++ rest) ∧
    (AllReplies (LegalReply pureClosures own) q → L014InTEUC t e c i x →
      L014OutTEUC t e c i w ∧ workerPhys i x w ∧ workerNames i x w ∧ workerKey i x w)

private theorem worker_step {own : Option InputId} {t : term.Terms} {e : env.Environment}
    {c : synthetic.Context} {i : Fin 147} {x : In i}
    (teuc : MBodySpec (L014TEUCSpec own t e c) (L014TEUCSpec own t e c i x) (members i x))
    (step : MBodySpec (workerSpec own t e c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → L014InTEUC t e c i x →
        workerPhys i x out ∧ workerNames i x out ∧ workerKey i x out) (members i x)) :
    MBodySpec (workerSpec own t e c) (workerSpec own t e c i x) (members i x) := by
  intro calls ih q out rest run
  have post := teuc calls
    (fun j y a w b call => ⟨(ih j y a w b call).1, fun l r => ((ih j y a w b call).2 l r).1⟩)
    q out rest run
  exact ⟨post.1, fun l r => ⟨post.2 l r, step calls ih q out rest run l r⟩⟩

local macro "return_worker " ih:ident legal:ident ready:ident run:ident : tactic =>
  `(tactic| (
    have child := ($ih _ _ _ _ _ (MBody.evalWith_call_ok $run)).2 $legal
    have post := child (by
      repeat' first | exact $ready.1 | exact $ready.1.2.1 | exact $ready.1.2.2.1 | exact trivial | constructor)
    refine ⟨?_, ?_, ?_⟩
    · first | exact fun t ht h => post.2.1 t ht h
            | exact fun t ht h _ => post.2.1 t ht h
    · first | exact fun c ht hk h => post.2.2.1 c ht hk h
            | exact fun c ht hk h => post.2.2.1 c ht hk h h.2.1
    · first | exact fun k h => post.2.2.2 k h
            | exact fun k h => post.2.2.2 k h (congrArg Prod.fst h) (congrArg (fun x => x.2.2.1) h)))

local macro "worker_member " fn:ident " (" args:ident,* ") " ih:ident legal:ident ready:ident run:ident
    " => " body:tacticSeq : command => do
  let idx := mkIdent (fn.getId ++ `index)
  let mem := mkIdent (fn.getId ++ `member)
  let step := mkIdent (`Worker ++ fn.getId)
  let frame := mkIdent (`ArbL014.Teuc ++ fn.getId)
  `(private theorem $step (own : Option InputId) (t : term.Terms) (e : env.Environment)
      (c : synthetic.Context) (hst : StaticTransferWF t e) (x : In $idx) :
      MBodySpec (workerSpec own t e c) (workerSpec own t e c $idx x) (members $idx x) := by
    apply worker_step ($frame own t e c hst x)
    intro calls $ih q out rest $run $legal $ready
    rcases x with ⟨$[$args],*⟩
    rw [show members $idx = $mem from member_eq% $idx] at $run:ident
    unfold $mem at $run:ident
    ($body:tacticSeq))

worker_member Engine.eval_let (en, env1, value, body) ih legal ready run =>
  return_worker ih legal ready run

worker_member Engine.apply_many (en, f, args) ih legal ready run =>
  return_worker ih legal ready run

worker_member Engine.nat_from_whnf (en, v) ih legal ready run =>
  return_worker ih legal ready run

worker_member Engine.eval_lam_args (en, env1, args, i, lenv, first, body) ih legal ready run =>
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  return_worker ih legal ready run

worker_member Engine.increment_operand (en, root, add, one) ih legal ready run =>
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  return_worker ih legal ready run

worker_member Engine.ty_value (en, ty) ih legal ready run =>
  cases ty with
  | Value _ =>
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    exact ⟨fun _ _ h _ => ⟨trivial, h⟩, fun _ _ _ h => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩
  | Term _ _ => return_worker ih legal ready run

worker_member Engine.pi_domain (en, pi) ih legal ready run =>
  cases pi <;> return_worker ih legal ready run

local macro "quiet_worker " run:ident : tactic =>
  `(tactic| (
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok $run
    cases Result.ok_injective finish
    exact ⟨fun _ _ h => ⟨trivial, h⟩, fun _ _ _ h => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩))

worker_member Engine.conv_types (en, left, right) ih legal ready run =>
  obtain ⟨equal, _, run⟩ := bind_lift_ok run
  by_cases same : equal = true
  · replace run := (evalWith_dite_pos same).symm.trans run
    quiet_worker run
  · replace run := (evalWith_dite_neg same).symm.trans run
    return_worker ih legal ready run

worker_member Engine.apply_spine (en, v, sp) ih legal ready run =>
  by_cases empty : sp = 0#u32
  · replace run := (evalWith_dite_pos empty).symm.trans run
    quiet_worker run
  · replace run := (evalWith_dite_neg empty).symm.trans run
    iterate 4 obtain ⟨_, _, run⟩ := bind_lift_ok run
    return_worker ih legal ready run

worker_member Engine.eval_under_args (en, env1, args, body) ih legal ready run =>
  obtain ⟨⟨r, next, _, _⟩, mid, step, run⟩ := bind_call_ok run
  obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
  cases Result.ok_injective finish
  have p := (ih _ _ _ _ _ step).2 legal ⟨ready.1, trivial, trivial, trivial, trivial⟩
  exact ⟨fun t ht h => ⟨(p.2.1 t ht h).1, (p.2.1 t ht h).2.1⟩,
    fun c ht hk h => ⟨(p.2.2.1 c ht hk h).1, (p.2.2.1 c ht hk h).2.1⟩,
    fun k h => ⟨(p.2.2.2 k h).1, (p.2.2.2 k h).2.1⟩⟩

worker_member Engine.as_nat (en, v) ih legal ready run =>
  obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_call_ok run
  have first := ih _ _ _ _ _ step
  have p := first.2 legal ready
  cases r with
  | Err _ =>
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    exact ⟨fun t ht h => ⟨trivial, (p.2.1 t ht h).2⟩,
      fun c ht hk h => ⟨trivial, (p.2.2.1 c ht hk h).2⟩,
      fun k h => ⟨trivial, (p.2.2.2 k h).2⟩⟩
  | Ok _ =>
    obtain ⟨pre, cut⟩ := first.1
    have second := ih _ _ _ _ _ (MBody.evalWith_call_ok run)
    have s := second.2 (allReplies_suffix (cut ▸ legal)) ⟨p.1.2, trivial⟩
    exact ⟨fun t ht h => s.2.1 t ht (p.2.1 t ht h).2,
      fun c ht hk h => s.2.2.1 c ht hk (p.2.2.1 c ht hk h).2,
      fun k h => s.2.2.2 k (p.2.2.2 k h).2⟩

private theorem Worker.Engine.conv (own : Option InputId) (t : term.Terms) (e : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t e) (x : In Engine.conv.index) :
    MBodySpec (workerSpec own t e c) (workerSpec own t e c Engine.conv.index x)
      (members Engine.conv.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.conv own t e c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, a, b⟩
  rw [show members Engine.conv.index = Engine.conv.member from
    member_eq% Engine.conv.index] at run
  unfold Twin.Body.Kernel.nbe.Engine.conv.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨step, mid, loop, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ loop).2 legal
    ⟨ready.1, trivial, trivial, trivial, trivial, trivial, trivial, ready.1.2.1, ready.1.2.2.1⟩
  cases step with
  | inr step =>
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    rw [← Result.ok_injective finish]
    exact ⟨post.2.1, fun ctx ht hk h => post.2.2.1 ctx ht hk h h.2.1,
      fun k h => post.2.2.2 k h (congrArg Prod.fst h) (congrArg (fun x => x.2.2.1) h)⟩
  | inl step =>
    obtain ⟨en₁, _, _, visited, verdict⟩ := step
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    obtain ⟨iter, _, finish⟩ := bind_eq_ok finish
    obtain ⟨en₂, update, finish⟩ := bind_eq_ok finish
    rw [← Result.ok_injective finish]
    refine ⟨fun t ht h => ⟨trivial, nbe.Engine.conv_loop1.phys_kept t _ _ _ _ _ update ht
        (post.2.1 t ht h).1⟩, fun ctx ht hk h => ⟨trivial,
        nbe.Engine.conv_loop1.names_kept ctx _ _ _ _ _ update ht hk (post.2.2.1 ctx ht hk h h.2.1).1⟩,
      fun k h => ⟨trivial, nbe.Engine.conv_loop1.key_kept k _ _ _ _ _ update
        (post.2.2.2 k h (congrArg Prod.fst h) (congrArg (fun x => x.2.2.1) h)).1⟩⟩

private theorem Worker.Engine.whnf_walk (own : Option InputId) (t : term.Terms) (e : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t e) (x : In Engine.whnf_walk.index) :
    MBodySpec (workerSpec own t e c) (workerSpec own t e c Engine.whnf_walk.index x)
      (members Engine.whnf_walk.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.whnf_walk own t e c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, v⟩
  rw [show members Engine.whnf_walk.index = Engine.whnf_walk.member from
    member_eq% Engine.whnf_walk.index] at run
  unfold Twin.Body.Kernel.nbe.Engine.whnf_walk.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨step, mid, loop, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ loop).2 legal
    ⟨ready.1, trivial, trivial, trivial, ready.1.2.1, ready.1.2.2.1⟩
  cases step with
  | inr step =>
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    rw [← Result.ok_injective finish]
    exact ⟨post.2.1, fun ctx ht hk h => post.2.2.1 ctx ht hk h h.2.1,
      fun k h => post.2.2.2 k h (congrArg Prod.fst h) (congrArg (fun x => x.2.2.1) h)⟩
  | inl step =>
    obtain ⟨en₁, _, visited, _⟩ := step
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    obtain ⟨iter, _, finish⟩ := bind_eq_ok finish
    obtain ⟨⟨en₂, _⟩, update, finish⟩ := bind_eq_ok finish
    rw [← Result.ok_injective finish]
    refine ⟨fun t ht h => ⟨trivial, (nbe.Engine.whnf_walk_loop1.phys_kept t _ _ _ _ update ht
        (post.2.1 t ht h).1).1⟩, fun ctx ht hk h => ⟨trivial,
        (nbe.Engine.whnf_walk_loop1.names_kept ctx _ _ _ _ update ht hk (post.2.2.1 ctx ht hk h h.2.1).1).1⟩,
      fun k h => ⟨trivial, (nbe.Engine.whnf_walk_loop1.key_kept k _ _ _ _ update
        (post.2.2.2 k h (congrArg Prod.fst h) (congrArg (fun x => x.2.2.1) h)).1).1⟩⟩
private def whnfFrames (en : nbe.Engine) (v : nbe.V) (out : Out Engine.whnf.index) : Prop :=
  workerPhys Engine.whnf.index (en, v) out ∧ workerNames Engine.whnf.index (en, v) out ∧ workerKey Engine.whnf.index (en, v) out

private theorem quietFrames (en : nbe.Engine) (v : nbe.V) (r : nbe.V) :
    whnfFrames en v (.Ok r, en) :=
  ⟨fun _ _ h => ⟨trivial, h⟩, fun _ _ _ h => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩

private theorem whnf_walkFrames {en next : nbe.Engine} {v : nbe.V} {r : core.result.Result nbe.V nbe.Fail}
    (p : workerPhys Engine.whnf_walk.index ({ en with in_whnf := true }, v) (r, next) ∧
      workerNames Engine.whnf_walk.index ({ en with in_whnf := true }, v) (r, next) ∧
      workerKey Engine.whnf_walk.index ({ en with in_whnf := true }, v) (r, next)) :
    whnfFrames en v (r, { next with in_whnf := false }) :=
  ⟨fun t ht h => p.1 t ht h, fun c ht hk h => p.2.1 c ht hk h, fun k h => p.2.2 k h⟩

private theorem observe_whnfFrames {en next : nbe.Engine} {v : nbe.V} {r : core.result.Result nbe.V nbe.Fail}
    {n : U32} {size : Usize} (p : workerPhys Engine.observe_whnf.index ({ en with in_whnf := true }, v, n, size) (r, next) ∧
      workerNames Engine.observe_whnf.index ({ en with in_whnf := true }, v, n, size) (r, next) ∧
      workerKey Engine.observe_whnf.index ({ en with in_whnf := true }, v, n, size) (r, next)) :
    whnfFrames en v (r, { next with in_whnf := false }) :=
  ⟨fun t ht h => p.1 t ht h, fun c ht hk h => p.2.1 c ht hk h, fun k h => p.2.2 k h⟩

private theorem nestedPost {own : Option InputId} {t : term.Terms} {e : env.Environment}
    {c : synthetic.Context} {q rest : Cursor pureSignature} {en : nbe.Engine} {v : nbe.V}
    {out : Out Engine.whnf.index}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (ready : L014InTEUC t e c Engine.whnf.index (en, v))
    (post : workerSpec own t e c Engine.whnf_walk.index (en, v) q out rest) :
    whnfFrames en v out := by
  have p := (post.2 legal ready).2
  exact ⟨fun t ht h => p.1 t ht h, fun c ht hk h => p.2.1 c ht hk h, fun k h => p.2.2 k h⟩

private theorem walkPost {own : Option InputId} {t : term.Terms} {e : env.Environment}
    {c : synthetic.Context} {q rest : Cursor pureSignature} {en : nbe.Engine} {v : nbe.V}
    {r : core.result.Result nbe.V nbe.Fail} {next : nbe.Engine}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (ready : L014InTEUC t e c Engine.whnf.index (en, v))
    (post : workerSpec own t e c Engine.whnf_walk.index ({ en with in_whnf := true }, v) q (r, next) rest) :
    whnfFrames en v (r, { next with in_whnf := false }) := by
  have p := (post.2 legal ready).2
  exact whnf_walkFrames p

private theorem observePost {own : Option InputId} {t : term.Terms} {e : env.Environment}
    {c : synthetic.Context} {q rest : Cursor pureSignature} {en : nbe.Engine} {v : nbe.V}
    {r : core.result.Result nbe.V nbe.Fail} {next : nbe.Engine} {n : U32} {size : Usize}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (ready : L014InTEUC t e c Engine.whnf.index (en, v))
    (post : workerSpec own t e c Engine.observe_whnf.index ({ en with in_whnf := true }, v, n, size) q (r, next) rest) :
    whnfFrames en v (r, { next with in_whnf := false }) := by
  have p := (post.2 legal ⟨ready.1, trivial, trivial, trivial⟩).2
  exact observe_whnfFrames p

private theorem Worker.Engine.whnf (own : Option InputId) (t : term.Terms) (e : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t e) (x : In Engine.whnf.index) :
    MBodySpec (workerSpec own t e c) (workerSpec own t e c Engine.whnf.index x)
      (members Engine.whnf.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.whnf own t e c hst x)
  intro calls ih q out rest run legal ready
  rw [show members Engine.whnf.index = Engine.whnf.member from
    member_eq% Engine.whnf.index] at run
  rcases x with ⟨en, v⟩
  change whnfFrames en v out
  unfold Engine.whnf.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨neutral, _, run⟩ := bind_lift_ok run
  cases neutral with
  | false =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    exact quietFrames _ _ _
  | true =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨slot, _, run⟩ := bind_lift_ok run
    by_cases cached : (slot.whnf_or_domain != nbe.NONE) = true
    · obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos cached).symm.trans run)
      iterate 2 obtain ⟨_, _, finish⟩ := bind_eq_ok finish
      cases Result.ok_injective finish
      exact quietFrames _ _ _
    replace run := (evalWith_dite_neg cached).symm.trans run
    by_cases nested : en.in_whnf = true
    · exact nestedPost legal ready (ih Engine.whnf_walk.index (en, v) q out rest
        (MBody.evalWith_call_ok ((evalWith_dite_pos nested).symm.trans run)))
    replace run := (evalWith_dite_neg nested).symm.trans run
    let active := { en with in_whnf := true }
    let walk : MBody pureSignature (Fin 147) In Out (Out Engine.whnf.index) :=
      (MBody.call Engine.whnf_walk.index (active, v)).bind fun pair =>
        MBody.lift (Result.ok (pair.1, { pair.2 with in_whnf := false }))
    have walked : walk.evalWith calls walk.entry q = .ok (out, rest) →
        whnfFrames en v out := by
      intro h
      unfold walk at h
      obtain ⟨⟨r, next⟩, mid, step, h⟩ := bind_call_ok h
      obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok h
      cases Result.ok_injective finish
      exact walkPost legal ready (ih Engine.whnf_walk.index (active, v) q (r, next) rest step)
    by_cases observe : alloc.vec.Vec.len en.s.vals >= en.admission.observe_at
    case neg => exact walked ((evalWith_dite_neg observe).symm.trans run)
    replace run := (evalWith_dite_pos observe).symm.trans run
    by_cases free : core.option.Option.is_none en.probe = true
    case neg => exact walked ((evalWith_dite_neg free).symm.trans run)
    replace run := (evalWith_dite_pos free).symm.trans run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨value, _, run⟩ := bind_lift_ok run
    cases value with
    | Neutral hd _ =>
      cases hd with
      | Const n _ cls =>
        cases cls with
        | Definition =>
          obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_call_ok run
          obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
          cases Result.ok_injective finish
          exact observePost legal ready (ih Engine.observe_whnf.index (active, v, n, alloc.vec.Vec.len en.s.vals)
            q (r, next) rest step)
        | _ => exact walked run
      | _ => exact walked run
    | _ => exact walked run

-- The full and checking-snapshot key invariants each travel with the unchanged
-- environment. The name induction itself only needs their shared bounds.
private theorem worker_fixed_post {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (teuc : TEUCFrame.holds en.t en.env en.context en')
    (key : NamesKey.of en' = NamesKey.of en)
    (phys : KeepsPhys.keeps en.t en')
    (names : NamesKeyOK rows en.t (NamesKey.of en) →
      EngineNamesIn ⟨en.t, NamesKey.of en, rows⟩ en →
      EngineNamesIn ⟨en.t, NamesKey.of en, rows⟩ en') :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  have frame := engineStepFrame_of_teuc teuc
  have workers : WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows en' := by
    intro w
    have bounds : NamesKeyOK rows en.t (NamesKey.of en) :=
      ⟨w.tNames, w.envRows, w.envNames, w.known, w.ctxNames, w.params⟩
    have next := names bounds ⟨rfl, rfl, hp.frozen.1, hp.frozen.2, w.storeNames.toIn, w.failureNames⟩
    have carried : NamesKeyOK rows en'.t (NamesKey.of en') := by rw [teuc.1, key]; exact bounds
    have core : EngineNamesCore (NamesKey.of en') en' := by rw [key]; exact next.core key
    exact ⟨carried.terms, core.2.2.2.2.1, carried.envRows, carried.envNames, frame.1.symm ▸ w.keys,
      carried.known, carried.context, carried.params, core.2.2.2.2.2⟩
  refine ⟨⟨⟨EngineTermsPhysOK.of_keeps hp.terms phys, frame.2.2, frame.1, frame.2.1, ?_⟩,
    workers, evalTransferWF_of_teuc (WF.EvalTransferWF.toStatic wf) teuc, key⟩, teuc.1⟩
  intro full
  have w := workers (EngineNamesOK.toWorker full)
  exact ⟨w.tNames, w.storeNames, w.envRows, w.envNames, frame.1.symm ▸ full.keys,
    w.known, w.ctxNames, w.params, w.failureNames⟩

local macro "forward_capture " ih:ident legal:ident ready:ident run:ident : tactic =>
  `(tactic| (
    have p := ($ih _ _ _ _ _ (MBody.evalWith_call_ok $run)).2 $legal (by
      repeat' first | exact ($ready).2 | exact trivial | constructor)
    refine ⟨?_, ?_, fun k h => p.2.2.2 k h⟩
    · first | exact fun t ht h => p.2.1 t ht h
            | exact fun t ht cap h => p.2.1 t ht h cap
            | exact fun t ht cap h => p.2.1 t ht h cap.2 cap.1
    · first | exact fun c ht hk h => p.2.2.1 c ht hk h
            | exact fun c ht hk cap h => p.2.2.1 c ht hk h cap))

worker_member Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once
    (capture, en) ih legal ready run =>
  forward_capture ih legal ready run

worker_member Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once
    (capture, en) ih legal ready run =>
  forward_capture ih legal ready run

worker_member Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once
    (capture, en) ih legal ready run =>
  forward_capture ih legal ready run

worker_member Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once
    (capture, en) ih legal ready run =>
  forward_capture ih legal ready run

worker_member Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once
    (capture, en) ih legal ready run =>
  forward_capture ih legal ready run

worker_member Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once
    (capture, en) ih legal ready run =>
  forward_capture ih legal ready run

worker_member Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once
    (capture, en) ih legal ready run =>
  forward_capture ih legal ready run

worker_member Engine.conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail.call_once
    (capture, en) ih legal ready run =>
  forward_capture ih legal ready run

worker_member reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once
    (capture, en) ih legal ready run =>
  forward_capture ih legal ready run

local macro "worker_array_done " more:ident run:ident : tactic =>
  `(tactic| (
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg $more).symm.trans $run)
    first
    | obtain ⟨_, _, finish⟩ := bind_eq_ok finish
      obtain ⟨⟨_, _⟩, head, finish⟩ := bind_eq_ok finish
    | obtain ⟨⟨_, _⟩, head, finish⟩ := bind_eq_ok finish
    cases Result.ok_injective finish
    exact ⟨fun t ht h => ⟨trivial, (nbe.Engine.neutral_apply_head.phys_kept t _ _ _ _ head ht h).2⟩,
      fun c ht hk h hn => ⟨trivial, (nbe.Engine.neutral_apply_head.names_kept c _ _ _ _ head ht hk h hn).2⟩,
      fun k h => ⟨trivial, (nbe.Engine.neutral_apply_head.key_kept k _ _ _ _ head h).2⟩⟩))

local macro "worker_array_tail " ih:ident legal:ident start:ident post:ident run:ident : tactic =>
  `(tactic| (
    have p₀ := $post
    obtain ⟨_, cut⟩ := ($start).1
    obtain ⟨_, _, run⟩ := bind_lift_ok $run
    try obtain ⟨_, _, run⟩ := bind_lift_ok run
    have tail := $ih _ _ _ _ _ (MBody.evalWith_call_ok run)
    have s := tail.2 (allReplies_suffix (cut ▸ $legal))
      (by repeat' first | exact p₀.1.2 | exact trivial | constructor)
    exact ⟨fun t ht h => s.2.1 t ht (p₀.2.1 t ht h).2,
      fun c ht hk h hn => s.2.2.1 c ht hk (p₀.2.2.1 c ht hk h).2 hn,
      fun k h => s.2.2.2 k (p₀.2.2.2 k h).2⟩))

local macro "worker_array " i:ident ih:ident legal:ident ready:ident run:ident : tactic =>
  `(tactic| (
    by_cases more : $i > 0#usize
    · replace run₀ := (evalWith_dite_pos more).symm.trans $run
      obtain ⟨_, _, run⟩ := bind_lift_ok run₀
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_call_ok run
      have first := $ih _ _ _ _ _ step
      have p := first.2 $legal ⟨($ready).1, trivial, trivial⟩
      cases r with
      | Err _ =>
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
        cases Result.ok_injective finish
        exact ⟨fun t ht h => p.2.1 t ht h, fun c ht hk h _ => p.2.2.1 c ht hk h,
          fun k h => p.2.2.2 k h⟩
      | Ok _ =>
        worker_array_tail $ih $legal first p run
    · worker_array_done more $run))

worker_member Engine.eval_app_loop2 (en, env1, args, n, levels, cls, i, buf, k) ih legal ready run =>
  worker_array i ih legal ready run

worker_member Engine.eval_app_loop3 (en, env1, args, n, levels, cls, i, buf, k) ih legal ready run =>
  worker_array i ih legal ready run

worker_member Engine.eval_app_loop4 (en, env1, args, n, levels, cls, i, buf) ih legal ready run =>
  worker_array i ih legal ready run

local macro "worker_writeback " ih:ident legal:ident ready:ident run:ident : tactic =>
  `(tactic| (
    obtain ⟨⟨r, cap, _, _, back⟩, _, step, finish⟩ := bind_call_ok $run
    cases Result.ok_injective (MBody.evalWith_lift_ok finish).1
    have post := ($ih _ _ _ _ _ step).2 $legal (by
      repeat' first | exact ($ready).1 | exact trivial | constructor)
    refine ⟨?_, ?_, ?_⟩
    · intro t ht h
      have p := post.2.1 t ht h
      exact ⟨p.1, p.2.2.2.2 cap p.2.1⟩
    · intro c ht hk h
      have p := post.2.2.1 c ht hk h
      exact ⟨p.1, p.2.2.2.2 cap p.2.1⟩
    · intro k h
      have p := post.2.2.2 k h
      exact ⟨p.1, p.2.2.2.2 cap p.2.1⟩))

worker_member Engine.conv_pis (en, left, right) ih legal ready run =>
  worker_writeback ih legal ready run

worker_member Engine.conv_lambdas (en, left, right) ih legal ready run =>
  worker_writeback ih legal ready run

local macro "worker_capture_back " ih:ident legal:ident ready:ident run:ident : tactic =>
  `(tactic| (
    obtain ⟨⟨r, l, u, en⟩, _, step, finish⟩ := bind_call_ok $run
    cases Result.ok_injective (MBody.evalWith_lift_ok finish).1
    have post := ($ih _ _ _ _ _ step).2 $legal (by
      repeat' first | exact ($ready).1 | exact trivial | constructor)
    refine ⟨?_, ?_, ?_⟩
    · intro t ht h
      have p := post.2.1 t ht h
      exact ⟨p.1, p.2.2.2, fun _ _ => h, fun _ _ => h, fun _ live => live⟩
    · intro c ht hk h
      have p := post.2.2.1 c ht hk h
      exact ⟨p.1, p.2.2.2, fun _ _ => h, fun _ _ => h, fun _ live => live⟩
    · intro k h
      have p := post.2.2.2 k h
      exact ⟨p.1, p.2.2.2, fun _ _ => h, fun _ _ => h, fun _ live => live⟩))

worker_member Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut
    (cap, unitArg) ih legal ready run =>
  rcases cap with ⟨left, right, en, depth⟩
  cases unitArg
  worker_capture_back ih legal ready run

worker_member Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut
    (cap, unitArg) ih legal ready run =>
  rcases cap with ⟨left, right, en, depth⟩
  cases unitArg
  worker_capture_back ih legal ready run

private theorem worker_member_steps (own : Option InputId) (t : term.Terms) (e : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t e) (i : Fin 147) (x : In i) :
    MBodySpec (workerSpec own t e c) (workerSpec own t e c i x) (members i x) := by
  by_cases member : i = Engine.eval_let.index
  · subst i
    exact Worker.Engine.eval_let own t e c hst x
  by_cases member : i = Engine.apply_many.index
  · subst i
    exact Worker.Engine.apply_many own t e c hst x
  by_cases member : i = Engine.nat_from_whnf.index
  · subst i
    exact Worker.Engine.nat_from_whnf own t e c hst x
  by_cases member : i = Engine.eval_lam_args.index
  · subst i
    exact Worker.Engine.eval_lam_args own t e c hst x
  by_cases member : i = Engine.increment_operand.index
  · subst i
    exact Worker.Engine.increment_operand own t e c hst x
  by_cases member : i = Engine.ty_value.index
  · subst i
    exact Worker.Engine.ty_value own t e c hst x
  by_cases member : i = Engine.pi_domain.index
  · subst i
    exact Worker.Engine.pi_domain own t e c hst x
  by_cases member : i = Engine.conv_types.index
  · subst i
    exact Worker.Engine.conv_types own t e c hst x
  by_cases member : i = Engine.apply_spine.index
  · subst i
    exact Worker.Engine.apply_spine own t e c hst x
  by_cases member : i = Engine.eval_under_args.index
  · subst i
    exact Worker.Engine.eval_under_args own t e c hst x
  by_cases member : i = Engine.as_nat.index
  · subst i
    exact Worker.Engine.as_nat own t e c hst x
  by_cases member : i = Engine.conv.index
  · subst i
    exact Worker.Engine.conv own t e c hst x
  by_cases member : i = Engine.whnf_walk.index
  · subst i
    exact Worker.Engine.whnf_walk own t e c hst x
  by_cases member : i = Engine.whnf.index
  · subst i
    exact Worker.Engine.whnf own t e c hst x
  by_cases member : i = Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index
  · subst i
    exact Worker.Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once own t e c hst x
  by_cases member : i = Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index
  · subst i
    exact Worker.Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once own t e c hst x
  by_cases member : i = Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index
  · subst i
    exact Worker.Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once own t e c hst x
  by_cases member : i = Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index
  · subst i
    exact Worker.Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once own t e c hst x
  by_cases member : i = Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index
  · subst i
    exact Worker.Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once own t e c hst x
  by_cases member : i = Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index
  · subst i
    exact Worker.Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once own t e c hst x
  by_cases member : i = Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index
  · subst i
    exact Worker.Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once own t e c hst x
  by_cases member : i = Engine.conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail.call_once.index
  · subst i
    exact Worker.Engine.conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail.call_once own t e c hst x
  by_cases member : i = reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index
  · subst i
    exact Worker.reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once own t e c hst x
  by_cases member : i = Engine.eval_app_loop2.index
  · subst i
    exact Worker.Engine.eval_app_loop2 own t e c hst x
  by_cases member : i = Engine.eval_app_loop3.index
  · subst i
    exact Worker.Engine.eval_app_loop3 own t e c hst x
  by_cases member : i = Engine.eval_app_loop4.index
  · subst i
    exact Worker.Engine.eval_app_loop4 own t e c hst x
  by_cases member : i = Engine.conv_pis.index
  · subst i
    exact Worker.Engine.conv_pis own t e c hst x
  by_cases member : i = Engine.conv_lambdas.index
  · subst i
    exact Worker.Engine.conv_lambdas own t e c hst x
  by_cases member : i = Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index
  · subst i
    exact Worker.Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut own t e c hst x
  by_cases member : i = Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index
  · subst i
    exact Worker.Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut own t e c hst x
  sorry

private theorem worker_run (own : Option InputId) (t : term.Terms) (e : env.Environment) (c : synthetic.Context)
    (hst : StaticTransferWF t e)
    (i : Fin 147) (x : In i) (q : Cursor pureSignature) (w : Out i) (rest : Cursor pureSignature)
    (run : (Body.mutual members i x).eval (Body.mutual members i x).entry q = Result.ok (w, rest)) :
    workerSpec own t e c i x q w rest :=
  Body.mutual_spec (spec := workerSpec own t e c) members
    (worker_member_steps own t e c hst) i x q w rest run

end WorkerSteps

private theorem same_names_key {en en' : nbe.Engine}
    (eq : (en'.env, en'.known, en'.context, en'.params) =
      (en.env, en.known, en.context, en.params)) : NamesKey.of en' = NamesKey.of en :=
  congrArg (fun t : env.Environment × nbe.Known × synthetic.Context × alloc.vec.Vec U32 =>
    NamesKey.mk t.1 t.2.1 t.2.2.1 t.2.2.2) eq

open Leap.Host.Twin.Body.Kernel.nbe
open Layered.Stateful.EvalPollSim.WF

/-- Worker pre-verdict physical run frame for `nbe.Engine.eval en env1 e` (`stateful-layer-plan.md` §4 row 4–5).
A returning run reads the packed node for `e` before polling. The output preserves `en.t`. -/
theorem engine_eval_worker_phys_runP {own : Option InputId} {used : Cursor pureSignature}
    {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32}
    {res : core.result.Result nbe.V nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).entry used = .ok ((res, en'), [])) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  rw [Engine.eval.eq_body] at hrun
  obtain ⟨teuc, p, n, k⟩ := (worker_run own en.t en.env en.context (WF.EvalTransferWF.toStatic hwf)
    Engine.eval.index (en, env1, e) used (res, en') ([]) hrun).2 hleg
      ⟨teuc_of_evalTransferWF en hwf, trivial, trivial⟩
  exact worker_fixed_post hwf hp teuc.2
    (same_names_key (k (en.env, en.known, en.context, en.params) rfl).2)
    (p en.t hp.terms hp.keeps).2
    (fun key held => (n ⟨en.t, NamesKey.of en, rows⟩ hp.terms key held).2)

/-- Worker pre-verdict physical run frame for `nbe.Engine.infer en check1 env1 e` (`stateful-layer-plan.md` §4 row 4–5).
Leaves `en.t` unchanged; makes no
blanket `nbe.V` slot claim. -/
theorem engine_infer_worker_phys_runP {own : Option InputId} {used : Cursor pureSignature}
    {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId}
    {e : U32} {res : core.result.Result nbe.V nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.infer en check1 env1 e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.infer en check1 env1 e).entry used =
      .ok ((res, en'), [])) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  rw [Engine.infer.eq_body] at hrun
  obtain ⟨teuc, p, n, k⟩ := (worker_run own en.t en.env en.context (WF.EvalTransferWF.toStatic hwf)
    Engine.infer.index (en, check1, env1, e) used (res, en') ([]) hrun).2 hleg
      ⟨teuc_of_evalTransferWF en hwf, trivial, trivial, trivial⟩
  exact worker_fixed_post hwf hp teuc.2
    (same_names_key (k (en.env, en.known, en.context, en.params) rfl).2)
    (p en.t hp.terms hp.keeps).2
    (fun key held => (n ⟨en.t, NamesKey.of en, rows⟩ hp.terms key held).2)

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
  rw [Engine.conv_types.eq_body] at hrun
  obtain ⟨teuc, p, n, k⟩ := (worker_run own en.t en.env en.context (WF.EvalTransferWF.toStatic hwf)
    Engine.conv_types.index (en, x, y) used (res, en') ([]) hrun).2 hleg
      ⟨teuc_of_evalTransferWF en hwf, trivial, trivial⟩
  exact worker_fixed_post hwf hp teuc.2
    (same_names_key (k (en.env, en.known, en.context, en.params) rfl).2)
    (p en.t hp.terms hp.keeps).2
    (fun key held => (n ⟨en.t, NamesKey.of en, rows⟩ hp.terms key held).2)

/-- Worker physical run frame for `nbe.Engine.lam_domain en v` on an arbitrary returning legal
run. Leaves `en.t` unchanged. -/
theorem engine_lam_domain_worker_phys_runP {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {v : nbe.V} {res : core.result.Result nbe.V nbe.Fail}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain en v).entry q = .ok ((res, en'), rest)) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  rw [Engine.lam_domain.eq_body] at hrun
  obtain ⟨teuc, p, n, k⟩ := (worker_run own en.t en.env en.context
    (WF.EvalTransferWF.toStatic hwf) Engine.lam_domain.index (en, v) q (res, en') rest hrun).2 hleg
    ⟨teuc_of_evalTransferWF en hwf, trivial⟩
  exact worker_fixed_post hwf hp teuc.2
    (same_names_key (k (en.env, en.known, en.context, en.params) rfl).2)
    (p en.t hp.terms hp.keeps).2
    (fun key held => (n ⟨en.t, NamesKey.of en, rows⟩ hp.terms key held).2)

/-- Worker physical run frame for `nbe.Engine.apply en f a` on an arbitrary returning legal run.
Leaves `en.t` unchanged. -/
theorem engine_apply_worker_phys_runP {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {f a : nbe.V} {res : core.result.Result nbe.V nbe.Fail}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.apply en f a).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.apply en f a).entry q = .ok ((res, en'), rest)) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  rw [Engine.apply.eq_body] at hrun
  obtain ⟨teuc, p, n, k⟩ := (worker_run own en.t en.env en.context
    (WF.EvalTransferWF.toStatic hwf) Engine.apply.index (en, f, a) q (res, en') rest hrun).2 hleg
    ⟨teuc_of_evalTransferWF en hwf, trivial, trivial⟩
  exact worker_fixed_post hwf hp teuc.2
    (same_names_key (k (en.env, en.known, en.context, en.params) rfl).2)
    (p en.t hp.terms hp.keeps).2
    (fun key held => (n ⟨en.t, NamesKey.of en, rows⟩ hp.terms key held).2)

/-- Worker physical run frame for `nbe.Engine.instantiate en p a` on an arbitrary returning legal
run. Leaves `en.t` unchanged. -/
theorem engine_instantiate_worker_phys_runP {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {p0 a : nbe.V} {res : core.result.Result nbe.V nbe.Fail}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.instantiate en p0 a).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.instantiate en p0 a).entry q = .ok ((res, en'), rest)) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  rw [Engine.instantiate.eq_body] at hrun
  obtain ⟨teuc, p, n, k⟩ := (worker_run own en.t en.env en.context
    (WF.EvalTransferWF.toStatic hwf) Engine.instantiate.index (en, p0, a) q (res, en') rest hrun).2 hleg
    ⟨teuc_of_evalTransferWF en hwf, trivial, trivial⟩
  exact worker_fixed_post hwf hp teuc.2
    (same_names_key (k (en.env, en.known, en.context, en.params) rfl).2)
    (p en.t hp.terms hp.keeps).2
    (fun key held => (n ⟨en.t, NamesKey.of en, rows⟩ hp.terms key held).2)

/-- Worker pre-verdict physical run frame for `nbe.Engine.ty_value en ty` (`stateful-layer-plan.md` §4 row 4–5,
called by `nbe.diagnostic.exception_loop0`).
Splits `.Value` (identity) vs `.Term`, delegating `.Term` directly to
`engine_eval_worker_phys_runP` with no caller expression-bound premise and no change to `TyAt`.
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
    have hcall := hcalls Twin.Body.Kernel.nbe.Engine.eval.index (en, env1, e) _ _ _
      (MBody.evalWith_call_ok hstep)
    obtain ⟨hpost, ht⟩ := engine_eval_worker_phys_runP (rows := rows) hwf hp hleg
      (by rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.eq_body]; exact hcall)
    exact ⟨hpost, ht, fun _ hv => by cases hv⟩

/-- Worker pre-verdict physical run frame for `nbe.Engine.whnf en v` (`stateful-layer-plan.md` §4 row 4–5,
called by `Checker.reduce` → `weak_head` in `query_loop_simP`).
Leaves `en.t` unchanged; makes no blanket `nbe.V` slot claim. -/
theorem engine_whnf_worker_phys_runP {own : Option InputId} {used : Cursor pureSignature}
    {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {v : nbe.V}
    {res : core.result.Result nbe.V nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf en v).entry used = .ok ((res, en'), [])) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  rw [Engine.whnf.eq_body] at hrun
  obtain ⟨teuc, p, n, k⟩ := (worker_run own en.t en.env en.context (WF.EvalTransferWF.toStatic hwf)
    Engine.whnf.index (en, v) used (res, en') ([]) hrun).2 hleg
      ⟨teuc_of_evalTransferWF en hwf, trivial⟩
  exact worker_fixed_post hwf hp teuc.2
    (same_names_key (k (en.env, en.known, en.context, en.params) rfl).2)
    (p en.t hp.terms hp.keeps).2
    (fun key held => (n ⟨en.t, NamesKey.of en, rows⟩ hp.terms key held).2)

end Layered.Stateful.EvalPollSim
