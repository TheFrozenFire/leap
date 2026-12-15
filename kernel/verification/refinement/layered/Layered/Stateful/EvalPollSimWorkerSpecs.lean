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
4. `nbe.Engine.quote` (`engine_quote_worker_phys_runP` — `TermsPrefix`, `scope.strs` preserved,
   quoted expression bound on `.Ok`)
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

open Layered.Check.ModuleCodec
open scoped Model.ProofParts

/-! ### 3.5 Private quote helpers -/
section QuoteWorkerHelpers

private abbrev QuotePost (rows : U32 → Option env.Decl) (en en' : nbe.Engine) : Prop :=
  WorkerEnginePhysRunPost rows en en' ∧ en'.t.scope.strs = en.t.scope.strs

private theorem quotePost_refl {rows : U32 → Option env.Decl} {en : nbe.Engine}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en) :
    QuotePost rows en en :=
  ⟨⟨⟨hp, TermsPrefix.refl _, rfl, rfl, id⟩, id, hwf, rfl⟩, rfl⟩

private theorem quotePost_trans {rows : U32 → Option env.Decl} {a b c : nbe.Engine}
    (h1 : QuotePost rows a b) (h2 : QuotePost rows b c) :
    QuotePost rows a c :=
  ⟨⟨⟨h2.1.1.1, h1.1.1.2.1.trans h2.1.1.2.1,
     h2.1.1.2.2.1.trans h1.1.1.2.2.1, h2.1.1.2.2.2.1.trans h1.1.1.2.2.2.1,
     fun hE => h2.1.1.2.2.2.2 (h1.1.1.2.2.2.2 hE)⟩,
    fun hW => h2.1.2.1 (h1.1.2.1 hW),
    h2.1.2.2.1,
    h2.1.2.2.2.trans h1.1.2.2.2⟩,
   h2.2.trans h1.2⟩

private theorem quotePost_phys {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (h : QuotePost rows en en') : EngineTermsPhysOK en' := h.1.1.1

private theorem quotePost_prefix {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (h : QuotePost rows en en') : TermsPrefix en.t en'.t := h.1.1.2.1

private theorem quotePost_env {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (h : QuotePost rows en en') : en'.env = en.env := h.1.1.2.2.1

private theorem quotePost_ctx {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (h : QuotePost rows en en') : en'.context = en.context := h.1.1.2.2.2.1

private theorem quotePost_workerNames {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (h : QuotePost rows en en') :
    WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows en' := h.1.2.1

private theorem quotePost_wf {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (h : QuotePost rows en en') : EvalTransferWF en' := h.1.2.2.1

private theorem quotePost_key {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (h : QuotePost rows en en') : NamesKey.of en' = NamesKey.of en := h.1.2.2.2

private theorem quoteNames_toEngineNames {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (hE : EngineNamesOK rows en) (hW : WorkerEngineNamesOK rows en')
    (henv : en'.env = en.env) : EngineNamesOK rows en' where
  tNames       := hW.tNames
  storeNames   := hW.storeNames
  envRows      := hW.envRows
  envNames     := hW.envNames
  keys         := henv ▸ hE.keys
  known        := hW.known
  ctxNames     := hW.ctxNames
  params       := hW.params
  failureNames := hW.failureNames

private abbrev QuoteCore (en en' : nbe.Engine) : Prop :=
  EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t ∧ en'.env = en.env ∧
    en'.context = en.context ∧ EvalTransferWF en' ∧
    NamesKey.of en' = NamesKey.of en ∧ en'.t.scope.strs = en.t.scope.strs

private theorem quotePost_core {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (h : QuotePost rows en en') : QuoteCore en en' :=
  ⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2.1, h.1.1.2.2.2.1, h.1.2.2.1, h.1.2.2.2, h.2⟩

private abbrev QuoteAction (rows : U32 → Option env.Decl) (en en' : nbe.Engine) : Prop :=
  QuoteCore en en' ∧ (WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows en')

private theorem quoteCore_refl {en : nbe.Engine} (hwf : EvalTransferWF en)
    (hp : EngineTermsPhysOK en) : QuoteCore en en :=
  ⟨hp, TermsPrefix.refl _, rfl, rfl, hwf, rfl, rfl⟩

private theorem quoteCore_trans {a b c : nbe.Engine} (h1 : QuoteCore a b) (h2 : QuoteCore b c) :
    QuoteCore a c :=
  ⟨h2.1, h1.2.1.trans h2.2.1, h2.2.2.1.trans h1.2.2.1,
    h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2⟩

private theorem quoteAction_refl {rows : U32 → Option env.Decl} {en : nbe.Engine}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en) : QuoteAction rows en en :=
  ⟨quoteCore_refl hwf hp, id⟩

private theorem quoteAction_trans {rows : U32 → Option env.Decl} {a b c : nbe.Engine}
    (h1 : QuoteAction rows a b) (h2 : QuoteAction rows b c) : QuoteAction rows a c :=
  ⟨quoteCore_trans h1.1 h2.1, fun w => h2.2 (h1.2 w)⟩

private theorem quotePost_action {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (h : QuotePost rows en en') : QuoteAction rows en en' :=
  ⟨quotePost_core h, fun w => h.1.2.1 w⟩

private theorem quoteAction_post {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (h : QuoteAction rows en en') : QuotePost rows en en' :=
  ⟨⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1,
      fun hE => quoteNames_toEngineNames hE (h.2 (EngineNamesOK.toWorker hE)) h.1.2.2.1⟩,
    h.2, h.1.2.2.2.2.1, h.1.2.2.2.2.2.1⟩, h.1.2.2.2.2.2.2⟩

private theorem quoteCore_phys {en en' : nbe.Engine} (h : QuoteCore en en') :
    EngineTermsPhysOK en' := h.1

private theorem quoteCore_wf {en en' : nbe.Engine} (h : QuoteCore en en') :
    EvalTransferWF en' := h.2.2.2.2.1

private theorem quoteCore_env {en en' : nbe.Engine} (h : QuoteCore en en') :
    en'.env = en.env := h.2.2.1

private theorem quoteWorkerNames_withTerms {rows : U32 → Option env.Decl} {en : nbe.Engine}
    {t' : term.Terms} (hW : WorkerEngineNamesOK rows en) (htn : TermNamesIn t' en.env.names) :
    WorkerEngineNamesOK rows { en with t := t' } where
  tNames       := htn
  storeNames   := hW.storeNames
  envRows      := hW.envRows
  envNames     := hW.envNames
  keys         := hW.keys
  known        := hW.known
  ctxNames     := hW.ctxNames
  params       := hW.params
  failureNames := hW.failureNames

private theorem quoteWorkerNames_withFailure {rows : U32 → Option env.Decl} {en : nbe.Engine}
    {of : Option nbe.Failure} (hW : WorkerEngineNamesOK rows en)
    (hf : ∀ f, of = some f → FailureNamesOK f en.env.names) :
    WorkerEngineNamesOK rows { en with failure := of } where
  tNames       := hW.tNames
  storeNames   := hW.storeNames
  envRows      := hW.envRows
  envNames     := hW.envNames
  keys         := hW.keys
  known        := hW.known
  ctxNames     := hW.ctxNames
  params       := hW.params
  failureNames := hf

private theorem quoteWorkerNames_withStore {rows : U32 → Option env.Decl} {en : nbe.Engine}
    (hW : WorkerEngineNamesOK rows en) {s : nbe.Store}
    (hs : StoreNamesOK s en.env.names) :
    WorkerEngineNamesOK rows { en with s } where
  tNames       := hW.tNames
  storeNames   := hs
  envRows      := hW.envRows
  envNames     := hW.envNames
  keys         := hW.keys
  known        := hW.known
  ctxNames     := hW.ctxNames
  params       := hW.params
  failureNames := hW.failureNames

private theorem quoteToFixed {en : nbe.Engine} (hp : EngineTermsPhysOK en) :
    KeepsPhys.keeps en.t en :=
  ⟨rfl, hp.storeTerms, hp.locals, hp.frozen.1, hp.frozen.2, hp.failureExpr⟩

private theorem quoteFromFixed {en en' : nbe.Engine} (hp : EngineTermsPhysOK en)
    (h : KeepsPhys.keeps en.t en') :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t := by
  obtain ⟨he, hstore, hlocals, hpacked, hextra, hfail⟩ := h
  exact ⟨⟨he.symm ▸ hp.terms, he.symm ▸ hstore, he.symm ▸ hlocals,
      he.symm ▸ ⟨hpacked, hextra⟩, he.symm ▸ hfail⟩,
    he.symm ▸ TermsPrefix.refl _⟩

private theorem quoteTermsPhys_withDepth {en : nbe.Engine} (hp : EngineTermsPhysOK en)
    (depth : U32) : EngineTermsPhysOK { en with depth } :=
  ⟨hp.terms, hp.storeTerms, hp.locals, hp.frozen, hp.failureExpr⟩

private theorem quoteTermsPhys_withD {en : nbe.Engine} (hp : EngineTermsPhysOK en)
    (d : U32) : EngineTermsPhysOK { en with d } :=
  ⟨hp.terms, hp.storeTerms, hp.locals, hp.frozen, hp.failureExpr⟩

private theorem storeNamesOK_pushVal {s : nbe.Store}
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {slot : nbe.Slot}
    {vals : alloc.vec.Vec nbe.Slot} (hs : StoreNamesOK s names)
    (hval : ValNamesIn (arenaLen names) slot.val) (h : alloc.vec.Vec.push s.vals slot = .ok vals) :
    StoreNamesOK { s with vals } names :=
  StoreNamesIn.toOK ⟨hs.lvlNames, SlotNamesIn.push hs.toIn.2 hval h⟩

private theorem quoteFailStrNames {rows : U32 → Option env.Decl} {en out : nbe.Engine}
    {msg : Str} {f : nbe.Fail} (hw : WorkerEngineNamesOK rows en)
    (h : nbe.Engine.fail_str en msg = .ok (f, out)) : WorkerEngineNamesOK rows out := by
  unfold nbe.Engine.fail_str at h
  obtain ⟨pending, hpending, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  change nbe.Failure.Insts.CoreConvertFromShared0Str.from msg = .ok pending at hpending
  unfold nbe.Failure.Insts.CoreConvertFromShared0Str.from at hpending
  obtain ⟨_, -, hpending⟩ := bind_eq_ok hpending
  cases Result.ok_injective hpending
  exact quoteWorkerNames_withFailure hw (fun _ hf => by cases Option.some.inj hf; trivial)

private theorem quoteDepthFailureNames {rows : U32 → Option env.Decl} {en out : nbe.Engine}
    {f : nbe.Fail} (hw : WorkerEngineNamesOK rows en)
    (h : nbe.Engine.fail_depth_limit en = .ok (f, out)) : WorkerEngineNamesOK rows out := by
  unfold nbe.Engine.fail_depth_limit at h
  obtain ⟨d, -, h⟩ := bind_eq_ok h
  obtain ⟨pending, hpending, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  change Result.ok (nbe.Failure.Error (.Unsupported d)) = Result.ok pending at hpending
  cases Result.ok_injective hpending
  exact quoteWorkerNames_withFailure hw (fun _ hf => by cases Option.some.inj hf; trivial)

private theorem quoteBinderFailureNames {rows : U32 → Option env.Decl} {en out : nbe.Engine}
    {dom : nbe.V} {f : nbe.Fail} (hw : WorkerEngineNamesOK rows en)
    (h : nbe.diagnostic.Engine.binder_failure en dom = .ok (f, out)) :
    WorkerEngineNamesOK rows out := by
  unfold nbe.diagnostic.Engine.binder_failure at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  cases hf : en.failure with
  | none =>
    simp only [hf, core.option.Option.as_mut, bind_ok] at h
    cases Result.ok_injective h
    exact quoteWorkerNames_withFailure hw (fun _ h => by cases h)
  | some pending =>
    simp only [hf, core.option.Option.as_mut, bind_ok] at h
    cases pending with
    | Error _ =>
      cases Result.ok_injective h
      exact quoteWorkerNames_withFailure hw (fun f hf' => hw.failureNames f (hf.trans hf'))
    | Diagnostic d =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact quoteWorkerNames_withFailure hw (fun _ hf' => by
        cases Option.some.inj hf'
        change DiagKindNamesOK d.kind en.env.names
        exact hw.failureNames _ hf)

private theorem quoteFreshNames {rows : U32 → Option env.Decl} {en out : nbe.Engine}
    {depth : U32} {dom v : nbe.V} (hw : WorkerEngineNamesOK rows en)
    (h : nbe.Engine.fresh en depth dom = .ok (v, out)) : WorkerEngineNamesOK rows out := by
  unfold nbe.Engine.fresh at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨probe, table⟩, -, h⟩ := bind_eq_ok h
  cases probe with
  | Found _ =>
    cases Result.ok_injective h
    exact ⟨hw.tNames, ⟨hw.storeNames.lvlNames, hw.storeNames.valNames⟩,
      hw.envRows, hw.envNames, hw.keys, hw.known, hw.ctxNames, hw.params, hw.failureNames⟩
  | Vacant _ =>
    obtain ⟨⟨_, pushed⟩, hpush, h⟩ := bind_eq_ok h
    unfold nbe.Engine.push at hpush
    obtain ⟨_, -, hpush⟩ := bind_eq_ok hpush
    obtain ⟨slot, hslot, hpush⟩ := bind_eq_ok hpush
    obtain ⟨_, hvals, hpush⟩ := bind_eq_ok hpush
    cases Result.ok_injective hpush
    unfold nbe.Slot.new at hslot
    cases Result.ok_injective hslot
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hs := storeNamesOK_pushVal hw.storeNames (by trivial) hvals
    exact ⟨hw.tNames, ⟨hs.lvlNames, hs.valNames⟩,
      hw.envRows, hw.envNames, hw.keys, hw.known, hw.ctxNames, hw.params, hw.failureNames⟩

private theorem quoteEnginePost {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (step : TEUCFrame.holds en.t en.env en.context en')
    (hkeep : KeepsPhys.keeps en.t en')
    (hkey : NamesKey.of en' = NamesKey.of en)
    (anames : WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows en') :
    QuotePost rows en en' := by
  obtain ⟨hp', hpre⟩ := quoteFromFixed hp hkeep
  refine ⟨⟨⟨hp', hpre, step.2.1, step.2.2.1,
      fun hE => quoteNames_toEngineNames hE (anames (EngineNamesOK.toWorker hE)) step.2.1⟩,
    anames, evalTransferWF_of_teuc (WF.EvalTransferWF.toStatic hwf) step, hkey⟩, ?_⟩
  rw [step.1]

private theorem quote_fail_str_post {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {msg : Str} {f : nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (h : nbe.Engine.fail_str en msg = .ok (f, en')) : QuotePost rows en en' := by
  have step := WF.nbe.Engine.fail_str.teuc_wf en.t en.env en.context en msg (f, en')
    ⟨rfl, rfl, rfl, hwf.storeLevelsWF, hwf.storeLevelMapFlat⟩ h
  have hf := nbe.Engine.fail_str.phys_kept en.t en msg (f, en') h hp.terms (quoteToFixed hp)
  have hkey := same_names_key (nbe.Engine.fail_str.key_kept _ _ _ _ h rfl).2
  exact quoteEnginePost hwf hp step.2 hf.2 hkey (fun w => quoteFailStrNames w h)

private theorem quote_fail_depth_limit_post {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {f : nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (h : nbe.Engine.fail_depth_limit en = .ok (f, en')) : QuotePost rows en en' := by
  have step := WF.nbe.Engine.fail_depth_limit.teuc_wf en.t en.env en.context en (f, en')
    ⟨rfl, rfl, rfl, hwf.storeLevelsWF, hwf.storeLevelMapFlat⟩ h
  have hf := nbe.Engine.fail_depth_limit.phys_kept en.t en (f, en') h hp.terms (quoteToFixed hp)
  have hkey := same_names_key (nbe.Engine.fail_depth_limit.key_kept _ _ _ h rfl).2
  exact quoteEnginePost hwf hp step.2 hf.2 hkey (fun w => quoteDepthFailureNames w h)

private theorem quote_binder_failure_post {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {dom : nbe.V} {f : nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (h : nbe.diagnostic.Engine.binder_failure en dom = .ok (f, en')) : QuotePost rows en en' := by
  have step := WF.nbe.diagnostic.Engine.binder_failure.teuc_wf en.t en.env en.context en dom (f, en')
    ⟨rfl, rfl, rfl, hwf.storeLevelsWF, hwf.storeLevelMapFlat⟩ h
  have hf := nbe.diagnostic.Engine.binder_failure.phys_kept en.t en dom (f, en') h hp.terms (quoteToFixed hp)
  have hkey := same_names_key (nbe.diagnostic.Engine.binder_failure.key_kept _ _ _ _ h rfl).2
  exact quoteEnginePost hwf hp step.2 hf.2 hkey (fun w => quoteBinderFailureNames w h)

private theorem quote_fresh_post {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {depth : U32} {dom v : nbe.V}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (h : nbe.Engine.fresh en depth dom = .ok (v, en')) : QuotePost rows en en' := by
  have step := WF.nbe.Engine.fresh.teuc_wf en.t en.env en.context en depth dom (v, en')
    ⟨rfl, rfl, rfl, hwf.storeLevelsWF, hwf.storeLevelMapFlat⟩ h
  have hf := nbe.Engine.fresh.phys_kept en.t en depth dom (v, en') h hp.terms (quoteToFixed hp)
  have hkey := same_names_key (nbe.Engine.fresh.key_kept _ _ _ _ _ h rfl).2
  exact quoteEnginePost hwf hp step.2 hf.2 hkey (fun w => quoteFreshNames w h)

private theorem quotePost_withMap {rows : U32 → Option env.Decl} {en : nbe.Engine}
    {t' : term.Terms}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (ht' : TermsPhysOK t') (hpre : TermsPrefix en.t t')
    (hmap : Layered.Nbe.LevelMapFlatOK t'.u)
    (hstrs : t'.scope.strs = en.t.scope.strs)
    (htNames : WorkerEngineNamesOK rows en → TermNamesIn t' en.env.names) :
    QuotePost rows en { en with t := t' } := by
  have hwf' : EvalTransferWF { en with t := t' } := {
    storeWF := ht'.store.terms.store
    termLevelsWF := ht'.levels.mem
    termLevelMapFlat := hmap
    hintHeadsFlat := fun fm hfm => by
      change t'.scope.hints.heads.base.flat = some fm at hfm
      rw [ht'.store.hints.headsFlat] at hfm; cases hfm
    hintPrevFlat := fun fm hfm => by
      change t'.scope.hints.previous.base.flat = some fm at hfm
      rw [ht'.store.hints.prevFlat] at hfm; cases hfm
    namesWF := hwf.namesWF
    declsFlat := hwf.declsFlat
    nameMapFlat := hwf.nameMapFlat
    storeLevelsWF := hwf.storeLevelsWF
    storeLevelMapFlat := hwf.storeLevelMapFlat }
  have hW : WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows { en with t := t' } :=
    fun h => quoteWorkerNames_withTerms h (htNames h)
  exact ⟨⟨⟨hp.withTerms ht' hpre, hpre, rfl, rfl,
           fun hE => quoteNames_toEngineNames hE (hW (EngineNamesOK.toWorker hE)) rfl⟩,
          hW, hwf', rfl⟩, hstrs⟩

private theorem quotePost_withTerms {rows : U32 → Option env.Decl} {en : nbe.Engine}
    {t' : term.Terms}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (ht' : TermsPhysOK t') (hpre : TermsPrefix en.t t')
    (hmap : Layered.Session.MapKeep en.t t')
    (hstrs : t'.scope.strs = en.t.scope.strs)
    (htNames : WorkerEngineNamesOK rows en → TermNamesIn t' en.env.names) :
    QuotePost rows en { en with t := t' } :=
  quotePost_withMap hwf hp ht' hpre
    (fun fm hfm => hwf.termLevelMapFlat fm (hmap.symm.trans hfm)) hstrs htNames

private theorem quote_recordFree_strs {s s' : scope_backend.Storage} {index free : U32}
    (call : s.record_free_bound index free = .ok s') : s'.strs = s.strs :=
  (record_free_bound_arenas call).2.2.2.2.2.1

private theorem quote_freeVariable_strs {s : scope_backend.Storage} {var : U32}
    {r : Option U32 × scope_backend.Storage}
    (call : s.free_variable var = .ok r) : r.2.strs = s.strs := by
  unfold scope_backend.Storage.free_variable at call
  wind_using call [quote_recordFree_strs]
  all_goals
    cases Result.ok_injective call
    first | rfl | assumption

private theorem quote_tryPushInline_strs_of_ne {s : scope_backend.Storage} {node : expr_ast.Node}
    {leaf : Bool} {r : Option (Option U32) × scope_backend.Storage}
    (hne : ∀ str, node ≠ .Str str)
    (call : s.try_push_inline node leaf = .ok r) : r.2.strs = s.strs := by
  rcases Layered.Check.ModuleCodec.tryPushInline_strs call with same | ⟨str, hstr, _⟩
  · exact same
  · exact (hne str hstr).elim

private theorem quote_storage_node_strs_eq {s : scope_backend.Storage} {node : expr_ast.Node}
    {leaf useHints : Bool} {r : Option U32 × scope_backend.Storage}
    (hne : ∀ str, node ≠ .Str str)
    (call : s.node node leaf useHints = .ok r) : r.2.strs = s.strs := by
  unfold scope_backend.Storage.node at call
  split at call
  · exact quote_freeVariable_strs call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨valid, _, call⟩ := bind_eq_ok call
    by_cases okChildren : valid = true
    · simp only [okChildren, ↓reduceIte] at call
      obtain ⟨hash, _, call⟩ := bind_eq_ok call
      obtain ⟨found, foundAt, call⟩ := bind_eq_ok call
      cases found with
      | inr pair =>
        cases Result.ok_injective call
        split at foundAt
        · obtain ⟨_, _, foundAt⟩ := bind_eq_ok foundAt
          obtain ⟨hit, _, foundAt⟩ := bind_eq_ok foundAt
          cases hit with
          | none => cases Result.ok_injective foundAt
          | some _ => cases Sum.inr.inj (Result.ok_injective foundAt); rfl
        · cases Result.ok_injective foundAt
      | inl _ =>
        obtain ⟨⟨inlineResult, inline⟩, inlineAt, call⟩ := bind_eq_ok call
        have hInl : inline.strs = s.strs := quote_tryPushInline_strs_of_ne hne inlineAt
        obtain ⟨selected, selectedAt, call⟩ := bind_eq_ok call
        have hSel : match selected with
            | .inl (st, _) => st.strs = s.strs
            | .inr (_, st) => st.strs = s.strs := by
          cases inlineResult with
          | none =>
            obtain ⟨⟨slowRes, slow⟩, slowAt, selectedAt⟩ := bind_eq_ok selectedAt
            have hSlow : slow.strs = s.strs :=
              (storage_push_node_slow_strs hne slowAt).trans hInl
            cases slowRes <;> (cases Result.ok_injective selectedAt; exact hSlow)
          | some res =>
            cases res <;> (cases Result.ok_injective selectedAt; exact hInl)
        cases selected with
        | inr p =>
          cases Result.ok_injective call
          exact hSel
        | inl p =>
          obtain ⟨st, idx⟩ := p
          dsimp only at hSel call
          split at call
          · simp only [lift, bind_ok] at call
            obtain ⟨_, _, call⟩ := bind_eq_ok call
            cases Result.ok_injective call
            exact hSel
          · cases Result.ok_injective call
            exact hSel
    · simp only [okChildren, Bool.false_eq_true, ↓reduceIte] at call
      cases Result.ok_injective call
      rfl

private theorem quote_terms_node_strs_eq {t t' : term.Terms} {node : expr_ast.Node} {e : U32}
    (hne : ∀ str, node ≠ .Str str)
    (call : t.node node = .ok (e, t')) : t'.scope.strs = t.scope.strs := by
  unfold term.Terms.node scope_backend.Storage.construct at call
  obtain ⟨⟨key, scope⟩, made, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  obtain ⟨_, _, made⟩ := bind_eq_ok made
  obtain ⟨ready, _, made⟩ := bind_eq_ok made
  cases ready with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at made
    cases Result.ok_injective made
    rfl
  | true =>
    simp only [↓reduceIte] at made
    obtain ⟨_, _, made⟩ := bind_eq_ok made
    exact quote_storage_node_strs_eq hne made

private theorem quote_node_post {own : Option InputId} {rows : U32 → Option env.Decl}
    {en : nbe.Engine} {node : expr_ast.Node} {out : U32 × term.Terms}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.node en.t node).eval
      (Twin.Body.Kernel.term.Terms.node en.t node).entry q = .ok (out, rest))
    (hne : ∀ str, node ≠ .Str str)
    (hnd : WorkerEngineNamesOK rows en → NodeNamesIn (arenaLen en.env.names) node) :
    QuotePost rows en { en with t := out.2 } ∧ out.1.val < termLen out.2.scope := by
  have hcall : term.Terms.node en.t node = .ok out :=
    term.Terms.node_src hp.terms.store.terms.store hp.terms.levels.mem
      (hp.terms.store.hints.hintBasesUnpacked) legal run
  obtain ⟨ht, hpre, hbound, _⟩ := terms_node_terms_frame hp.terms hcall
  have hu := (terms_node_spec hp.terms.store.terms.store hcall).1
  have hmap : Layered.Nbe.LevelMapFlatOK out.2.u := by
    rw [hu]; exact hwf.termLevelMapFlat
  have hstrs := quote_terms_node_strs_eq hne hcall
  refine ⟨quotePost_withMap hwf hp ht hpre hmap hstrs ?_, hbound⟩
  intro w
  exact (terms_node_phys_frame hp.terms w.tNames (hnd w) hcall).2.1

private theorem quote_constant_post {own : Option InputId} {rows : U32 → Option env.Decl}
    {en : nbe.Engine} {nm : U32} {us : Slice U32} {out : U32 × term.Terms}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (hname : nm.val < arenaLen en.env.names)
    (run : (Twin.Body.Kernel.term.Terms.constant en.t nm us).eval
      (Twin.Body.Kernel.term.Terms.constant en.t nm us).entry q = .ok (out, rest)) :
    QuotePost rows en { en with t := out.2 } ∧ out.1.val < termLen out.2.scope := by
  have hcall : term.Terms.constant en.t nm us = .ok out :=
    term.Terms.constant_src hp.terms.store.terms.store hp.terms.levels.mem
      (hp.terms.store.hints.hintBasesUnpacked) legal run
  unfold term.Terms.constant at hcall
  obtain ⟨ua, _, hnode⟩ := bind_eq_ok hcall
  obtain ⟨ht, hpre, hbound, _⟩ := terms_node_terms_frame hp.terms hnode
  have hu := (terms_node_spec hp.terms.store.terms.store hnode).1
  have hmap : Layered.Nbe.LevelMapFlatOK out.2.u := by
    rw [hu]; exact hwf.termLevelMapFlat
  have hstrs := quote_terms_node_strs_eq (node := .Const nm ua)
    (by intro str h; cases h) hnode
  refine ⟨quotePost_withMap hwf hp ht hpre hmap hstrs ?_, hbound⟩
  intro w
  exact (terms_node_phys_frame hp.terms w.tNames
    (show NodeNamesIn (arenaLen en.env.names) (.Const nm ua) from hname) hnode).2.1

private theorem quote_app_post {own : Option InputId} {rows : U32 → Option env.Decl}
    {en : nbe.Engine} {f a : U32} {out : U32 × term.Terms} {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.app en.t f a).eval
      (Twin.Body.Kernel.term.Terms.app en.t f a).entry q = .ok (out, rest)) :
    QuotePost rows en { en with t := out.2 } ∧ out.1.val < termLen out.2.scope := by
  rw [Twin.Body.Kernel.term.Terms.app.eq_body] at run
  exact quote_node_post hwf hp legal run
    (by intro str h; cases h) (fun _ => trivial)

private theorem quote_terms_level_scope_eq {t t' : term.Terms} {u : level_ast.Univ} {l : U32}
    (call : term.Terms.level t u = .ok (l, t')) : t'.scope = t.scope := by
  unfold term.Terms.level at call
  obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  rfl

private theorem quote_levelSteps_scope_eq {a b : term.Terms} (h : Layered.Check.LevelSteps a b) :
    b.scope = a.scope := by
  induction h with
  | refl => rfl
  | step _ hlevel ih =>
    exact (quote_terms_level_scope_eq hlevel).trans ih

private theorem quote_export_level_frame :
    ∀ (en : nbe.Engine) (l : U32) (out : U32 × nbe.Engine),
      nbe.Engine.export_level en l = .ok out → TermsPhysOK en.t →
      TermsPhysOK out.2.t ∧ TermsPrefix en.t out.2.t ∧ out.1.val < arenaLen out.2.t.u.levels ∧
        out.2 = { en with t := out.2.t } ∧
        ∀ names : verified_arena.Arena (alloc.sync.Arc Str), TermNamesIn en.t names →
          (∀ i u, arenaCell en.s.u.levels i = some u → UnivNamesIn (arenaLen names) u) →
          TermNamesIn out.2.t names := by
  partial_induct nbe.Engine.export_level
  intro loop ih en l out h ht
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  simp only [lift] at hi
  cases Result.ok_injective hi
  have hcell : arenaCell en.s.u.levels l.val = some u := by
    have := arenaCell_of_index (α := level_ast.Univ) hu
    rwa [cast_usize_val] at this
  cases u with
  | Zero =>
    obtain ⟨⟨i1, t⟩, hl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨ht', hpre, hb, hn⟩ := terms_level_terms_frame ht hl
    exact ⟨ht', hpre, hb, rfl, fun names hnames _ => hn names hnames trivial⟩
  | Param p =>
    obtain ⟨⟨i1, t⟩, hl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨ht', hpre, hb, hn⟩ := terms_level_terms_frame ht hl
    exact ⟨ht', hpre, hb, rfl, fun names hnames hs => hn names hnames (hs _ _ hcell)⟩
  | Succ a =>
    obtain ⟨⟨i1, en1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨ht1, hpre1, -, he1, hn1⟩ := ih _ _ _ h1 ht
    dsimp only at ht1 hpre1 he1 hn1
    obtain ⟨⟨i2, t⟩, hl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨ht', hpre, hb, hn⟩ := terms_level_terms_frame ht1 hl
    refine ⟨ht', hpre1.trans hpre, hb, by rw [he1], fun names hnames hs => ?_⟩
    have hs1 : ∀ i u, arenaCell en1.s.u.levels i = some u → UnivNamesIn (arenaLen names) u := by
      rw [he1]; exact hs
    exact hn names (hn1 names hnames hs) trivial
  | Max a b =>
    obtain ⟨⟨i1, en1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨ht1, hpre1, -, he1, hn1⟩ := ih _ _ _ h1 ht
    dsimp only at ht1 hpre1 he1 hn1
    obtain ⟨⟨i2, en2⟩, h2, h⟩ := bind_eq_ok h
    obtain ⟨ht2, hpre2, -, he2, hn2⟩ := ih _ _ _ h2 ht1
    dsimp only at ht2 hpre2 he2 hn2
    obtain ⟨⟨i3, t⟩, hl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨ht', hpre, hb, hn⟩ := terms_level_terms_frame ht2 hl
    refine ⟨ht', (hpre1.trans hpre2).trans hpre, hb, by rw [he2, he1], fun names hnames hs => ?_⟩
    have hs1 : ∀ i u, arenaCell en1.s.u.levels i = some u → UnivNamesIn (arenaLen names) u := by
      rw [he1]; exact hs
    exact hn names (hn2 names (hn1 names hnames hs) hs1) trivial
  | IMax a b =>
    obtain ⟨⟨i1, en1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨ht1, hpre1, -, he1, hn1⟩ := ih _ _ _ h1 ht
    dsimp only at ht1 hpre1 he1 hn1
    obtain ⟨⟨i2, en2⟩, h2, h⟩ := bind_eq_ok h
    obtain ⟨ht2, hpre2, -, he2, hn2⟩ := ih _ _ _ h2 ht1
    dsimp only at ht2 hpre2 he2 hn2
    obtain ⟨⟨i3, t⟩, hl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨ht', hpre, hb, hn⟩ := terms_level_terms_frame ht2 hl
    refine ⟨ht', (hpre1.trans hpre2).trans hpre, hb, by rw [he2, he1], fun names hnames hs => ?_⟩
    have hs1 : ∀ i u, arenaCell en1.s.u.levels i = some u → UnivNamesIn (arenaLen names) u := by
      rw [he1]; exact hs
    exact hn names (hn2 names (hn1 names hnames hs) hs1) trivial

private theorem quote_export_level_post {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {l l' : U32} {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.export_level en l).eval
      (Twin.Body.Kernel.nbe.Engine.export_level en l).entry q = .ok ((l', en'), rest)) :
    QuotePost rows en en' := by
  obtain ⟨t, henv, hsteps, _, hbase, hsource⟩ :=
    workerExportLevel_src hwf.storeLevelsWF hwf.termLevelsWF hwf.termLevelMapFlat legal run
  dsimp only at henv
  obtain ⟨ht', hpre, _, heq, hnames⟩ :=
    quote_export_level_frame en l (l', en') hsource hp.terms
  dsimp only at heq
  have htEq : en'.t = t := by rw [henv]
  have hmap : Layered.Nbe.LevelMapFlatOK en'.t.u := by
    rw [htEq]; exact hbase
  have hstrs : en'.t.scope.strs = en.t.scope.strs := by
    rw [htEq, quote_levelSteps_scope_eq hsteps]
  have hnamesW : WorkerEngineNamesOK rows en → TermNamesIn en'.t en.env.names := by
    intro w
    exact hnames en.env.names w.tNames w.storeNames.lvlNames
  rw [heq]
  exact quotePost_withMap hwf hp ht' hpre hmap hstrs hnamesW

private theorem quote_lam_domain_post {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {v : nbe.V} {res : core.result.Result nbe.V nbe.Fail}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.lam_domain en v).eval
      (Twin.Body.Kernel.nbe.Engine.lam_domain en v).entry q = .ok ((res, en'), rest)) :
    QuotePost rows en en' := by
  rw [Twin.Body.Kernel.nbe.Engine.lam_domain.eq_body] at run
  obtain ⟨teuc, p, n, k⟩ := (worker_run own en.t en.env en.context
    (WF.EvalTransferWF.toStatic hwf) Engine.lam_domain.index (en, v) q (res, en') rest run).2 legal
    ⟨teuc_of_evalTransferWF en hwf, trivial⟩
  have hpost := worker_fixed_post hwf hp teuc.2
    (same_names_key (k (en.env, en.known, en.context, en.params) rfl).2)
    (p en.t hp.terms hp.keeps).2
    (fun key held => (n ⟨en.t, NamesKey.of en, rows⟩ hp.terms key held).2)
  exact ⟨hpost.1, by rw [hpost.2]⟩

private theorem quote_apply_post {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {f a : nbe.V} {res : core.result.Result nbe.V nbe.Fail}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.apply en f a).eval
      (Twin.Body.Kernel.nbe.Engine.apply en f a).entry q = .ok ((res, en'), rest)) :
    QuotePost rows en en' := by
  rw [Twin.Body.Kernel.nbe.Engine.apply.eq_body] at run
  obtain ⟨teuc, p, n, k⟩ := (worker_run own en.t en.env en.context
    (WF.EvalTransferWF.toStatic hwf) Engine.apply.index (en, f, a) q (res, en') rest run).2 legal
    ⟨teuc_of_evalTransferWF en hwf, trivial, trivial⟩
  have hpost := worker_fixed_post hwf hp teuc.2
    (same_names_key (k (en.env, en.known, en.context, en.params) rfl).2)
    (p en.t hp.terms hp.keeps).2
    (fun key held => (n ⟨en.t, NamesKey.of en, rows⟩ hp.terms key held).2)
  exact ⟨hpost.1, by rw [hpost.2]⟩

private theorem quote_instantiate_post {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {p0 a : nbe.V} {res : core.result.Result nbe.V nbe.Fail}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.instantiate en p0 a).eval
      (Twin.Body.Kernel.nbe.Engine.instantiate en p0 a).entry q = .ok ((res, en'), rest)) :
    QuotePost rows en en' := by
  rw [Twin.Body.Kernel.nbe.Engine.instantiate.eq_body] at run
  obtain ⟨teuc, p, n, k⟩ := (worker_run own en.t en.env en.context
    (WF.EvalTransferWF.toStatic hwf) Engine.instantiate.index (en, p0, a) q (res, en') rest run).2 legal
    ⟨teuc_of_evalTransferWF en hwf, trivial, trivial⟩
  have hpost := worker_fixed_post hwf hp teuc.2
    (same_names_key (k (en.env, en.known, en.context, en.params) rfl).2)
    (p en.t hp.terms hp.keeps).2
    (fun key held => (n ⟨en.t, NamesKey.of en, rows⟩ hp.terms key held).2)
  exact ⟨hpost.1, by rw [hpost.2]⟩

private noncomputable abbrev quoteLoop0Body :=
  Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0

private abbrev QuoteLoop0In :=
  core.ops.range.Range Usize × nbe.V × nbe.Engine × nbe.Head × U32 × U32 × nbe.List × nbe.Class ×
    U32 × U32 × nbe.List × alloc.vec.Vec U32 × env.Environment × synthetic.Context

private theorem quote_levels_post {own : Option InputId} {rows : U32 → Option env.Decl}
    {q rest : Cursor pureSignature}
    {it : core.ops.range.Range Usize} {v : nbe.V} {en : nbe.Engine}
    {h : nbe.Head} {sp n : U32} {l : nbe.List} {c : nbe.Class}
    {sp₁ n₁ : U32} {l₁ : nbe.List} {levels : alloc.vec.Vec U32}
    {ev : env.Environment} {ctx : synthetic.Context} {en' : nbe.Engine} {levels' : alloc.vec.Vec U32}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (quoteLoop0Body it v en h sp n l c sp₁ n₁ l₁ levels ev ctx).eval
      (quoteLoop0Body it v en h sp n l c sp₁ n₁ l₁ levels ev ctx).entry q =
        .ok ((en', levels'), rest)) : QuoteAction rows en en' := by
  unfold quoteLoop0Body at run
  rw [Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0.eq_body] at run
  let spec (_ : Unit) (p : QuoteLoop0In) (start : Cursor pureSignature)
      (out : nbe.Engine × alloc.vec.Vec U32) (finish : Cursor pureSignature) : Prop :=
    (∃ used, start = used ++ finish) ∧
      (AllReplies (LegalReply pureClosures own) start → EvalTransferWF p.2.2.1 →
        EngineTermsPhysOK p.2.2.1 → QuoteAction rows p.2.2.1 out.1)
  apply (Body.mutual_spec (spec := spec) _ ?_ ()
    (it, v, en, h, sp, n, l, c, sp₁, n₁, l₁, levels, ev, ctx) q (en', levels') rest run).2
    legal hwf hp
  intro _ ⟨it, v, en, h, sp, n, l, c, sp₁, n₁, l₁, levels, ev, ctx⟩ calls ih start out finish run
  refine ⟨member_prefix (fun j x q w mid r => (ih j x q w mid r).1) _ _ run, ?_⟩
  intro legal wf hp
  dsimp only at run ⊢
  obtain ⟨⟨next, it'⟩, _, run⟩ := bind_lift_ok run
  cases next with
  | none =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact quoteAction_refl wf hp
  | some idx =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨level, en₁⟩, mid, step, run⟩ := bind_body_ok run
    obtain ⟨_, pre⟩ := body_prefix _ _ step
    have post : QuoteAction rows en en₁ :=
      quotePost_action (quote_export_level_post (rows := rows) wf hp legal step)
    obtain ⟨⟨_, back⟩, _, run⟩ := bind_lift_ok run
    have nextPost := (ih () (it', v, en₁, h, sp, n, l, c, sp₁, n₁, l₁, back level, ev, ctx)
      mid out finish (MBody.evalWith_call_ok run)).2
      (allReplies_suffix (pre ▸ legal)) (quoteCore_wf post.1) (quoteCore_phys post.1)
    exact quoteAction_trans post nextPost

open Twin.Body.Kernel.nbe.Engine.quote in
private def quoteEngineIn : (i : Fin 4) → In i → nbe.Engine
  | ⟨0, _⟩, x => x.1
  | ⟨1, _⟩, x => x.2
  | ⟨2, _⟩, x => x.1
  | ⟨3, _⟩, x => x.2.1
  | ⟨n + 4, h⟩, _ => (show False by omega).elim

open Twin.Body.Kernel.nbe.Engine.quote in
private def quoteEngineOut : (i : Fin 4) → Out i → nbe.Engine
  | ⟨0, _⟩, out => out.2
  | ⟨1, _⟩, out => out.2
  | ⟨2, _⟩, out => out.2
  | ⟨3, _⟩, out =>
    match (show (nbe.Engine × U32) ⊕ (core.result.Result U32 nbe.Fail × nbe.Engine) from out) with
    | .inl next => next.1
    | .inr next => next.2
  | ⟨n + 4, h⟩, _ => (show False by omega).elim

open Twin.Body.Kernel.nbe.Engine.quote in
private def quoteBoundPre : (i : Fin 4) → In i → Prop
  | ⟨3, _⟩, x => x.2.2.1.val < termLen x.2.1.t.scope
  | _, _ => True

open Twin.Body.Kernel.nbe.Engine.quote in
private def quoteBound : (i : Fin 4) → Out i → Prop
  | ⟨0, _⟩, out => ∀ e, out.1 = .Ok e → e.val < termLen out.2.t.scope
  | ⟨1, _⟩, out => ∀ e, out.1 = .Ok e → e.val < termLen out.2.t.scope
  | ⟨2, _⟩, out => ∀ e, out.1 = .Ok e → e.val < termLen out.2.t.scope
  | ⟨3, _⟩, out =>
    match (show (nbe.Engine × U32) ⊕ (core.result.Result U32 nbe.Fail × nbe.Engine) from out) with
    | .inl next => next.2.val < termLen next.1.t.scope
    | .inr next => ∀ e, next.1 = .Ok e → e.val < termLen next.2.t.scope
  | ⟨n + 4, h⟩, _ => (show False by omega).elim

open Twin.Body.Kernel.nbe.Engine.quote in
private def quoteWorkerSpec (own : Option InputId) (rows : U32 → Option env.Decl)
    (i : Fin 4) (x : In i) (q : Cursor pureSignature) (out : Out i)
    (rest : Cursor pureSignature) : Prop :=
  (∃ used, q = used ++ rest) ∧
    (AllReplies (LegalReply pureClosures own) q →
      EvalTransferWF (quoteEngineIn i x) →
      EngineTermsPhysOK (quoteEngineIn i x) →
      quoteBoundPre i x →
      QuoteCore (quoteEngineIn i x) (quoteEngineOut i out) ∧ quoteBound i out ∧
        (WorkerEngineNamesOK rows (quoteEngineIn i x) →
          WorkerEngineNamesOK rows (quoteEngineOut i out)))

private theorem quoteEngineNames_depth {rows : U32 → Option env.Decl} {en : nbe.Engine}
    (h : EngineNamesOK rows en) (depth : U32) :
    EngineNamesOK rows { en with depth := depth } :=
  ⟨h.tNames, h.storeNames, h.envRows, h.envNames, h.keys, h.known, h.ctxNames, h.params, h.failureNames⟩

private theorem quoteEngineNames_depth_inv {rows : U32 → Option env.Decl} {en : nbe.Engine}
    {depth : U32} (h : EngineNamesOK rows { en with depth := depth }) :
    EngineNamesOK rows en :=
  ⟨h.tNames, h.storeNames, h.envRows, h.envNames, h.keys, h.known, h.ctxNames, h.params, h.failureNames⟩

private theorem quoteWorkerNames_depth {rows : U32 → Option env.Decl} {en : nbe.Engine}
    (h : WorkerEngineNamesOK rows en) (depth : U32) :
    WorkerEngineNamesOK rows { en with depth := depth } :=
  ⟨h.tNames, h.storeNames, h.envRows, h.envNames, h.keys, h.known, h.ctxNames, h.params, h.failureNames⟩

private theorem quoteWorkerNames_depth_inv {rows : U32 → Option env.Decl} {en : nbe.Engine}
    {depth : U32} (h : WorkerEngineNamesOK rows { en with depth := depth }) :
    WorkerEngineNamesOK rows en :=
  ⟨h.tNames, h.storeNames, h.envRows, h.envNames, h.keys, h.known, h.ctxNames, h.params, h.failureNames⟩

private theorem quoteEngineNames_d {rows : U32 → Option env.Decl} {en : nbe.Engine}
    (h : EngineNamesOK rows en) (d : U32) :
    EngineNamesOK rows { en with d := d } :=
  ⟨h.tNames, h.storeNames, h.envRows, h.envNames, h.keys, h.known, h.ctxNames, h.params, h.failureNames⟩

private theorem quoteWorkerNames_d {rows : U32 → Option env.Decl} {en : nbe.Engine}
    (h : WorkerEngineNamesOK rows en) (d : U32) :
    WorkerEngineNamesOK rows { en with d := d } :=
  ⟨h.tNames, h.storeNames, h.envRows, h.envNames, h.keys, h.known, h.ctxNames, h.params, h.failureNames⟩

private theorem quote_wf_depth {en : nbe.Engine} (hwf : EvalTransferWF en) (depth : U32) :
    EvalTransferWF { en with depth := depth } :=
  { storeWF := hwf.storeWF
    termLevelsWF := hwf.termLevelsWF
    termLevelMapFlat := hwf.termLevelMapFlat
    hintHeadsFlat := hwf.hintHeadsFlat
    hintPrevFlat := hwf.hintPrevFlat
    namesWF := hwf.namesWF
    declsFlat := hwf.declsFlat
    nameMapFlat := hwf.nameMapFlat
    storeLevelsWF := hwf.storeLevelsWF
    storeLevelMapFlat := hwf.storeLevelMapFlat }

private theorem quote_wf_d {en : nbe.Engine} (hwf : EvalTransferWF en) (d : U32) :
    EvalTransferWF { en with d := d } :=
  { storeWF := hwf.storeWF
    termLevelsWF := hwf.termLevelsWF
    termLevelMapFlat := hwf.termLevelMapFlat
    hintHeadsFlat := hwf.hintHeadsFlat
    hintPrevFlat := hwf.hintPrevFlat
    namesWF := hwf.namesWF
    declsFlat := hwf.declsFlat
    nameMapFlat := hwf.nameMapFlat
    storeLevelsWF := hwf.storeLevelsWF
    storeLevelMapFlat := hwf.storeLevelMapFlat }

private theorem quotePost_inDepth {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {depth : U32} (h : QuotePost rows { en with depth := depth } en') :
    QuotePost rows en en' :=
  ⟨⟨⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2.1, h.1.1.2.2.2.1,
      fun hE => h.1.1.2.2.2.2 (quoteEngineNames_depth hE depth)⟩,
    fun hW => h.1.2.1 (quoteWorkerNames_depth hW depth),
    h.1.2.2.1, h.1.2.2.2⟩, h.2⟩

private theorem quotePost_outDepth {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (h : QuotePost rows en en') (depth : U32) :
    QuotePost rows en { en' with depth := depth } :=
  ⟨⟨⟨quoteTermsPhys_withDepth h.1.1.1 depth, h.1.1.2.1, h.1.1.2.2.1, h.1.1.2.2.2.1,
      fun hE => quoteEngineNames_depth (h.1.1.2.2.2.2 hE) depth⟩,
    fun hW => quoteWorkerNames_depth (h.1.2.1 hW) depth,
    quote_wf_depth h.1.2.2.1 depth, h.1.2.2.2⟩, h.2⟩

private theorem quotePost_outD {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (h : QuotePost rows en en') (d : U32) :
    QuotePost rows en { en' with d := d } :=
  ⟨⟨⟨quoteTermsPhys_withD h.1.1.1 d, h.1.1.2.1, h.1.1.2.2.1, h.1.1.2.2.2.1,
      fun hE => quoteEngineNames_d (h.1.1.2.2.2.2 hE) d⟩,
    fun hW => quoteWorkerNames_d (h.1.2.1 hW) d,
    quote_wf_d h.1.2.2.1 d, h.1.2.2.2⟩, h.2⟩

private theorem quote_viewValNames {rows : U32 → Option env.Decl} {en : nbe.Engine}
    {view : nbe.View} {v : nbe.V} {val : nbe.Val}
    (hw : WorkerEngineNamesOK rows en)
    (hview : nbe.Engine.view en = .ok view) (hval : nbe.View.val view v = .ok val) :
    ValNamesIn (arenaLen en.env.names) val := by
  have read := Layered.Nbe.view_val_slot hview hval
  change (en.s.vals.val[v.val]?).map nbe.Slot.val = some val at read
  obtain ⟨slot, hslot, rfl⟩ := Option.map_eq_some_iff.mp read
  exact hw.storeNames.toIn.2 _ slot hslot

private theorem quoteAction_inDepth {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {depth : U32} (h : QuoteAction rows { en with depth := depth } en') :
    QuoteAction rows en en' :=
  quotePost_action (quotePost_inDepth (quoteAction_post h))

private theorem quoteAction_outD {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (h : QuoteAction rows en en') (d : U32) :
    QuoteAction rows en { en' with d := d } :=
  quotePost_action (quotePost_outD (quoteAction_post h) d)

private theorem quoteAction_outDepth {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (h : QuoteAction rows en en') (depth : U32) :
    QuoteAction rows en { en' with depth := depth } :=
  quotePost_action (quotePost_outDepth (quoteAction_post h) depth)

private theorem quoteCore_withMap {en : nbe.Engine} {t' : term.Terms}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (ht' : TermsPhysOK t') (hpre : TermsPrefix en.t t')
    (hmap : Layered.Nbe.LevelMapFlatOK t'.u)
    (hstrs : t'.scope.strs = en.t.scope.strs) :
    QuoteCore en { en with t := t' } := by
  have hwf' : EvalTransferWF { en with t := t' } := {
    storeWF := ht'.store.terms.store
    termLevelsWF := ht'.levels.mem
    termLevelMapFlat := hmap
    hintHeadsFlat := fun fm hfm => by
      change t'.scope.hints.heads.base.flat = some fm at hfm
      rw [ht'.store.hints.headsFlat] at hfm; cases hfm
    hintPrevFlat := fun fm hfm => by
      change t'.scope.hints.previous.base.flat = some fm at hfm
      rw [ht'.store.hints.prevFlat] at hfm; cases hfm
    namesWF := hwf.namesWF
    declsFlat := hwf.declsFlat
    nameMapFlat := hwf.nameMapFlat
    storeLevelsWF := hwf.storeLevelsWF
    storeLevelMapFlat := hwf.storeLevelMapFlat }
  exact ⟨hp.withTerms ht' hpre, hpre, rfl, rfl, hwf', rfl, hstrs⟩

private theorem quote_node_core {own : Option InputId} {en : nbe.Engine}
    {node : expr_ast.Node} {out : U32 × term.Terms} {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (hne : ∀ str, node ≠ .Str str)
    (run : (Twin.Body.Kernel.term.Terms.node en.t node).eval
      (Twin.Body.Kernel.term.Terms.node en.t node).entry q = .ok (out, rest)) :
    QuoteCore en { en with t := out.2 } ∧ out.1.val < termLen out.2.scope := by
  have hcall : term.Terms.node en.t node = .ok out :=
    term.Terms.node_src hp.terms.store.terms.store hp.terms.levels.mem
      (hp.terms.store.hints.hintBasesUnpacked) legal run
  obtain ⟨ht, hpre, hbound, _⟩ := terms_node_terms_frame hp.terms hcall
  have hu := (terms_node_spec hp.terms.store.terms.store hcall).1
  have hmap : Layered.Nbe.LevelMapFlatOK out.2.u := by
    rw [hu]; exact hwf.termLevelMapFlat
  have hstrs := quote_terms_node_strs_eq hne hcall
  exact ⟨quoteCore_withMap hwf hp ht hpre hmap hstrs, hbound⟩

private theorem quote_constant_core {own : Option InputId} {en : nbe.Engine}
    {nm : U32} {us : Slice U32} {out : U32 × term.Terms}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.constant en.t nm us).eval
      (Twin.Body.Kernel.term.Terms.constant en.t nm us).entry q = .ok (out, rest)) :
    QuoteCore en { en with t := out.2 } ∧ out.1.val < termLen out.2.scope := by
  have hcall : term.Terms.constant en.t nm us = .ok out :=
    term.Terms.constant_src hp.terms.store.terms.store hp.terms.levels.mem
      (hp.terms.store.hints.hintBasesUnpacked) legal run
  unfold term.Terms.constant at hcall
  obtain ⟨ua, _, hnode⟩ := bind_eq_ok hcall
  obtain ⟨ht, hpre, hbound, _⟩ := terms_node_terms_frame hp.terms hnode
  have hu := (terms_node_spec hp.terms.store.terms.store hnode).1
  have hmap : Layered.Nbe.LevelMapFlatOK out.2.u := by
    rw [hu]; exact hwf.termLevelMapFlat
  have hstrs := quote_terms_node_strs_eq (node := .Const nm ua)
    (by intro str h; cases h) hnode
  exact ⟨quoteCore_withMap hwf hp ht hpre hmap hstrs, hbound⟩

private theorem quote_app_core {own : Option InputId} {en : nbe.Engine}
    {f a : U32} {out : U32 × term.Terms} {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.app en.t f a).eval
      (Twin.Body.Kernel.term.Terms.app en.t f a).entry q = .ok (out, rest)) :
    QuoteCore en { en with t := out.2 } ∧ out.1.val < termLen out.2.scope := by
  rw [Twin.Body.Kernel.term.Terms.app.eq_body] at run
  exact quote_node_core hwf hp legal (by intro str h; cases h) run

private theorem quote_node_action {own : Option InputId} {rows : U32 → Option env.Decl}
    {en : nbe.Engine} {node : expr_ast.Node} {out : U32 × term.Terms}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.node en.t node).eval
      (Twin.Body.Kernel.term.Terms.node en.t node).entry q = .ok (out, rest))
    (hne : ∀ str, node ≠ .Str str)
    (hnd : NodeNamesIn (arenaLen en.env.names) node) :
    QuoteAction rows en { en with t := out.2 } ∧ out.1.val < termLen out.2.scope := by
  have hcall : term.Terms.node en.t node = .ok out :=
    term.Terms.node_src hp.terms.store.terms.store hp.terms.levels.mem
      (hp.terms.store.hints.hintBasesUnpacked) legal run
  obtain ⟨ht, hpre, hbound, _⟩ := terms_node_terms_frame hp.terms hcall
  have hu := (terms_node_spec hp.terms.store.terms.store hcall).1
  have hmap : Layered.Nbe.LevelMapFlatOK out.2.u := by
    rw [hu]; exact hwf.termLevelMapFlat
  have hstrs := quote_terms_node_strs_eq hne hcall
  have names : WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows { en with t := out.2 } :=
    fun w => quoteWorkerNames_withTerms w (terms_node_phys_frame hp.terms w.tNames hnd hcall).2.1
  exact ⟨⟨quoteCore_withMap hwf hp ht hpre hmap hstrs, names⟩, hbound⟩

private theorem quote_node_names {rows : U32 → Option env.Decl} {en : nbe.Engine}
    {node : expr_ast.Node} {out : U32 × term.Terms}
    (hp : EngineTermsPhysOK en)
    (hnd : NodeNamesIn (arenaLen en.env.names) node)
    (hcall : term.Terms.node en.t node = .ok out)
    (w : WorkerEngineNamesOK rows en) :
    WorkerEngineNamesOK rows { en with t := out.2 } :=
  quoteWorkerNames_withTerms w (terms_node_phys_frame hp.terms w.tNames hnd hcall).2.1

private abbrev QuoteIn (i : Fin 4) := Twin.Body.Kernel.nbe.Engine.quote.In i

private abbrev QuoteOut (i : Fin 4) := Twin.Body.Kernel.nbe.Engine.quote.Out i

private abbrev QuoteCalls :=
  (i : Fin 4) → QuoteIn i → Leap.Host.Core pureSignature (QuoteOut i)

private abbrev QuoteIh (own : Option InputId) (rows : U32 → Option env.Decl)
    (calls : QuoteCalls) :=
  ∀ (i : Fin 4) (x : QuoteIn i),
    Leap.Host.Occurrence.CoreSpec (quoteWorkerSpec own rows i x) (calls i x)

private theorem quote_worker_step0 (own : Option InputId) (rows : U32 → Option env.Decl)
    (calls : QuoteCalls) (ih : QuoteIh own rows calls)
    (x : QuoteIn (0 : Fin 4)) (q : Cursor pureSignature)
    (out : QuoteOut (0 : Fin 4)) (rest : Cursor pureSignature)
    (run : (Twin.Body.Kernel.nbe.Engine.quote.members (0 : Fin 4) x).evalWith calls
      (Twin.Body.Kernel.nbe.Engine.quote.members (0 : Fin 4) x).entry q = .ok (out, rest)) :
    quoteWorkerSpec own rows (0 : Fin 4) x q out rest := by
    have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
    refine ⟨member_prefix consumed _ _ run, ?_⟩
    intro legal wf hp hbpre
    rcases x with ⟨en, v⟩
    rcases out with ⟨res, en'⟩
    dsimp only [quoteEngineIn, quoteEngineOut, quoteBoundPre, quoteBound] at wf hp hbpre ⊢
    change (Twin.Body.Kernel.nbe.Engine.quote.member (en, v)).evalWith calls _ q =
      .ok ((res, en'), rest) at run
    unfold Twin.Body.Kernel.nbe.Engine.quote.member at run
    obtain ⟨depth, _, run⟩ := bind_lift_ok run
    by_cases tooDeep : depth > en.depth_limit
    · replace run := (evalWith_dite_pos tooDeep).symm.trans run
      have finish := (MBody.evalWith_lift_ok run).1
      obtain ⟨d, _, finish⟩ := bind_eq_ok finish
      obtain ⟨⟨fail, en₁⟩, failRun, finish⟩ := bind_eq_ok finish
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      have wfr : EvalTransferWF { en with depth := d } := quote_wf_depth wf d
      have hpr : EngineTermsPhysOK { en with depth := d } :=
        quoteTermsPhys_withDepth hp d
      have act := quoteAction_inDepth (depth := d)
        (quotePost_action (quote_fail_depth_limit_post (rows := rows) wfr hpr failRun))
      exact ⟨act.1, (fun e he => by cases he), act.2⟩
    · replace run := (evalWith_dite_neg tooDeep).symm.trans run
      obtain ⟨⟨r, en₁⟩, mid, step, run⟩ := bind_call_ok run
      obtain ⟨core, bound, names⟩ :=
        (ih (1 : Fin 4) (v, { en with depth := depth }) q (r, en₁) mid step).2
          legal (quote_wf_depth wf depth) (quoteTermsPhys_withDepth hp depth) trivial
      have act := quoteAction_inDepth (depth := depth) ⟨core, names⟩
      obtain ⟨dOut, _, finish⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      have actOut := quoteAction_outDepth act dOut
      exact ⟨actOut.1, bound, actOut.2⟩

start_proof quote_worker_step1 (own : Option InputId) (rows : U32 → Option env.Decl)
    (calls : QuoteCalls) (ih : QuoteIh own rows calls)
    (x : QuoteIn (1 : Fin 4)) (q : Cursor pureSignature)
    (out : QuoteOut (1 : Fin 4)) (rest : Cursor pureSignature)
    (run : (Twin.Body.Kernel.nbe.Engine.quote.members (1 : Fin 4) x).evalWith calls
      (Twin.Body.Kernel.nbe.Engine.quote.members (1 : Fin 4) x).entry q = .ok (out, rest)) :
    quoteWorkerSpec own rows (1 : Fin 4) x q out rest := by
    have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
    refine ⟨member_prefix consumed _ _ run, ?_⟩
    intro legal wf hp hbpre
    rcases x with ⟨v, en⟩
    rcases out with ⟨res, en'⟩
    dsimp only [quoteEngineIn, quoteEngineOut, quoteBoundPre, quoteBound] at wf hp hbpre ⊢
    change (Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member
      (v, en)).evalWith calls _ q = .ok ((res, en'), rest) at run
    unfold Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member at run
    obtain ⟨view, viewEq, run⟩ := bind_lift_ok run
    obtain ⟨val, valEq, run⟩ := bind_lift_ok run
    dsimp only at viewEq valEq
    cases val with
    | «Sort» l =>
      obtain ⟨⟨l', enL⟩, mid, levelRun, run⟩ := bind_body_ok run
      obtain ⟨_, pre⟩ := body_prefix _ _ levelRun
      have readLevel := quote_export_level_post (rows := rows) wf hp legal levelRun
      have levelAct := quotePost_action readLevel
      obtain ⟨⟨e0, t0⟩, _, nodeRun, run⟩ := bind_body_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
      have nodePost := quote_node_post (own := own) (rows := rows)
        (quotePost_wf readLevel) (quotePost_phys readLevel)
        (allReplies_suffix (pre ▸ legal)) (node := .«Sort» l') nodeRun
        (by intro str h; cases h) (fun _ => trivial)
      have combo := quoteAction_trans levelAct (quotePost_action nodePost.1)
      refine ⟨combo.1, ?_, combo.2⟩
      dsimp only at nodePost
      intro e h
      cases h
      exact nodePost.2
    | Nat n =>
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨⟨e0, t0⟩, _, nodeRun, run⟩ := bind_body_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
      have nodePost := quote_node_post (own := own) (rows := rows) wf hp legal nodeRun
        (by intro str h; cases h) (fun _ => trivial)
      refine ⟨quotePost_core nodePost.1, ?_, quotePost_workerNames nodePost.1⟩
      dsimp only at nodePost
      intro e h; cases h; exact nodePost.2
    | Str e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
      have hv := nbe.Engine.view.phys_kept en.t en view viewEq hp.terms (quoteToFixed hp)
      have he := nbe.View.val.phys_kept en.t view v (.Str e) valEq hp.terms hv
      refine ⟨quoteCore_refl wf hp, ?_, id⟩
      intro x hx
      cases hx
      exact he
    | Unused =>
      obtain ⟨⟨_, _⟩, failEq, finish⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      have post := quote_fail_str_post (rows := rows) wf hp failEq
      exact ⟨quotePost_core post, (fun e he => by cases he), quotePost_workerNames post⟩
    | Lam _ _ _ => ?quoteBinderLam
    | Pi _ _ _ => ?quoteBinderPi
    | LamType _ _ _ => ?quoteBinderLamType
    | Neutral head sp =>
      obtain ⟨result, mid, step, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨_, pre⟩ := member_prefix consumed _ _ step
      have legal₁ := allReplies_suffix (pre ▸ legal)
      have readHead :
          (match result with
          | .inl out =>
            match out with
            | ⟨en₁, _, _, expr⟩ =>
              QuoteCore en en₁ ∧ expr.val < termLen en₁.t.scope ∧
                (WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows en₁)
          | .inr out => QuoteCore en out.2 ∧
              (∀ e, out.1 = .Ok e → e.val < termLen out.2.t.scope) ∧
              (WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows out.2)) := by
        cases head with
        | Var level _ =>
          by_cases outOfScope : level >= en.d
          · replace step := (evalWith_dite_pos outOfScope).symm.trans step
            obtain ⟨⟨_, _⟩, failEq, finish⟩ := bind_eq_ok (MBody.evalWith_lift_ok step).1
            cases Result.ok_injective finish
            have post := quote_fail_str_post (rows := rows) wf hp failEq
            exact ⟨quotePost_core post, (fun e he => by cases he), quotePost_workerNames post⟩
          · replace step := (evalWith_dite_neg outOfScope).symm.trans step
            obtain ⟨_, _, step⟩ := bind_lift_ok step
            obtain ⟨_, _, step⟩ := bind_lift_ok step
            obtain ⟨⟨_, _⟩, _, node, step⟩ := bind_body_ok step
            cases Result.ok_injective (MBody.evalWith_lift_ok step).1
            have post := quote_node_post (own := own) (rows := rows) wf hp legal node
              (by intro str h; cases h) (fun _ => trivial)
            exact ⟨quotePost_core post.1, post.2, quotePost_workerNames post.1⟩
        | Local id =>
          obtain ⟨_, _, step⟩ := bind_lift_ok step
          obtain ⟨_, _, step⟩ := bind_lift_ok step
          obtain ⟨⟨_, _⟩, _, node, step⟩ := bind_body_ok step
          cases Result.ok_injective (MBody.evalWith_lift_ok step).1
          have post := quote_node_post (own := own) (rows := rows) wf hp legal node
            (by intro str h; cases h) (fun _ => trivial)
          exact ⟨quotePost_core post.1, post.2, quotePost_workerNames post.1⟩
        | Proj n idx target =>
          obtain ⟨⟨r, en₁⟩, mid, call, step⟩ := bind_call_ok step
          obtain ⟨⟨_, pre'⟩, ihPost⟩ := ih (0 : Fin 4) (en, target) q (r, en₁) mid call
          obtain ⟨tCore, tBound, tNames⟩ := ihPost legal wf hp trivial
          cases r with
          | Err _ =>
            cases Result.ok_injective (MBody.evalWith_lift_ok step).1
            exact ⟨tCore, (fun e he => by cases he), tNames⟩
          | Ok val' =>
            obtain ⟨⟨eOut, tOut⟩, _, nodeRun, step⟩ := bind_body_ok step
            cases Result.ok_injective (MBody.evalWith_lift_ok step).1
            have legal' := allReplies_suffix (pre' ▸ legal)
            have hcall : term.Terms.node en₁.t (.Proj n idx val') = .ok (eOut, tOut) :=
              term.Terms.node_src (quoteCore_phys tCore).terms.store.terms.store
                (quoteCore_phys tCore).terms.levels.mem
                (quoteCore_phys tCore).terms.store.hints.hintBasesUnpacked
                legal' nodeRun
            obtain ⟨nCore, nBound⟩ := quote_node_core (own := own)
              (quoteCore_wf tCore) (quoteCore_phys tCore)
              legal' (by intro str h; cases h) nodeRun
            have henv : en₁.env = en.env := quoteCore_env tCore
            have names : WorkerEngineNamesOK rows en →
                WorkerEngineNamesOK rows { en₁ with t := tOut } := by
              intro w
              have w₁ := tNames w
              have hval := quote_viewValNames w viewEq valEq
              have hname : NodeNamesIn (arenaLen en₁.env.names) (.Proj n idx val') := by
                rw [henv]; exact hval
              exact quote_node_names (en := en₁) (node := .Proj n idx val')
                (quoteCore_phys tCore) hname hcall w₁
            have total : QuoteAction rows en { en₁ with t := tOut } :=
              ⟨quoteCore_trans tCore nCore, names⟩
            exact ⟨total.1, nBound, total.2⟩
        | Const n ls cls =>
          obtain ⟨view₁, viewEq₁, step⟩ := bind_lift_ok step
          dsimp only at viewEq₁
          cases Result.ok_injective (viewEq.symm.trans viewEq₁)
          obtain ⟨_, _, step⟩ := bind_lift_ok step
          obtain ⟨_, _, step⟩ := bind_lift_ok step
          obtain ⟨⟨enLevel, lv⟩, mid, levelsRun, step⟩ := bind_body_ok step
          obtain ⟨_, pre'⟩ := body_prefix _ _ levelsRun
          have readLevels := quote_levels_post (own := own) (rows := rows)
            wf hp legal levelsRun
          have legal' := allReplies_suffix (pre' ▸ legal)
          obtain ⟨⟨e0, t0⟩, _, constant, step⟩ := bind_body_ok step
          cases Result.ok_injective (MBody.evalWith_lift_ok step).1
          obtain ⟨cCore, cBound⟩ := quote_constant_core (own := own)
            (quoteCore_wf readLevels.1) (quoteCore_phys readLevels.1) legal' constant
          have henv : enLevel.env = en.env := quoteCore_env readLevels.1
          have names : WorkerEngineNamesOK rows en →
              WorkerEngineNamesOK rows { enLevel with t := t0 } := by
            intro w
            have wL := readLevels.2 w
            have hval := quote_viewValNames w viewEq valEq
            have hname : n.val < arenaLen enLevel.env.names := by
              rw [henv]; exact hval
            have post := quote_constant_post (own := own) (rows := rows)
              (quoteCore_wf readLevels.1) (quoteCore_phys readLevels.1)
              legal' hname constant
            exact quotePost_workerNames post.1 wL
          have total : QuoteAction rows en { enLevel with t := t0 } :=
            ⟨quoteCore_trans readLevels.1 cCore, names⟩
          exact ⟨total.1, cBound, total.2⟩
      cases result with
      | inr out =>
        rcases out with ⟨r, en₁⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
        obtain ⟨hCore, hBound, hNames⟩ := readHead
        exact ⟨hCore, hBound, hNames⟩
      | inl out =>
        rcases out with ⟨en₁, head₁, spine₁, expr⟩
        obtain ⟨hCore, hBound, hNames⟩ := readHead
        obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨spineNodes, _, run⟩ := bind_lift_ok run
        obtain ⟨len, _, run⟩ := bind_lift_ok run
        obtain ⟨finish, mid₂, readSpine, run⟩ := bind_call_ok run
        obtain ⟨_, ihSpine⟩ :=
          ih (3 : Fin 4) ({ start := 0#usize, «end» := len }, en₁, expr, spineNodes.start)
            mid finish mid₂ readSpine
        obtain ⟨sCore, sBound, sNames⟩ :=
          ihSpine legal₁ (quoteCore_wf hCore) (quoteCore_phys hCore) hBound
        have total : QuoteAction rows en _ := ⟨quoteCore_trans hCore sCore, fun w =>
          sNames (hNames w)⟩
        cases finish with
        | inl f =>
          rcases f with ⟨enF, hF⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
          dsimp only [quoteBound] at sBound
          exact ⟨total.1, (fun e he => by cases he; exact sBound), total.2⟩
        | inr f =>
          rcases f with ⟨resF, enF⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
          dsimp only [quoteBound] at sBound
          exact ⟨total.1, sBound, total.2⟩

resume_proof quote_worker_step1 := by
  obtain ⟨⟨r, en₀⟩, mid, domainRun, run⟩ := bind_body_ok run
  obtain ⟨_, pre⟩ := body_prefix _ _ domainRun
  have legal₀ := allReplies_suffix (pre ▸ legal)
  have domainPost := quote_lam_domain_post (own := own) (rows := rows) wf hp legal domainRun
  have domainAct := quotePost_action domainPost
  cases r with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
    exact ⟨domainAct.1, (fun e he => by cases he), domainAct.2⟩
  | Ok dom =>
    obtain ⟨⟨r₁, en₁⟩, mid₁, call, run⟩ := bind_call_ok run
    obtain ⟨⟨_, pre₁⟩, ihPost⟩ := ih (0 : Fin 4) (en₀, dom) mid (r₁, en₁) mid₁ call
    obtain ⟨qCore, qBound, qNames⟩ :=
      ihPost legal₀ (quoteCore_wf domainAct.1) (quoteCore_phys domainAct.1) trivial
    have post₁ : QuoteAction rows en en₁ := ⟨quoteCore_trans domainAct.1 qCore,
      fun w => qNames (domainAct.2 w)⟩
    have legal₁ := allReplies_suffix (pre₁ ▸ legal₀)
    cases r₁ with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
      exact ⟨post₁.1, (fun e he => by cases he), post₁.2⟩
    | Ok domExpr =>
      obtain ⟨⟨arg, en₂⟩, freshEq, run⟩ := bind_lift_ok run
      have freshPost := quote_fresh_post (rows := rows)
        (quoteCore_wf post₁.1) (quoteCore_phys post₁.1) freshEq
      have freshAct := quotePost_action freshPost
      have post₂ := quoteAction_trans post₁ freshAct
      obtain ⟨d, _, run⟩ := bind_lift_ok run
      obtain ⟨⟨r₂, en₃⟩, mid₂, call₂, run⟩ := bind_call_ok run
      dsimp only at call₂
      have postShift := quoteAction_outD post₂ d
      obtain ⟨⟨_, pre₂⟩, ih2Post⟩ :=
        ih (2 : Fin 4) ({ en₂ with d := d }, v, arg) mid₁ (r₂, en₃) mid₂ call₂
      obtain ⟨bCore, bBound, bNames⟩ :=
        ih2Post legal₁ (quoteCore_wf postShift.1) (quoteCore_phys postShift.1) trivial
      have bodyAct : QuoteAction rows { en₂ with d := d } en₃ :=
        ⟨bCore, bNames⟩
      have combined := quoteAction_trans postShift bodyAct
      have legal₂ := allReplies_suffix (pre₂ ▸ legal₁)
      obtain ⟨d', _, run⟩ := bind_lift_ok run
      cases r₂ with
      | Err _ =>
        have combShift := quoteAction_outD combined d'
        obtain ⟨⟨f', en₅⟩, failEq, finish⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
        have failPost := quote_binder_failure_post (rows := rows)
          (quoteCore_wf combShift.1) (quoteCore_phys combShift.1) failEq
        have total := quoteAction_trans combShift (quotePost_action failPost)
        exact ⟨total.1, (fun e he => by cases he), total.2⟩
      | Ok bodyExpr =>
        have combShift := quoteAction_outD combined d'
        obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨isLam, _, run⟩ := bind_lift_ok run
        by_cases isLamTrue : isLam = true
        · replace run := (evalWith_dite_pos isLamTrue).symm.trans run
          obtain ⟨⟨e0, t0⟩, _, nodeRun, run⟩ := bind_body_ok run
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
          have nodePost := quote_node_action (own := own) (rows := rows)
            (node := .Lam domExpr bodyExpr) (out := (e0, t0))
            (quoteCore_wf combShift.1) (quoteCore_phys combShift.1)
            legal₂ nodeRun (by intro str h; cases h) (by trivial)
          have total := quoteAction_trans combShift nodePost.1
          refine ⟨total.1, ?_, total.2⟩
          intro e he; cases he
          change e0.val < termLen t0.scope
          dsimp only at nodePost
          exact nodePost.2
        · replace run := (evalWith_dite_neg isLamTrue).symm.trans run
          obtain ⟨⟨e0, t0⟩, _, nodeRun, run⟩ := bind_body_ok run
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
          have nodePost := quote_node_action (own := own) (rows := rows)
            (node := .Pi domExpr bodyExpr) (out := (e0, t0))
            (quoteCore_wf combShift.1) (quoteCore_phys combShift.1)
            legal₂ nodeRun (by intro str h; cases h) (by trivial)
          have total := quoteAction_trans combShift nodePost.1
          refine ⟨total.1, ?_, total.2⟩
          intro e he; cases he
          change e0.val < termLen t0.scope
          dsimp only at nodePost
          exact nodePost.2

resume_proof quote_worker_step1 := by
  obtain ⟨⟨r, en₀⟩, mid, domainRun, run⟩ := bind_body_ok run
  obtain ⟨_, pre⟩ := body_prefix _ _ domainRun
  have legal₀ := allReplies_suffix (pre ▸ legal)
  have domainPost := quote_lam_domain_post (own := own) (rows := rows) wf hp legal domainRun
  have domainAct := quotePost_action domainPost
  cases r with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
    exact ⟨domainAct.1, (fun e he => by cases he), domainAct.2⟩
  | Ok dom =>
    obtain ⟨⟨r₁, en₁⟩, mid₁, call, run⟩ := bind_call_ok run
    obtain ⟨⟨_, pre₁⟩, ihPost⟩ := ih (0 : Fin 4) (en₀, dom) mid (r₁, en₁) mid₁ call
    obtain ⟨qCore, qBound, qNames⟩ :=
      ihPost legal₀ (quoteCore_wf domainAct.1) (quoteCore_phys domainAct.1) trivial
    have post₁ : QuoteAction rows en en₁ := ⟨quoteCore_trans domainAct.1 qCore,
      fun w => qNames (domainAct.2 w)⟩
    have legal₁ := allReplies_suffix (pre₁ ▸ legal₀)
    cases r₁ with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
      exact ⟨post₁.1, (fun e he => by cases he), post₁.2⟩
    | Ok domExpr =>
      obtain ⟨⟨arg, en₂⟩, freshEq, run⟩ := bind_lift_ok run
      have freshPost := quote_fresh_post (rows := rows)
        (quoteCore_wf post₁.1) (quoteCore_phys post₁.1) freshEq
      have freshAct := quotePost_action freshPost
      have post₂ := quoteAction_trans post₁ freshAct
      obtain ⟨d, _, run⟩ := bind_lift_ok run
      obtain ⟨⟨r₂, en₃⟩, mid₂, call₂, run⟩ := bind_call_ok run
      dsimp only at call₂
      have postShift := quoteAction_outD post₂ d
      obtain ⟨⟨_, pre₂⟩, ih2Post⟩ :=
        ih (2 : Fin 4) ({ en₂ with d := d }, v, arg) mid₁ (r₂, en₃) mid₂ call₂
      obtain ⟨bCore, bBound, bNames⟩ :=
        ih2Post legal₁ (quoteCore_wf postShift.1) (quoteCore_phys postShift.1) trivial
      have bodyAct : QuoteAction rows { en₂ with d := d } en₃ :=
        ⟨bCore, bNames⟩
      have combined := quoteAction_trans postShift bodyAct
      have legal₂ := allReplies_suffix (pre₂ ▸ legal₁)
      obtain ⟨d', _, run⟩ := bind_lift_ok run
      cases r₂ with
      | Err _ =>
        have combShift := quoteAction_outD combined d'
        obtain ⟨⟨f', en₅⟩, failEq, finish⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
        have failPost := quote_binder_failure_post (rows := rows)
          (quoteCore_wf combShift.1) (quoteCore_phys combShift.1) failEq
        have total := quoteAction_trans combShift (quotePost_action failPost)
        exact ⟨total.1, (fun e he => by cases he), total.2⟩
      | Ok bodyExpr =>
        have combShift := quoteAction_outD combined d'
        obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨isLam, _, run⟩ := bind_lift_ok run
        by_cases isLamTrue : isLam = true
        · replace run := (evalWith_dite_pos isLamTrue).symm.trans run
          obtain ⟨⟨e0, t0⟩, _, nodeRun, run⟩ := bind_body_ok run
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
          have nodePost := quote_node_action (own := own) (rows := rows)
            (node := .Lam domExpr bodyExpr) (out := (e0, t0))
            (quoteCore_wf combShift.1) (quoteCore_phys combShift.1)
            legal₂ nodeRun (by intro str h; cases h) (by trivial)
          have total := quoteAction_trans combShift nodePost.1
          refine ⟨total.1, ?_, total.2⟩
          intro e he; cases he
          change e0.val < termLen t0.scope
          dsimp only at nodePost
          exact nodePost.2
        · replace run := (evalWith_dite_neg isLamTrue).symm.trans run
          obtain ⟨⟨e0, t0⟩, _, nodeRun, run⟩ := bind_body_ok run
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
          have nodePost := quote_node_action (own := own) (rows := rows)
            (node := .Pi domExpr bodyExpr) (out := (e0, t0))
            (quoteCore_wf combShift.1) (quoteCore_phys combShift.1)
            legal₂ nodeRun (by intro str h; cases h) (by trivial)
          have total := quoteAction_trans combShift nodePost.1
          refine ⟨total.1, ?_, total.2⟩
          intro e he; cases he
          change e0.val < termLen t0.scope
          dsimp only at nodePost
          exact nodePost.2

finish_proof quote_worker_step1 := by
  obtain ⟨⟨r, en₀⟩, mid, domainRun, run⟩ := bind_body_ok run
  obtain ⟨_, pre⟩ := body_prefix _ _ domainRun
  have legal₀ := allReplies_suffix (pre ▸ legal)
  have domainPost := quote_lam_domain_post (own := own) (rows := rows) wf hp legal domainRun
  have domainAct := quotePost_action domainPost
  cases r with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
    exact ⟨domainAct.1, (fun e he => by cases he), domainAct.2⟩
  | Ok dom =>
    obtain ⟨⟨r₁, en₁⟩, mid₁, call, run⟩ := bind_call_ok run
    obtain ⟨⟨_, pre₁⟩, ihPost⟩ := ih (0 : Fin 4) (en₀, dom) mid (r₁, en₁) mid₁ call
    obtain ⟨qCore, qBound, qNames⟩ :=
      ihPost legal₀ (quoteCore_wf domainAct.1) (quoteCore_phys domainAct.1) trivial
    have post₁ : QuoteAction rows en en₁ := ⟨quoteCore_trans domainAct.1 qCore,
      fun w => qNames (domainAct.2 w)⟩
    have legal₁ := allReplies_suffix (pre₁ ▸ legal₀)
    cases r₁ with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
      exact ⟨post₁.1, (fun e he => by cases he), post₁.2⟩
    | Ok domExpr =>
      obtain ⟨⟨arg, en₂⟩, freshEq, run⟩ := bind_lift_ok run
      have freshPost := quote_fresh_post (rows := rows)
        (quoteCore_wf post₁.1) (quoteCore_phys post₁.1) freshEq
      have freshAct := quotePost_action freshPost
      have post₂ := quoteAction_trans post₁ freshAct
      obtain ⟨d, _, run⟩ := bind_lift_ok run
      obtain ⟨⟨r₂, en₃⟩, mid₂, call₂, run⟩ := bind_call_ok run
      dsimp only at call₂
      have postShift := quoteAction_outD post₂ d
      obtain ⟨⟨_, pre₂⟩, ih2Post⟩ :=
        ih (2 : Fin 4) ({ en₂ with d := d }, v, arg) mid₁ (r₂, en₃) mid₂ call₂
      obtain ⟨bCore, bBound, bNames⟩ :=
        ih2Post legal₁ (quoteCore_wf postShift.1) (quoteCore_phys postShift.1) trivial
      have bodyAct : QuoteAction rows { en₂ with d := d } en₃ :=
        ⟨bCore, bNames⟩
      have combined := quoteAction_trans postShift bodyAct
      have legal₂ := allReplies_suffix (pre₂ ▸ legal₁)
      obtain ⟨d', _, run⟩ := bind_lift_ok run
      cases r₂ with
      | Err _ =>
        have combShift := quoteAction_outD combined d'
        obtain ⟨⟨f', en₅⟩, failEq, finish⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
        have failPost := quote_binder_failure_post (rows := rows)
          (quoteCore_wf combShift.1) (quoteCore_phys combShift.1) failEq
        have total := quoteAction_trans combShift (quotePost_action failPost)
        exact ⟨total.1, (fun e he => by cases he), total.2⟩
      | Ok bodyExpr =>
        have combShift := quoteAction_outD combined d'
        obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨isLam, _, run⟩ := bind_lift_ok run
        by_cases isLamTrue : isLam = true
        · replace run := (evalWith_dite_pos isLamTrue).symm.trans run
          obtain ⟨⟨e0, t0⟩, _, nodeRun, run⟩ := bind_body_ok run
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
          have nodePost := quote_node_action (own := own) (rows := rows)
            (node := .Lam domExpr bodyExpr) (out := (e0, t0))
            (quoteCore_wf combShift.1) (quoteCore_phys combShift.1)
            legal₂ nodeRun (by intro str h; cases h) (by trivial)
          have total := quoteAction_trans combShift nodePost.1
          refine ⟨total.1, ?_, total.2⟩
          intro e he; cases he
          change e0.val < termLen t0.scope
          dsimp only at nodePost
          exact nodePost.2
        · replace run := (evalWith_dite_neg isLamTrue).symm.trans run
          obtain ⟨⟨e0, t0⟩, _, nodeRun, run⟩ := bind_body_ok run
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
          have nodePost := quote_node_action (own := own) (rows := rows)
            (node := .Pi domExpr bodyExpr) (out := (e0, t0))
            (quoteCore_wf combShift.1) (quoteCore_phys combShift.1)
            legal₂ nodeRun (by intro str h; cases h) (by trivial)
          have total := quoteAction_trans combShift nodePost.1
          refine ⟨total.1, ?_, total.2⟩
          intro e he; cases he
          change e0.val < termLen t0.scope
          dsimp only at nodePost
          exact nodePost.2

private theorem quote_worker_step2 (own : Option InputId) (rows : U32 → Option env.Decl)
    (calls : QuoteCalls) (ih : QuoteIh own rows calls)
    (x : QuoteIn (2 : Fin 4)) (q : Cursor pureSignature)
    (out : QuoteOut (2 : Fin 4)) (rest : Cursor pureSignature)
    (run : (Twin.Body.Kernel.nbe.Engine.quote.members (2 : Fin 4) x).evalWith calls
      (Twin.Body.Kernel.nbe.Engine.quote.members (2 : Fin 4) x).entry q = .ok (out, rest)) :
    quoteWorkerSpec own rows (2 : Fin 4) x q out rest := by
    have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
    refine ⟨member_prefix consumed _ _ run, ?_⟩
    intro legal wf hp hbpre
    rcases x with ⟨en, v, arg⟩
    rcases out with ⟨res, en'⟩
    dsimp only [quoteEngineIn, quoteEngineOut, quoteBoundPre, quoteBound] at wf hp hbpre ⊢
    change (Twin.Body.Kernel.nbe.Engine.quote_body.member (en, v, arg)).evalWith calls _ q =
      .ok ((res, en'), rest) at run
    unfold Twin.Body.Kernel.nbe.Engine.quote_body.member at run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨isLam, _, run⟩ := bind_lift_ok run
    have finishBranch : ∀ {r : core.result.Result nbe.V nbe.Fail} {en₁ mid} {b : MBody pureSignature (Fin 4)
        Twin.Body.Kernel.nbe.Engine.quote.In Twin.Body.Kernel.nbe.Engine.quote.Out
        (core.result.Result U32 nbe.Fail × nbe.Engine)},
        (match r with
        | .Err err => b = .lift (.ok (.Err err, en₁))
        | .Ok val => b = .call (0 : Fin 4) (en₁, val)) →
        AllReplies (LegalReply pureClosures own) mid →
        QuotePost rows en en₁ →
        b.evalWith calls b.entry mid = .ok ((res, en'), rest) →
        QuoteCore en en' ∧ quoteBound (2 : Fin 4) (res, en') ∧
          (WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows en') := by
      intro r en₁ mid b shape legal₁ step ran
      cases r with
      | Err err =>
        subst b
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok ran).1)
        exact ⟨quotePost_core step, (fun e he => by cases he), quotePost_workerNames step⟩
      | Ok val =>
        subst b
        obtain ⟨qCore, qBound, qNames⟩ :=
          (ih (0 : Fin 4) (en₁, val) mid (res, en') rest
            (MBody.evalWith_call_ok ran)).2 legal₁ (quotePost_wf step) (quotePost_phys step) trivial
        exact ⟨quoteCore_trans (quotePost_core step) qCore, qBound,
          fun w => qNames (quotePost_workerNames step w)⟩
    by_cases isLamTrue : isLam = true
    · replace run := (evalWith_dite_pos isLamTrue).symm.trans run
      obtain ⟨⟨r, en₁⟩, mid, step, run⟩ := bind_body_ok run
      obtain ⟨_, pre⟩ := body_prefix _ _ step
      exact finishBranch (r := r) (by cases r <;> rfl) (allReplies_suffix (pre ▸ legal))
        (quote_apply_post (own := own) wf hp legal step) run
    · replace run := (evalWith_dite_neg isLamTrue).symm.trans run
      obtain ⟨⟨r, en₁⟩, mid, step, run⟩ := bind_body_ok run
      obtain ⟨_, pre⟩ := body_prefix _ _ step
      exact finishBranch (r := r) (by cases r <;> rfl) (allReplies_suffix (pre ▸ legal))
        (quote_instantiate_post (own := own) wf hp legal step) run

private theorem quote_worker_step3 (own : Option InputId) (rows : U32 → Option env.Decl)
    (calls : QuoteCalls) (ih : QuoteIh own rows calls)
    (x : QuoteIn (3 : Fin 4)) (q : Cursor pureSignature)
    (out : QuoteOut (3 : Fin 4)) (rest : Cursor pureSignature)
    (run : (Twin.Body.Kernel.nbe.Engine.quote.members (3 : Fin 4) x).evalWith calls
      (Twin.Body.Kernel.nbe.Engine.quote.members (3 : Fin 4) x).entry q = .ok (out, rest)) :
    quoteWorkerSpec own rows (3 : Fin 4) x q out rest := by
    have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
    refine ⟨member_prefix consumed _ _ run, ?_⟩
    intro legal wf hp hbpre
    rcases x with ⟨iter, en, expr, start⟩
    dsimp only [quoteEngineIn, quoteBoundPre, quoteBound] at wf hp hbpre ⊢
    change expr.val < termLen en.t.scope at hbpre
    change (Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.member
      (iter, en, expr, start)).evalWith calls _ q = .ok (out, rest) at run
    unfold Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.member at run
    obtain ⟨⟨next, iter'⟩, _, run⟩ := bind_lift_ok run
    cases next with
    | none =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      refine ⟨quoteCore_refl wf hp, ?_, id⟩
      exact hbpre
    | some idx =>
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨arg, _, run⟩ := bind_lift_ok run
      obtain ⟨⟨r, en₁⟩, mid, call, run⟩ := bind_call_ok run
      obtain ⟨⟨_, pre⟩, ihPost⟩ := ih (0 : Fin 4) (en, arg) q (r, en₁) mid call
      obtain ⟨qCore, qBound, qNames⟩ := ihPost legal wf hp trivial
      have legal₁ := allReplies_suffix (pre ▸ legal)
      cases r with
      | Err err =>
        cases Result.ok_injective (MBody.evalWith_lift_ok run).1
        refine ⟨qCore, ?_, qNames⟩
        intro e he
        cases he
      | Ok val =>
        obtain ⟨⟨expr', terms⟩, mid₂, app, run⟩ := bind_body_ok run
        obtain ⟨_, pre₂⟩ := body_prefix _ _ app
        rw [Twin.Body.Kernel.term.Terms.app.eq_body] at app
        have appPost := quote_node_post (own := own) (rows := rows)
          (quoteCore_wf qCore) (quoteCore_phys qCore) legal₁ app
          (by intro str h; cases h) (fun _ => trivial)
        have post₁ : QuoteAction rows en { en₁ with t := terms } :=
          ⟨quoteCore_trans qCore (quotePost_core appPost.1),
            fun w => quotePost_workerNames appPost.1 (qNames w)⟩
        obtain ⟨sCore, sBound, sNames⟩ :=
          (ih (3 : Fin 4) (iter', { en₁ with t := terms }, expr', start) mid₂ out rest
            (MBody.evalWith_call_ok run)).2 (allReplies_suffix (pre₂ ▸ legal₁))
            (quoteCore_wf post₁.1) (quoteCore_phys post₁.1) appPost.2
        exact ⟨quoteCore_trans post₁.1 sCore, sBound, fun w => sNames (post₁.2 w)⟩

private theorem quote_worker_step (own : Option InputId) (rows : U32 → Option env.Decl) :
    ∀ i x, MBodySpec (quoteWorkerSpec own rows) (quoteWorkerSpec own rows i x)
      (Twin.Body.Kernel.nbe.Engine.quote.members i x) := by
  intro i x calls ih q out rest run
  match i with
  | ⟨0, _⟩ => exact quote_worker_step0 own rows calls ih x q out rest run
  | ⟨1, _⟩ => exact quote_worker_step1 own rows calls ih x q out rest run
  | ⟨2, _⟩ => exact quote_worker_step2 own rows calls ih x q out rest run
  | ⟨3, _⟩ => exact quote_worker_step3 own rows calls ih x q out rest run
  | ⟨n + 4, h⟩ => exact absurd h (by omega)

end QuoteWorkerHelpers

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
  rw [Twin.Body.Kernel.nbe.Engine.quote.eq_body] at hrun
  obtain ⟨core, bound, names⟩ :=
    (Body.mutual_spec (spec := quoteWorkerSpec own rows)
      Twin.Body.Kernel.nbe.Engine.quote.members (quote_worker_step own rows)
      (0 : Fin 4) (en, v) used (res, en') ([] : Cursor pureSignature) hrun).2
      hleg hwf hp trivial
  obtain ⟨hworker, hstrs⟩ := quoteAction_post ⟨core, names⟩
  refine ⟨hworker, hstrs, ?_⟩
  dsimp only [quoteBound] at bound
  exact bound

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
