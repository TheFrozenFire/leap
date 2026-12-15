import Layered.Stateful.EvalPollSimL014
import Layered.Stateful.EvalPollSimRecMutual
import Layered.Stateful.EvalPollSimArbitrary
import Layered.Nbe.TableHas
import Layered.Stateful.EvalPollSimRecBase
import LeapRefinement.Host.Twin.Bodies.L020_1
import LeapRefinement.Host.Twin.Bodies.L021_1
import LeapRefinement.Host.Twin.Reads.L020_0
import LeapRefinement.Host.ReadsCores

set_option autoImplicit false

namespace Layered.Stateful.EvalPollSim

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host.Twin.Body.Kernel.nbe
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement

/-- The first true cancellation poll in a consumed prefix. The tail contains only the
replies consumed after that poll, so a no-resumption fact can constrain it directly. -/
structure FirstTruePoll (used : Cursor pureSignature) where
  before : Cursor pureSignature
  token : limits.CancelToken
  returnedToken : limits.CancelToken
  ticket : Nat
  after : Cursor pureSignature
  cut : used = before ++ ⟨.cancelPoll, token, (true, returnedToken), ticket⟩ :: after
  beforeFalse : AllFalsePolls before

/-- The consumed prefix has a true cancellation poll and no subsequent cancellation poll. -/
def TerminalTruePoll (used : Cursor pureSignature) : Prop :=
  ∃ poll : FirstTruePoll used, AllReplies (fun r => r.site ≠ PureSite.cancelPoll) poll.after

/-- The internal failure that the diagnostic handlers propagate without readback or retry.
An exhausted argument probe has a different status because it sets `aborted`. -/
def EngineCancelled (en : nbe.Engine) : Prop :=
  en.aborted = false ∧ en.budget.reached = some .Cancelled ∧
    ∃ diagnostic, en.failure = some (.Error (.Unsupported diagnostic))

/-- A handler that consumes no poll can extend the trace after a terminating
true poll. Its other replies still belong to the consumed prefix. -/
theorem TerminalTruePoll.append_no_poll {used extra : Cursor pureSignature}
    (stopped : TerminalTruePoll used)
    (tail : AllReplies (fun r => r.site ≠ PureSite.cancelPoll) extra) :
    TerminalTruePoll (used ++ extra) := by
  obtain ⟨poll, noPoll⟩ := stopped
  refine ⟨⟨poll.before, poll.token, poll.returnedToken, poll.ticket, poll.after ++ extra, ?_,
    poll.beforeFalse⟩, ?_⟩
  · simpa only [List.append_assoc, List.cons_append] using congrArg (· ++ extra) poll.cut
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact noPoll _ hr
    · exact tail _ hr

/-- A false-poll run before a terminating true poll only lengthens the
portion of the trace before that poll. -/
theorem TerminalTruePoll.prepend_false {used pre : Cursor pureSignature}
    (stopped : TerminalTruePoll used) (before : AllFalsePolls pre) :
    TerminalTruePoll (pre ++ used) := by
  obtain ⟨poll, noPoll⟩ := stopped
  refine ⟨⟨pre ++ poll.before, poll.token, poll.returnedToken, poll.ticket, poll.after, ?_,
    allFalsePolls_append.mpr ⟨before, poll.beforeFalse⟩⟩, noPoll⟩
  rw [List.append_assoc]
  exact congrArg (pre ++ ·) poll.cut

theorem split_consumed_true_poll
    {q mid rest : Cursor pureSignature}
    (left : ∃ used, q = used ++ mid) (right : ∃ used, mid = used ++ rest) :
    ∃ before after, q = before ++ mid ∧ mid = after ++ rest ∧
      ∀ used, q = used ++ rest → HasTruePoll used →
        HasTruePoll before ∨ (AllFalsePolls before ∧ HasTruePoll after) := by
  obtain ⟨before, eq₁⟩ := left
  obtain ⟨after, eq₂⟩ := right
  refine ⟨before, after, eq₁, eq₂, ?_⟩
  intro used eq hasTrue
  have eq₃ : q = (before ++ after) ++ rest := by rw [eq₁, eq₂, List.append_assoc]
  have same := List.append_cancel_right (eq.symm.trans eq₃)
  subst used
  rcases allFalsePolls_or_hasTruePoll before with falseBefore | trueBefore
  · right
    refine ⟨falseBefore, ?_⟩
    obtain ⟨tok, returned, ticket, mem⟩ := hasTrue
    rcases List.mem_append.mp mem with mem | mem
    · exact False.elim ((allFalsePolls_iff_not_hasTruePoll before).mp falseBefore ⟨tok, returned, ticket, mem⟩)
    · exact ⟨tok, returned, ticket, mem⟩
  · exact .inl trueBefore

theorem FirstTruePoll.of_hasTruePoll {used : Cursor pureSignature}
    (h : HasTruePoll used) : Nonempty (FirstTruePoll used) := by
  induction used with
  | nil =>
    obtain ⟨_, _, _, mem⟩ := h
    cases mem
  | cons reply tail ih =>
    obtain ⟨before, after, left, right, split⟩ :=
      split_consumed_true_poll (q := reply :: tail) (mid := tail) (rest := [])
        ⟨[reply], rfl⟩ ⟨tail, by simp⟩
    have split' := split (reply :: tail) (by simp) h
    have beforeEq : before = [reply] := List.append_cancel_right (left.symm.trans rfl)
    have afterEq : after = tail := by simpa using right.symm
    subst before
    subst after
    rcases split' with first | ⟨falseFirst, hasTail⟩
    · obtain ⟨tok, returned, ticket, mem⟩ := first
      have eq := List.mem_singleton.mp mem
      exact ⟨⟨[], tok, returned, ticket, tail, congrArg (· :: tail) eq.symm, fun _ h => nomatch h⟩⟩
    · obtain ⟨poll⟩ := ih hasTail
      exact ⟨⟨reply :: poll.before, poll.token, poll.returnedToken, poll.ticket, poll.after,
        congrArg (reply :: ·) poll.cut, allFalsePolls_append.mpr ⟨falseFirst, poll.beforeFalse⟩⟩⟩

private def InterruptedFailure (en : nbe.Engine) : Prop :=
  ∃ diagnostic, limits.exceeded .Cancelled = .ok (.Unsupported diagnostic) ∧
    en.failure = some (.Error (.Unsupported diagnostic))

private theorem heartbeat_consumed_poll
    {en en' : nbe.Engine} {res : core.result.Result Unit nbe.Fail} {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.nbe.Engine.heartbeat en).eval
      (Twin.Body.Kernel.nbe.Engine.heartbeat en).entry q = .ok ((res, en'), rest)) :
    ∃ flag token ticket, q = ⟨.cancelPoll, en.budget.cancel, (flag, token), ticket⟩ :: rest ∧
      en'.aborted = en.aborted ∧ (flag = true → res = .Err () ∧
        en'.budget.reached = some .Cancelled ∧
        InterruptedFailure en') := by
  rw [Twin.Body.Kernel.nbe.Engine.heartbeat.eq_body] at run
  obtain ⟨⟨beat, budget⟩, mid, step, run⟩ := body_bind_ok run
  obtain ⟨flag, token, ticket, cursor, stopped⟩ := budget_beat_poll_split step
  cases beat with
  | Ok _ =>
    obtain ⟨finish, same⟩ := body_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    exact ⟨flag, token, ticket, same ▸ cursor, rfl, fun h => by
      obtain ⟨_, _, eq, _⟩ := stopped h
      cases eq⟩
  | Err err =>
    obtain ⟨finish, same⟩ := body_lift_ok run
    obtain ⟨⟨fail, en₁⟩, failure, finish⟩ := bind_eq_ok finish
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    simp only [nbe.Engine.fail, core.convert.IntoFrom.into,
      nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.from, bind_ok] at failure
    cases Result.ok_injective failure
    refine ⟨flag, token, ticket, same ▸ cursor, rfl, ?_⟩
    intro h
    obtain ⟨diagnostic, exactError, errEq, budgetEq⟩ := stopped h
    cases errEq
    subst budget
    exact ⟨rfl, rfl, diagnostic, exactError, rfl⟩

private theorem charge_probe_true_poll_exact
    {en en' : nbe.Engine} {res : core.result.Result Unit nbe.Fail} {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.nbe.Engine.charge_probe en).eval
      (Twin.Body.Kernel.nbe.Engine.charge_probe en).entry q = .ok ((res, en'), rest))
    (notAborted : en.aborted = false) {used : Cursor pureSignature}
    (consumed : q = used ++ rest) (cancelled : HasTruePoll used) :
    TerminalTruePoll used ∧ res = .Err () ∧ en'.aborted = false ∧
      en'.budget.reached = some .Cancelled ∧ InterruptedFailure en' := by
  rw [Twin.Body.Kernel.nbe.Engine.charge_probe.eq_body] at run
  obtain ⟨⟨beat, en₁⟩, mid, step, run⟩ := body_bind_ok run
  obtain ⟨flag, token, ticket, cursor, aborted, stopped⟩ := heartbeat_consumed_poll step
  cases beat with
  | Ok _ =>
    obtain ⟨_, same⟩ := body_lift_ok run
    have single : used = [⟨.cancelPoll, en.budget.cancel, (flag, token), ticket⟩] :=
      List.append_cancel_right (consumed.symm.trans (same ▸ cursor))
    subst used
    obtain ⟨tok, returned, ticket', mem⟩ := cancelled
    have eq := List.mem_singleton.mp mem
    have h : flag = true := by cases eq; rfl
    have impossible := (stopped h).1
    cases impossible
  | Err _ =>
    obtain ⟨finish, same⟩ := body_lift_ok run
    have single : used = [⟨.cancelPoll, en.budget.cancel, (flag, token), ticket⟩] :=
      List.append_cancel_right (consumed.symm.trans (same ▸ cursor))
    subst used
    obtain ⟨tok, returned, ticket', mem⟩ := cancelled
    have eq := List.mem_singleton.mp mem
    have h : flag = true := by cases eq; rfl
    subst flag
    obtain ⟨beatErr, reached, plain⟩ := stopped rfl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    exact ⟨⟨⟨[], _, _, _, [], rfl, fun _ h => nomatch h⟩, fun _ h => nomatch h⟩,
      beatErr, aborted.trans notAborted, reached, plain⟩

theorem charge_probe_true_poll
    {en en' : nbe.Engine} {res : core.result.Result Unit nbe.Fail} {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.nbe.Engine.charge_probe en).eval
      (Twin.Body.Kernel.nbe.Engine.charge_probe en).entry q = .ok ((res, en'), rest))
    (notAborted : en.aborted = false) {used : Cursor pureSignature}
    (consumed : q = used ++ rest) (cancelled : HasTruePoll used) :
    TerminalTruePoll used ∧ res = .Err () ∧ EngineCancelled en' := by
  obtain ⟨cut, result, aborted, reached, diagnostic, _, failure⟩ :=
    charge_probe_true_poll_exact run notAborted consumed cancelled
  exact ⟨cut, result, aborted, reached, diagnostic, failure⟩

private theorem exceeded_cancelled_is_interrupted {diagnostic : error.Diagnostic}
    (exactError : limits.exceeded .Cancelled = .ok (.Unsupported diagnostic)) :
    diagnostic.exception = .Interrupted := by
  unfold limits.exceeded at exactError
  obtain ⟨observed, resource, exactError⟩ := bind_eq_ok exactError
  cases Result.ok_injective exactError
  unfold error.Diagnostic.resource at resource
  obtain ⟨_, _, resource⟩ := bind_eq_ok resource
  unfold error.Diagnostic.new at resource
  cases Result.ok_injective resource
  rfl

private theorem interrupted_sort_catch {en : nbe.Engine}
    (interrupted : InterruptedFailure en) (expected : Str) :
    nbe.Engine.take_error_if_msg en expected = .ok (none, en) := by
  obtain ⟨d, exactError, failure⟩ := interrupted
  have interrupted := exceeded_cancelled_is_interrupted exactError
  unfold nbe.Engine.take_error_if_msg
  rw [failure]
  simp only [core.option.Option.as_ref, bind_ok, error.ErrorDiagnostic.exception,
    error.ErrorDiagnostic.diagnostic, interrupted, Bool.false_eq_true, ↓reduceIte]

private theorem cancelled_budget_spent {budget : limits.Budget}
    (reached : budget.reached = some .Cancelled) : limits.Budget.spent budget = .ok true := by
  unfold limits.Budget.spent
  rw [reached]
  split <;> rfl

private theorem plain_exception_loop_consumes_no_replies
    {en en' : nbe.Engine} {err res : error_ast.Error error.Diagnostic}
    {q rest : Cursor pureSignature} {ev : env.Environment} {ctx : synthetic.Context}
    (run : (Twin.Body.Kernel.nbe.diagnostic.exception_loop0 en (.Error err) ev ctx).eval
      (Twin.Body.Kernel.nbe.diagnostic.exception_loop0 en (.Error err) ev ctx).entry q = .ok ((res, en'), rest)) :
    q = rest ∧ res = err ∧ en' = en := by
  rw [Twin.Body.Kernel.nbe.diagnostic.exception_loop0.eq_body] at run
  obtain ⟨calls, _, step⟩ := Body.mutual_local_run _ run
  dsimp only at step
  obtain ⟨_, returned, step⟩ := bind_lift_ok step
  cases Result.ok_injective returned
  obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok step
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
  exact ⟨same.symm, rfl, rfl⟩

private theorem plain_exception_consumes_no_replies
    {en en' : nbe.Engine} {err res : error_ast.Error error.Diagnostic}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.nbe.diagnostic.exception en (.Error err)).eval
      (Twin.Body.Kernel.nbe.diagnostic.exception en (.Error err)).entry q = .ok ((res, en'), rest)) :
    q = rest ∧ res = err ∧ en' = en := by
  rw [Twin.Body.Kernel.nbe.diagnostic.exception.eq_body] at run
  exact plain_exception_loop_consumes_no_replies run

private theorem attach_reads_no_poll
    (err : error_ast.Error error.Diagnostic) (t : term.Terms) (ev : env.Environment) :
    (Twin.Body.Kernel.error.ErrorDiagnostic.attach err t ev).ReadsWithin
      (fun site : PureSite => site ≠ .cancelPoll) := by
  reads_within

private noncomputable def verdictFailureBody {α : Type} (en : nbe.Engine) :
    Body pureSignature (core.result.Result α (error_ast.Error error.Diagnostic) × nbe.Engine) :=
  (Body.lift en.take_failure).bind fun a =>
    (Body.lift (nbe.Engine.impl.wanted a.2)).bind fun a₁ =>
      if core.option.Option.is_some a₁ = true then
        Body.lift do
          let d ← core.convert.IntoFrom.into error.Diagnostic.Insts.CoreConvertFromShared0Str
            (toStr "stopped for a native verdict")
          Result.ok (core.result.Result.Err (error_ast.Error.Unsupported d), a.2)
      else
        (Twin.Body.Kernel.nbe.diagnostic.exception a.2 a.1).bind fun a =>
          (Body.lift (error.ErrorDiagnostic.local_context_mut a.1)).bind fun a₂ =>
            Option.casesOn a₂.1
              ((Twin.Body.Kernel.error.ErrorDiagnostic.attach (a₂.2 none) a.2.t a.2.env).bind fun a₃ =>
                Body.lift (Result.ok (core.result.Result.Err a₃, a.2)))
              fun val =>
                (Body.lift (nbe.diagnostic.Engine.diagnostic_context a.2)).bind fun a₃ =>
                  (Twin.Body.Kernel.error.ErrorDiagnostic.attach
                    (a₂.2 (some { locals := a₃.locals, bound := val.bound })) a.2.t a.2.env).bind
                    fun a₄ => Body.lift (Result.ok (core.result.Result.Err a₄, a.2))

private theorem verdict_plain_failure_no_poll
    {α : Type} {en en' : nbe.Engine}
    {q rest : Cursor pureSignature} {res : core.result.Result α (error_ast.Error error.Diagnostic)}
    {incoming : error_ast.Error error.Diagnostic}
    (failure : en.failure = some (.Error incoming))
    (run : (verdictFailureBody (α := α) en).eval (verdictFailureBody (α := α) en).entry q =
      .ok ((res, en'), rest)) :
    (∃ extra, q = extra ++ rest ∧ AllReplies (fun r => r.site ≠ PureSite.cancelPoll) extra) ∧
      (∃ err, res = .Err err) ∧ en' = { en with failure := none } := by
  unfold verdictFailureBody at run
  obtain ⟨⟨f, en₁⟩, take, run⟩ := body_bind_lift_ok run
  have clear : nbe.Engine.take_failure en =
      .ok (.Error incoming, { en with failure := none }) := by
    unfold nbe.Engine.take_failure
    rw [failure]
    simp only [core.option.Option.take, core.option.Option.expect, ofOption, bind_ok,
      Aeneas.Std.uncurry_apply_pair]
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (take.symm.trans clear))
  obtain ⟨wanted, _, run⟩ := body_bind_lift_ok run
  by_cases hasWanted : core.option.Option.is_some wanted = true
  · obtain ⟨finish, same⟩ := body_lift_ok ((body_dite_pos hasWanted).symm.trans run)
    obtain ⟨err, _, finish⟩ := bind_eq_ok finish
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    exact ⟨⟨[], same.symm, fun _ h => nomatch h⟩, ⟨_, rfl⟩, rfl⟩
  · replace run := (body_dite_neg hasWanted).symm.trans run
    obtain ⟨⟨err, en₂⟩, mid, plain, run⟩ := body_bind_ok run
    obtain ⟨rfl, rfl, rfl⟩ := plain_exception_consumes_no_replies plain
    obtain ⟨⟨ctx, back⟩, _, run⟩ := body_bind_lift_ok run
    cases ctx with
    | none =>
      obtain ⟨diag, mid, attach, run⟩ := body_bind_ok run
      obtain ⟨extra, consumed, noPoll⟩ := (attach_reads_no_poll _ _ _).eval_consumed attach
      obtain ⟨finish, same⟩ := body_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      exact ⟨⟨extra, same.symm ▸ consumed, noPoll⟩, ⟨_, rfl⟩, rfl⟩
    | some saved =>
      obtain ⟨_, _, run⟩ := body_bind_lift_ok run
      obtain ⟨diag, mid, attach, run⟩ := body_bind_ok run
      obtain ⟨extra, consumed, noPoll⟩ := (attach_reads_no_poll _ _ _).eval_consumed attach
      obtain ⟨finish, same⟩ := body_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      exact ⟨⟨extra, same.symm ▸ consumed, noPoll⟩, ⟨_, rfl⟩, rfl⟩

open Layered.Stateful.EvalPollSim.L014
private structure CancelMemberExit where
  refused : Bool
  aborted : Bool
  reached : Option limits.Exceeded
  failure : Option nbe.Failure

private def resultFailed {α : Type} : core.result.Result α nbe.Fail → Bool
  | .Ok _ => false
  | .Err _ => true

private def cancelExit (refused : Bool) (en : nbe.Engine) : CancelMemberExit :=
  ⟨refused, en.aborted, en.budget.reached, en.failure⟩

open Lean Meta Elab Command in
private partial def findProductField (recordName : Name) (ty value : Expr) : MetaM (Option (Expr × Expr)) := do
  let ty := ty.consumeMData.headBeta
  let ty ← if ty.isAppOf recordName || ty.isAppOfArity ``Prod 2 then pure ty else whnf ty
  if ty.isAppOf recordName then return some (value, ty)
  unless ty.isAppOfArity ``Prod 2 do return none
  let fields := ty.getAppArgs
  if let some hit ← findProductField recordName fields[0]! (mkProj ``Prod 0 value) then return some hit
  findProductField recordName fields[1]! (mkProj ``Prod 1 value)

open Lean Meta in
private def failedOf (ty out : Expr) : MetaM Expr := do
  match ← findProductField ``core.result.Result ty out with
  | none => pure (mkConst ``Bool.false)
  | some (result, resultType) => pure (mkApp2 (mkConst ``resultFailed) resultType.getAppArgs[0]! result)

open Lean Meta Elab Command in
private partial def cancelExitOf (owner : Name) (type out : Expr) : MetaM Expr := do
  let type ← whnfR type
  if type.isAppOfArity ``Sum 2 then
    let arms ← type.getAppArgs.mapIdxM fun i ty =>
      withLocalDeclD `out ty fun arm => do
        let post ← if owner == ``Engine.probe_spines_loop && i == 1 then do
          let fields ← unpackTuple arm 33
          let refused ← failedOf ty arm
          let reached ← mkProjection fields[24]! `reached
          pure (mkApp4 (mkConst ``CancelMemberExit.mk) refused fields[29]! reached fields[30]!)
        else cancelExitOf owner ty arm
        mkLambdaFVars #[arm] post
    return ← mkAppM ``Sum.elim #[arms[0]!, arms[1]!, out]

  let (liveType, live) ← if owner == ``Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut ||
      owner == ``Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut then do
    let parts ← unpackTuple out 5
    let live := mkApp parts[4]! parts[1]!
    pure (← inferType live, live)
  else pure (type, out)
  let some engine ← findProductField ``nbe.Engine liveType live
    | throwError "could not find the output engine of member {owner}: {type}"
  return mkApp2 (mkConst ``cancelExit) (← failedOf type out) engine.1

open Lean Meta in
private meta def cancelTable (family result : Name) (extract : Name → Expr → Expr → MetaM Expr) :
    MetaM Expr := do
  let iTy := mkApp (mkConst ``Fin) (mkNatLit 147)
  let family := mkConst family
  let motive ← withLocalDeclD `i iTy fun i => do
    mkLambdaFVars #[i] (← mkArrow (mkApp family i) (mkConst result))
  buildFin147 motive fun owner => do
    let ty ← withTransparency .default (whnf (mkApp family (mkConst (owner ++ `index))))
    withLocalDeclD `x ty fun x => do
      mkLambdaFVars #[x] (← extract owner ty x)

open Lean Meta Elab Term in
local elab "cancel_input_table" : term => do
  let fields := getStructureFields (← getEnv) ``nbe.Engine
  let some aborted := fields.findIdx? (fun field => field.getString! == "aborted")
    | throwError "could not locate the engine abort field"
  cancelTable ``Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In ``Bool fun owner ty x => do
    let some engine ← findProductField ``nbe.Engine ty x
      | throwError "could not find the input engine of member {owner}: {ty}"
    return mkProj ``nbe.Engine aborted engine.1

open Lean Meta Elab Term in
local elab "cancel_exit_table" : term =>
  cancelTable ``Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out ``CancelMemberExit cancelExitOf

-- Synthesize the live engine projection for each generated member argument.
private def cancelInputAborted : (i : Fin 147) → In i → Bool := cancel_input_table

-- Synthesize the result and live state projection for each generated member exit.
private def cancelMemberExit : (i : Fin 147) → Out i → CancelMemberExit := cancel_exit_table

example (en : nbe.Engine) (ck : Bool) (env₁ : nbe.EnvId) (e : U32) :
    cancelInputAborted Engine.infer.index (en, ck, env₁, e) = en.aborted := rfl

example (en : nbe.Engine) (v : nbe.V) :
    cancelMemberExit Engine.infer.index (.Ok v, en) = ⟨false, en.aborted, en.budget.reached, en.failure⟩ := rfl

private def CancelMemberPost (exit : CancelMemberExit)
    (q rest : Cursor pureSignature) : Prop :=
  (exit.refused = false → exit.aborted = false) ∧
    ∀ used, q = used ++ rest → HasTruePoll used →
      TerminalTruePoll used ∧ exit.refused = true ∧ exit.aborted = false ∧
        exit.reached = some .Cancelled ∧
        ∃ diagnostic, limits.exceeded .Cancelled = .ok (.Unsupported diagnostic) ∧
          exit.failure = some (.Error (.Unsupported diagnostic))

private def L014CancelSpec (own : Option InputId) (i : Fin 147) (x : In i)
    (q : Cursor pureSignature) (out : Out i) (rest : Cursor pureSignature) : Prop :=
  (∃ used, q = used ++ rest) ∧
    (AllReplies (LegalReply pureClosures own) q → cancelInputAborted i x = false →
      CancelMemberPost (cancelMemberExit i out) q rest)

private theorem cancel_compose_after_false
    {q mid rest pre : Cursor pureSignature} {exit : CancelMemberExit}
    (cut : q = pre ++ mid)
    (falseBefore : AllFalsePolls pre)
    (consumed : ∃ used, mid = used ++ rest)
    (post : CancelMemberPost exit mid rest) :
    CancelMemberPost exit q rest := by
  refine ⟨post.1, ?_⟩
  intro used cursor truePoll
  obtain ⟨u₁, u₂, left, right, split⟩ := split_consumed_true_poll ⟨pre, cut⟩ consumed
  rcases split used cursor truePoll with trueBefore | ⟨falseBefore', trueAfter⟩
  · have same := List.append_cancel_right (left.symm.trans cut)
    exact False.elim ((allFalsePolls_iff_not_hasTruePoll _).mp (same.symm ▸ falseBefore) trueBefore)
  · have realCut : q = (u₁ ++ u₂) ++ rest := by rw [left, right, List.append_assoc]
    have same := List.append_cancel_right (cursor.symm.trans realCut)
    subst used
    obtain ⟨done, fields⟩ := post.2 u₂ right trueAfter
    exact ⟨done.prepend_false falseBefore', fields⟩

private theorem l014_cancel_sort_step (own : Option InputId) (x : In Engine.sort_level.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.sort_level.index x) (members Engine.sort_level.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, v⟩
  rcases out with ⟨res, en'⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed res) en') q rest
  rw [show members Engine.sort_level.index = Engine.sort_level.member from
    member_eq% Engine.sort_level.index] at run
  unfold Twin.Body.Kernel.nbe.Engine.sort_level.member at run
  obtain ⟨⟨r, en₁⟩, mid, step, run⟩ := bind_call_ok run
  have post := (ih Engine.whnf.index (en, v) q (r, en₁) mid step).2 legal ready
  cases r with
  | Err err =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    subst mid
    exact post
  | Ok val =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    subst mid
    have noTrue : ∀ used, q = used ++ rest → ¬ HasTruePoll used := by
      intro used cursor truePoll
      have impossible : false = true := (post.2 used cursor truePoll).2.1
      cases impossible
    have ready₁ : en₁.aborted = false := post.1 rfl
    refine ⟨?_, fun used cursor truePoll => False.elim (noTrue used cursor truePoll)⟩
    obtain ⟨view, _, finish⟩ := bind_eq_ok finish
    obtain ⟨value, _, finish⟩ := bind_eq_ok finish
    cases value <;> first
      | (obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
         exact fun _ => ready₁)
      | (obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
         obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
         exact fun h => by cases h)

private theorem sort_catch_exit
    {after : nbe.Engine → Result (nbe.Fail × nbe.Engine)}
    {en en' : nbe.Engine} {res : core.result.Result U32 nbe.Fail}
    (run : (do
      let (found, en₁) ← nbe.Engine.take_error_if_msg en (toStr "type expected")
      if core.option.Option.is_some found = true then
        let (failure, en₂) ← after en₁
        Result.ok ((core.result.Result.Err failure : core.result.Result U32 nbe.Fail), en₂)
      else
        Result.ok ((core.result.Result.Err () : core.result.Result U32 nbe.Fail), en₁)) = .ok (res, en')) :
    resultFailed res = true ∧ (InterruptedFailure en → res = .Err () ∧ en' = en) := by
  obtain ⟨⟨found, en₁⟩, take, finish⟩ := bind_eq_ok run
  refine ⟨?_, ?_⟩
  · cases found with
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      rfl
    | some _ =>
      obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      rfl
  · intro interrupted
    rw [interrupted_sort_catch interrupted] at take
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective take)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    exact ⟨rfl, rfl⟩

private theorem l014_cancel_source_sort_level_step (own : Option InputId) (x : In Engine.source_sort_level.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.source_sort_level.index x) (members Engine.source_sort_level.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, v, env₁, expr⟩
  rcases out with ⟨res, en'⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed res) en') q rest
  rw [show members Engine.source_sort_level.index = Engine.source_sort_level.member from
    member_eq% Engine.source_sort_level.index] at run
  unfold Twin.Body.Kernel.nbe.Engine.source_sort_level.member at run
  obtain ⟨⟨r, en₁⟩, mid, step, run⟩ := bind_call_ok run
  have post := (ih Engine.sort_level.index (en, v) q (r, en₁) mid step).2 legal ready
  cases r with
  | Ok _ =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    subst mid
    exact post
  | Err err =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    subst mid
    obtain ⟨failed, fromInterrupted⟩ := sort_catch_exit (after := fun en₂ =>
      nbe.diagnostic.Engine.diagnostic' en₂ (.TypeExpected (.Source env₁ expr))) finish
    refine ⟨?_, ?_⟩
    · intro impossible
      change resultFailed res = false at impossible
      rw [failed] at impossible
      cases impossible
    · intro used cursor truePoll
      obtain ⟨cut, _, stopped, reached, diagnostic, exactError, failure⟩ := post.2 used cursor truePoll
      obtain ⟨rfl, rfl⟩ := fromInterrupted ⟨diagnostic, exactError, failure⟩
      exact ⟨cut, rfl, stopped, reached, diagnostic, exactError, failure⟩

private theorem l014_cancel_value_sort_level_step (own : Option InputId) (x : In Engine.value_sort_level.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.value_sort_level.index x) (members Engine.value_sort_level.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, v, expr⟩
  rcases out with ⟨res, en'⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed res) en') q rest
  rw [show members Engine.value_sort_level.index = Engine.value_sort_level.member from
    member_eq% Engine.value_sort_level.index] at run
  unfold Twin.Body.Kernel.nbe.Engine.value_sort_level.member at run
  obtain ⟨⟨r, en₁⟩, mid, step, run⟩ := bind_call_ok run
  have post := (ih Engine.sort_level.index (en, v) q (r, en₁) mid step).2 legal ready
  cases r with
  | Ok _ =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    subst mid
    exact post
  | Err err =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    subst mid
    obtain ⟨failed, fromInterrupted⟩ := sort_catch_exit (after := fun en₂ => nbe.Engine.value_type_expected en₂ expr) finish
    refine ⟨?_, ?_⟩
    · intro impossible
      change resultFailed res = false at impossible
      rw [failed] at impossible
      cases impossible
    · intro used cursor truePoll
      obtain ⟨cut, _, stopped, reached, diagnostic, exactError, failure⟩ := post.2 used cursor truePoll
      obtain ⟨rfl, rfl⟩ := fromInterrupted ⟨diagnostic, exactError, failure⟩
      exact ⟨cut, rfl, stopped, reached, diagnostic, exactError, failure⟩

private theorem absent_arguments_abort_frame
    {en en' : nbe.Engine} {n : U32} {mask : U64} {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.nbe.Engine.absent_arguments en n).eval
      (Twin.Body.Kernel.nbe.Engine.absent_arguments en n).entry q = .ok ((mask, en'), rest)) :
    en' = en := by
  rw [Twin.Body.Kernel.nbe.Engine.absent_arguments.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨decl, _, _, run⟩ := body_bind_ok run
  cases decl with
  | none => exact (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).2.symm
  | some d =>
    dsimp only at run
    cases hk : d.kind <;> rw [hk] at run
    all_goals try exact (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).2.symm
    rename_i value height
    by_cases unsafeDecl : d.unsafe_ = true
    · exact (Prod.mk.inj (Result.ok_injective (body_lift_ok ((body_dite_pos unsafeDecl).symm.trans run)).1)).2.symm
    · replace run := (body_dite_neg unsafeDecl).symm.trans run
      by_cases partialDecl : d.partial = true
      · exact (Prod.mk.inj (Result.ok_injective (body_lift_ok ((body_dite_pos partialDecl).symm.trans run)).1)).2.symm
      · replace run := (body_dite_neg partialDecl).symm.trans run
        obtain ⟨⟨body, arity⟩, _, _, run⟩ := body_bind_ok run
        obtain ⟨_, _, run⟩ := body_bind_lift_ok run
        obtain ⟨used, _, _, run⟩ := body_bind_ok run
        by_cases allVars : used = scope_backend.ALL_VARIABLES
        · exact (Prod.mk.inj (Result.ok_injective (body_lift_ok ((body_dite_pos allVars).symm.trans run)).1)).2.symm
        · replace run := (body_dite_neg allVars).symm.trans run
          obtain ⟨_, _, _, run⟩ := body_bind_ok run
          exact (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).2.symm

private theorem absent_arguments_no_poll (en : nbe.Engine) (n : U32) :
    (Twin.Body.Kernel.nbe.Engine.absent_arguments en n).ReadsWithin
      (fun site : PureSite => site ≠ .cancelPoll) := by
  reads_within

private theorem no_true_poll_of_no_poll {used : Cursor pureSignature}
    (noPoll : AllReplies (fun r => r.site ≠ PureSite.cancelPoll) used) :
    ¬ HasTruePoll used := by
  rintro ⟨tok, returned, ticket, present⟩
  exact noPoll _ present rfl

private theorem l014_cancel_signature_step (own : Option InputId) (x : In Engine.signature.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.signature.index x) (members Engine.signature.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, n⟩
  rcases out with ⟨res, en'⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed res) en') q rest
  rw [show members Engine.signature.index = Engine.signature.member from
    member_eq% Engine.signature.index] at run
  unfold Twin.Body.Kernel.nbe.Engine.signature.member at run
  obtain ⟨cached, _, run⟩ := bind_lift_ok run
  cases cached with
  | some _ =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    subst rest
    refine ⟨fun _ => ready, ?_⟩
    intro used cursor truePoll
    have empty : used = [] := List.append_cancel_right (cursor.symm.trans rfl)
    subst used
    obtain ⟨_, _, _, mem⟩ := truePoll
    cases mem
  | none =>
    obtain ⟨⟨r, en₁⟩, mid, step, run⟩ := bind_call_ok run
    have post := (ih Engine.declared_signature.index (en, n) q (r, en₁) mid step).2 legal ready
    have pre := (ih Engine.declared_signature.index (en, n) q (r, en₁) mid step).1
    cases r with
    | Ok value =>
      obtain ⟨⟨_, en₂⟩, _, absent, run⟩ := bind_body_ok run
      have unchanged := absent_arguments_abort_frame absent
      obtain ⟨extra, after, noPoll⟩ := (absent_arguments_no_poll _ _).eval_consumed absent
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
      obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      subst en₂
      refine ⟨fun _ => post.1 rfl, ?_⟩
      intro used cursor truePoll
      obtain ⟨before, suffix, left, right, split⟩ :=
        split_consumed_true_poll pre ⟨extra, same ▸ after⟩
      rcases split used cursor truePoll with trueBefore | ⟨_, trueAfter⟩
      · have absurd : false = true := (post.2 before left trueBefore).2.1
        cases absurd
      · have exactExtra : suffix = extra := List.append_cancel_right (right.symm.trans (same ▸ after))
        subst suffix
        exact False.elim (no_true_poll_of_no_poll noPoll trueAfter)
    | Err _ =>
      by_cases wasAborted : en₁.aborted = true
      · replace run := (evalWith_dite_pos wasAborted).symm.trans run
        obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
        subst mid
        exact post
      · replace run := (evalWith_dite_neg wasAborted).symm.trans run
        obtain ⟨spent, spentEq, run⟩ := bind_lift_ok run
        by_cases isSpent : spent = true
        · replace run := (evalWith_dite_pos isSpent).symm.trans run
          obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
          subst mid
          exact post
        · replace run := (evalWith_dite_neg isSpent).symm.trans run
          obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨⟨_, en₂⟩, _, absent, run⟩ := bind_body_ok run
          have unchanged := absent_arguments_abort_frame absent
          obtain ⟨extra, after, noPoll⟩ := (absent_arguments_no_poll _ _).eval_consumed absent
          obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
          obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
          subst en₂
          refine ⟨fun _ => Bool.eq_false_of_not_eq_true wasAborted, ?_⟩
          intro used cursor truePoll
          obtain ⟨before, suffix, left, right, split⟩ :=
            split_consumed_true_poll pre ⟨extra, same ▸ after⟩
          rcases split used cursor truePoll with trueBefore | ⟨_, trueAfter⟩
          · have reached : en₁.budget.reached = some .Cancelled := (post.2 before left trueBefore).2.2.2.1
            exact False.elim (isSpent (Result.ok_injective (spentEq.symm.trans (cancelled_budget_spent reached))))
          · have exactExtra : suffix = extra := List.append_cancel_right (right.symm.trans (same ▸ after))
            subst suffix
            exact False.elim (no_true_poll_of_no_poll noPoll trueAfter)

private theorem CancelMemberPost.noReads {q rest : Cursor pureSignature}
    {exit : CancelMemberExit} (success : exit.refused = false → exit.aborted = false)
    (same : q = rest) : CancelMemberPost exit q rest := by
  refine ⟨success, ?_⟩
  intro used cursor truePoll
  have empty : used = [] := List.append_cancel_right (cursor.symm.trans same)
  subst used
  obtain ⟨_, _, _, mem⟩ := truePoll
  cases mem

private theorem l014_cancel_ty_value_step (own : Option InputId) (x : In Engine.ty_value.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.ty_value.index x) (members Engine.ty_value.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, ty⟩
  rcases out with ⟨res, en'⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed res) en') q rest
  change (Twin.Body.Kernel.nbe.Engine.ty_value.member (en, ty)).evalWith calls _ q =
    .ok ((res, en'), rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.ty_value.member at run
  cases ty with
  | Value _ =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    exact .noReads (fun _ => ready) same.symm
  | Term env₁ e =>
    have call := MBody.evalWith_call_ok (callCore := calls) (j := Engine.eval.index)
      (x := (en, env₁, e)) run
    exact (ih Engine.eval.index (en, env₁, e) q (res, en') rest call).2 legal ready

private theorem l014_cancel_lam_domain_step (own : Option InputId) (x : In Engine.lam_domain.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.lam_domain.index x) (members Engine.lam_domain.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, v⟩
  rcases out with ⟨res, en'⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed res) en') q rest
  change (Twin.Body.Kernel.nbe.Engine.lam_domain.member (en, v)).evalWith calls _ q =
    .ok ((res, en'), rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.lam_domain.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨slot, _, run⟩ := bind_lift_ok run
  obtain ⟨s, decoded, run⟩ := bind_lift_ok run
  cases s with
  | inr out =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    have outEq : out = (res, en') := Result.ok_injective finish
    cases hval : slot.val with
    | LamType d _ _ =>
      rw [hval] at decoded
      have outEq' : (core.result.Result.Ok d, en) = out :=
        Sum.inr.inj (Result.ok_injective decoded)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (outEq'.trans outEq)
      exact .noReads (fun _ => ready) same.symm
    | _ =>
      rw [hval] at decoded
      simp at decoded
  | inl pair =>
    rcases pair with ⟨dom, env₁⟩
    by_cases cached : (slot.whnf_or_domain != nbe.NONE) = true
    · replace run := (evalWith_dite_pos cached).symm.trans run
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      exact .noReads (fun _ => ready) same.symm
    · replace run := (evalWith_dite_neg cached).symm.trans run
      obtain ⟨⟨r, en₁⟩, mid, step, run⟩ := bind_call_ok run
      have post := (ih Engine.eval.index (en, env₁, dom) q (r, en₁) mid step).2 legal ready
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
      subst mid
      cases r with
      | Err _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
        exact post
      | Ok _ =>
        obtain ⟨_, _, finish⟩ := bind_eq_ok finish
        obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
        exact post

private theorem CancelMemberPost.false_of_success
    {q rest used : Cursor pureSignature} {exit : CancelMemberExit}
    (post : CancelMemberPost exit q rest) (cut : q = used ++ rest)
    (success : exit.refused = false) : AllFalsePolls used := by
  apply (allFalsePolls_iff_not_hasTruePoll _).mpr
  intro truePoll
  exact Bool.noConfusion (success.symm.trans (post.2 used cut truePoll).2.1)

private theorem l014_cancel_probe_spines_loop_step (own : Option InputId) (x : In Engine.probe_spines_loop.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.probe_spines_loop.index x) (members Engine.probe_spines_loop.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  change x.2.1.aborted = false at ready
  rw [show members Engine.probe_spines_loop.index = Engine.probe_spines_loop.member from
    member_eq% Engine.probe_spines_loop.index] at run
  unfold Twin.Body.Kernel.nbe.Engine.probe_spines_loop.member at run
  obtain ⟨⟨next, range⟩, _, run⟩ := bind_lift_ok run
  cases next with
  | none =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    rw [← Result.ok_injective finish]
    exact .noReads (fun _ => ready) same.symm
  | some i =>
    obtain ⟨branch, selected, run⟩ := bind_lift_ok run
    dsimp only at selected
    cases branch with
    | inr next =>
      obtain ⟨nextOut, mid, step, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok step
      have eq := Result.ok_injective finish
      subst nextOut
      subst mid
      have readyNext : next.1.aborted = false := by
        split at selected
        · obtain ⟨_, _, selected⟩ := bind_eq_ok selected
          obtain ⟨_, _, selected⟩ := bind_eq_ok selected
          split at selected
          · cases Sum.inr.inj (Result.ok_injective selected)
            exact ready
          · have bad := Result.ok_injective selected
            cases bad
        · have bad := Result.ok_injective selected
          cases bad
      exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal readyNext
    | inl next =>
      obtain ⟨path, mid, step, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨_, _, step⟩ := bind_lift_ok step
      obtain ⟨lhs, _, step⟩ := bind_lift_ok step
      obtain ⟨_, _, step⟩ := bind_lift_ok step
      obtain ⟨rhs, _, step⟩ := bind_lift_ok step
      obtain ⟨sameArg, _, step⟩ := bind_lift_ok step
      by_cases equal : sameArg = true
      · replace step := (evalWith_dite_pos equal).symm.trans step
        obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok step
        have eq := Result.ok_injective finish
        subst path
        subst mid
        exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready
      · replace step := (evalWith_dite_neg equal).symm.trans step
        obtain ⟨⟨r, en₁⟩, after, comparison, step⟩ := bind_call_ok step
        have post : CancelMemberPost (cancelExit (resultFailed r) en₁) q after :=
          (ih _ _ _ _ _ comparison).2 legal ready
        obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok step
        have readPrefix := consumed _ _ _ _ _ comparison
        rw [same] at run
        clear same
        simp only [core.mem.take, core.default.DefaultBool.default, bind_ok, Aeneas.Std.uncurry_apply_pair] at finish
        by_cases exhausted : en₁.aborted = true
        · erw [ite_eq_left exhausted] at finish
          have eq := Result.ok_injective finish
          subst path
          have tail := MBody.evalWith_call_ok run
          obtain ⟨pre, cut⟩ := readPrefix
          have falseBefore : AllFalsePolls pre := (allFalsePolls_iff_not_hasTruePoll _).mpr (fun truePoll =>
            Bool.noConfusion (exhausted.symm.trans (post.2 pre cut truePoll).2.2.1))
          have tailPost := ih _ _ _ _ _ tail
          exact cancel_compose_after_false cut falseBefore tailPost.1
            (tailPost.2 (allReplies_suffix (cut ▸ legal)) rfl)
        · erw [ite_eq_right exhausted] at finish
          cases r with
          | Err _ =>
            have eq := Result.ok_injective finish
            subst path
            obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
            rw [← Result.ok_injective finish]
            subst rest
            change CancelMemberPost ⟨true, false, en₁.budget.reached, en₁.failure⟩ q after
            refine ⟨(fun h => by cases h), ?_⟩
            intro used cursor truePoll
            obtain ⟨done, _, _, reached, plain⟩ := post.2 used cursor truePoll
            exact ⟨done, rfl, rfl, reached, plain⟩
          | Ok equal =>
            dsimp only at finish
            by_cases yes : equal = true
            · rw [ite_eq_left yes] at finish
              have eq := Result.ok_injective finish
              subst path
              have tail := MBody.evalWith_call_ok run
              obtain ⟨pre, cut⟩ := readPrefix
              have tailPost := ih _ _ _ _ _ tail
              exact cancel_compose_after_false cut (post.false_of_success cut rfl) tailPost.1
                (tailPost.2 (allReplies_suffix (cut ▸ legal)) rfl)
            · rw [ite_eq_right yes] at finish
              have eq := Result.ok_injective finish
              subst path
              obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
              rw [← Result.ok_injective finish]
              subst rest
              exact ⟨fun _ => rfl, fun used cut truePoll => by
                have bad : false = true := (post.2 used cut truePoll).2.1
                cases bad⟩

private def probeSpinesSeedExit
    (seed : (nbe.Engine × U64) ⊕ (core.result.Result Bool nbe.Fail × nbe.Engine)) :
    CancelMemberExit :=
  seed.elim (fun x => cancelExit false x.1) (fun x => cancelExit (resultFailed x.1) x.2)

private theorem l014_cancel_probe_spines_step (own : Option InputId) (x : In Engine.probe_spines.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.probe_spines.index x) (members Engine.probe_spines.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, a, b⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.probe_spines.index = Engine.probe_spines.member from
    member_eq% Engine.probe_spines.index] at run
  unfold Twin.Body.Kernel.nbe.Engine.probe_spines.member at run
  by_cases probing : core.option.Option.is_some en.probe = true
  · replace run := (evalWith_dite_pos probing).symm.trans run
    exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready
  · replace run := (evalWith_dite_neg probing).symm.trans run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨sp₁, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨sp₂, _, run⟩ := bind_lift_ok run
    by_cases sameSpines : sp₁.2 = sp₂.2
    · replace run := (evalWith_dite_pos sameSpines).symm.trans run
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
      rw [← Result.ok_injective finish]
      exact .noReads (fun _ => ready) same.symm
    · replace run := (evalWith_dite_neg sameSpines).symm.trans run
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨len₁, _, run⟩ := bind_lift_ok run
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨len₂, _, run⟩ := bind_lift_ok run
      by_cases unequalLength : (len₁ != len₂) = true
      · replace run := (evalWith_dite_pos unequalLength).symm.trans run
        obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
        rw [← Result.ok_injective finish]
        exact .noReads (fun _ => ready) same.symm
      · replace run := (evalWith_dite_neg unequalLength).symm.trans run
        obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨value, _, run⟩ := bind_lift_ok run
        obtain ⟨seed, mid, step, run⟩ := MBody.evalWith_bind_ok run
        have seedPost : CancelMemberPost (probeSpinesSeedExit seed) q mid := by
          cases value with
          | Neutral head _ =>
            cases head
            all_goals try
              obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok step
              rw [← Result.ok_injective finish]
              exact .noReads (fun _ => ready) same.symm
            obtain ⟨⟨r, en₁⟩, after, specRun, step⟩ := bind_call_ok step
            have post := (ih _ _ _ _ _ specRun).2 legal ready
            obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok step
            subst after
            cases r with
            | Err _ =>
              rw [← Result.ok_injective finish]
              exact post
            | Ok _ =>
              obtain ⟨_, _, finish⟩ := bind_eq_ok finish
              rw [← Result.ok_injective finish]
              exact post
          | _ =>
            obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok step
            rw [← Result.ok_injective finish]
            exact .noReads (fun _ => ready) same.symm
        cases seed with
        | inr refused =>
          obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
          rw [← Result.ok_injective finish]
          subst mid
          exact seedPost
        | inl proceed =>
          obtain ⟨w, after, iter, run⟩ := bind_call_ok run
          obtain ⟨pre, cut⟩ := member_prefix consumed _ _ step
          have iterPost := (ih _ _ _ _ _ iter).2 (allReplies_suffix (cut ▸ legal)) (seedPost.1 rfl)
          have afterFalse := seedPost.false_of_success cut rfl
          obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
          subst after
          have iterPrefix := consumed _ _ _ _ _ iter
          have post := cancel_compose_after_false cut afterFalse iterPrefix iterPost
          cases w with
          | inl w =>
            rcases w with ⟨result, stopped⟩
            rw [← Result.ok_injective finish]
            exact post
          | inr w =>
            rcases w with ⟨r, t, packed, extra, metadata, env₁, ctx, store, params, locals, binders,
              localInfer, localEval, localValues, scope₁, unsafe_, known, strings, eager, native,
              wanted, d, depth, depthLimit, budget, admission, inWhnf, firstTrialEnv, trialEvals,
              aborted, failure, range, rangeBack⟩
            rw [← Result.ok_injective finish]
            exact post

private theorem l014_cancel_conv_step (own : Option InputId) (x : In Engine.conv.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.conv.index x) (members Engine.conv.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, a, b⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.conv.index = Engine.conv.member from
    member_eq% Engine.conv.index] at run
  unfold Twin.Body.Kernel.nbe.Engine.conv.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨step, mid, loop, run⟩ := bind_call_ok run
  cases step with
  | inr step =>
    have post := (ih _ _ _ _ _ loop).2 legal ready
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    subst mid
    rw [← Result.ok_injective finish]
    exact post
  | inl step =>
    obtain ⟨en₁, _, _, visited, verdict⟩ := step
    have post := (ih _ _ _ _ _ loop).2 legal ready
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    subst mid
    obtain ⟨iter, _, finish⟩ := bind_eq_ok finish
    obtain ⟨en₂, update, finish⟩ := bind_eq_ok finish
    rw [← Result.ok_injective finish]
    have frame := Rec.nbe.Engine.conv_loop1.rec_mode en₁.native en₁.wanted en₁.aborted en₁.probe
      iter en₁ _ verdict en₂ ⟨rfl, rfl, rfl, rfl⟩ update
    refine ⟨fun _ => frame.2.2.1.trans (post.1 rfl), ?_⟩
    intro used cut truePoll
    exact False.elim (Bool.noConfusion (show false = true from (post.2 used cut truePoll).2.1))

private abbrev NativeBigUInt := num_bigint.biguint.BigUint
private abbrev NativeOperandsResult := core.result.Result (Option (NativeBigUInt × NativeBigUInt)) nbe.Fail

private def nativeOperandsRouteExit (route : nbe.Engine ⊕ (NativeOperandsResult × nbe.Engine)) :
    CancelMemberExit :=
  route.elim (cancelExit false) (fun p => cancelExit (resultFailed p.1) p.2)

private theorem l014_cancel_native_operands_step (own : Option InputId) (x : In Engine.native_operands.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.native_operands.index x) (members Engine.native_operands.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, op, nativeName, lhs, rhs, whnf⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  change (Twin.Body.Kernel.nbe.Engine.native_operands.member (en, op, nativeName, lhs, rhs, whnf)).evalWith calls _ q =
    .ok (out, rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.native_operands.member at run
  obtain ⟨⟨first, en₁⟩, mid, step, run⟩ := bind_call_ok run
  have firstPost := (ih _ _ _ _ _ step).2 legal ready
  cases first with
  | Err _ =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    rw [← Result.ok_injective finish]
    subst mid
    exact firstPost
  | Ok first =>
    obtain ⟨pre, cut⟩ := consumed _ _ _ _ _ step
    have ready₁ : en₁.aborted = false := firstPost.1 rfl
    have legal₁ := allReplies_suffix (cut ▸ legal)
    refine cancel_compose_after_false cut (firstPost.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
    cases first with
    | none =>
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
      rw [← Result.ok_injective finish]
      exact .noReads (fun _ => ready₁) same.symm
    | some first =>
      obtain ⟨isAdd, _, run⟩ := bind_lift_ok run
      obtain ⟨route, routedAt, routeRun, run⟩ := MBody.evalWith_bind_ok run
      have routePost : CancelMemberPost (nativeOperandsRouteExit route) mid routedAt := by
        by_cases add : isAdd = true
        · replace routeRun := (evalWith_dite_pos add).symm.trans routeRun
          obtain ⟨isOne, _, routeRun⟩ := bind_lift_ok routeRun
          by_cases one : isOne = true
          · replace routeRun := (evalWith_dite_pos one).symm.trans routeRun
            by_cases reducing : whnf = true
            · replace routeRun := (evalWith_dite_pos reducing).symm.trans routeRun
              obtain ⟨choice, after, selected, routeRun⟩ := MBody.evalWith_bind_ok routeRun
              by_cases probe : core.option.Option.is_none en₁.probe = true
              · replace selected := (evalWith_dite_pos probe).symm.trans selected
                obtain ⟨_, _, selected⟩ := bind_lift_ok selected
                obtain ⟨_, _, selected⟩ := bind_lift_ok selected
                obtain ⟨isRecursor, _, selected⟩ := bind_lift_ok selected
                by_cases recursor : isRecursor = true
                · replace selected := (evalWith_dite_pos recursor).symm.trans selected
                  obtain ⟨⟨r, en₂⟩, calledAt, call, selected⟩ := bind_call_ok selected
                  have post := (ih _ _ _ _ _ call).2 legal₁ ready₁
                  obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok selected
                  subst calledAt
                  cases r with
                  | Err _ =>
                    have eq := Result.ok_injective finish
                    subst choice
                    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok routeRun
                    rw [← Result.ok_injective finish]
                    subst after
                    exact post
                  | Ok _ =>
                    obtain ⟨_, _, finish⟩ := bind_eq_ok finish
                    have eq := Result.ok_injective finish
                    subst choice
                    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok routeRun
                    rw [← Result.ok_injective finish]
                    subst after
                    exact post
                · replace selected := (evalWith_dite_neg recursor).symm.trans selected
                  obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok selected
                  have eq := Result.ok_injective finish
                  subst choice
                  subst after
                  obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok routeRun
                  rw [← Result.ok_injective finish]
                  exact .noReads (fun _ => ready₁) same.symm
              · replace selected := (evalWith_dite_neg probe).symm.trans selected
                obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok selected
                have eq := Result.ok_injective finish
                subst choice
                subst after
                obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok routeRun
                rw [← Result.ok_injective finish]
                exact .noReads (fun _ => ready₁) same.symm
            · obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg reducing).symm.trans routeRun)
              rw [← Result.ok_injective finish]
              exact .noReads (fun _ => ready₁) same.symm
          · obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg one).symm.trans routeRun)
            rw [← Result.ok_injective finish]
            exact .noReads (fun _ => ready₁) same.symm
        · obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg add).symm.trans routeRun)
          rw [← Result.ok_injective finish]
          exact .noReads (fun _ => ready₁) same.symm
      cases route with
      | inr route =>
        obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
        rw [← Result.ok_injective finish]
        subst routedAt
        exact routePost
      | inl en₂ =>
        obtain ⟨routeUsed, routeCut⟩ := member_prefix consumed _ _ routeRun
        have legal₂ := allReplies_suffix (routeCut ▸ legal₁)
        have ready₂ : en₂.aborted = false := routePost.1 rfl
        obtain ⟨⟨r, en₃⟩, after, call, run⟩ := bind_call_ok run
        have post := (ih _ _ _ _ _ call).2 legal₂ ready₂
        obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
        subst after
        rcases out with ⟨res, enOut⟩
        have mapped : cancelExit (resultFailed res) enOut = cancelExit (resultFailed r) en₃ := by
          cases r with
          | Err _ =>
            cases Result.ok_injective finish
            rfl
          | Ok _ =>
            obtain ⟨_, _, finish⟩ := bind_eq_ok finish
            cases Result.ok_injective finish
            rfl
        change CancelMemberPost (cancelExit (resultFailed res) enOut) mid rest
        rw [mapped]
        exact cancel_compose_after_false routeCut (routePost.false_of_success routeCut rfl)
          (consumed _ _ _ _ _ call) post

private theorem verdict_failure_returns_error
    {α : Type} {en en' : nbe.Engine} {q rest : Cursor pureSignature}
    {res : core.result.Result α (error_ast.Error error.Diagnostic)}
    (run : (verdictFailureBody (α := α) en).eval (verdictFailureBody (α := α) en).entry q =
      .ok ((res, en'), rest)) :
    ∃ err, res = .Err err := by
  unfold verdictFailureBody at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨wanted, _, run⟩ := body_bind_lift_ok run
  by_cases wantsNative : core.option.Option.is_some wanted = true
  · obtain ⟨finish, _⟩ := body_lift_ok ((body_dite_pos wantsNative).symm.trans run)
    obtain ⟨_, _, finish⟩ := bind_eq_ok finish
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    exact ⟨_, rfl⟩
  · replace run := (body_dite_neg wantsNative).symm.trans run
    obtain ⟨_, _, _, run⟩ := body_bind_ok run
    obtain ⟨⟨sourceContext, _⟩, _, run⟩ := body_bind_lift_ok run
    cases sourceContext with
    | none =>
      obtain ⟨_, _, _, run⟩ := body_bind_ok run
      obtain ⟨finish, _⟩ := body_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      exact ⟨_, rfl⟩
    | some _ =>
      obtain ⟨_, _, run⟩ := body_bind_lift_ok run
      obtain ⟨_, _, _, run⟩ := body_bind_ok run
      obtain ⟨finish, _⟩ := body_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      exact ⟨_, rfl⟩

private theorem infer_term_success_infer
    {en en' : nbe.Engine} {q rest : Cursor pureSignature} {check₁ : Bool} {e : U32}
    {v : nbe.V}
    (run : (Twin.Body.Kernel.nbe.Engine.infer_term en check₁ e).eval
      (Twin.Body.Kernel.nbe.Engine.infer_term en check₁ e).entry q =
        .ok ((.Ok v, en'), rest)) :
    (Twin.Body.Kernel.nbe.Engine.infer en check₁ nbe.ROOT e).eval
      (Twin.Body.Kernel.nbe.Engine.infer en check₁ nbe.ROOT e).entry q =
        .ok ((.Ok v, en'), rest) := by
  rw [Twin.Body.Kernel.nbe.Engine.infer_term.eq_body] at run
  obtain ⟨⟨r, checked⟩, mid, step, verdict⟩ := body_bind_ok run
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L021_1.eq_body]
    at verdict
  cases r with
  | Err _ =>
    obtain ⟨_, absurd⟩ := verdict_failure_returns_error verdict
    cases absurd
  | Ok value =>
    obtain ⟨finish, same⟩ := body_lift_ok verdict
    obtain ⟨valueEq, stateEq⟩ := Prod.mk.inj (Result.ok_injective finish)
    have valueEq := core.result.Result.Ok.inj valueEq
    change checked = en' at stateEq
    subst value
    subst checked
    subst mid
    exact step

/-- A terminal poll in sort reduction survives verdict extraction and the
checker's type-expected error mapper. -/
private theorem checker_refusal_of_sort_cancelled
    {own : Option InputId} {q middle afterSort rest usedInfer usedSort used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {check₁ : Bool}
    {inferred stopped : nbe.Engine} {v : nbe.V}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (wf : EvalTransferWF ck.en) (legal : AllReplies (LegalReply pureClosures own) q)
    (infer : (Twin.Body.Kernel.nbe.Engine.infer_term ck.en check₁ e).eval
      (Twin.Body.Kernel.nbe.Engine.infer_term ck.en check₁ e).entry q =
        .ok ((.Ok v, inferred), middle))
    (inferCut : q = usedInfer ++ middle) (preFalse : AllFalsePolls usedInfer)
    (sort : (Twin.Body.Kernel.nbe.Engine.sort_level inferred v).eval
      (Twin.Body.Kernel.nbe.Engine.sort_level inferred v).entry middle =
        .ok ((.Err (), stopped), afterSort))
    (sortCut : middle = usedSort ++ afterSort) (terminal : TerminalTruePoll usedSort)
    (cancelled : EngineCancelled stopped)
    (run : (Twin.Body.Kernel.check.Checker.infer_sort ck e check₁).eval
      (Twin.Body.Kernel.check.Checker.infer_sort ck e check₁).entry q =
        .ok ((res, ck'), rest))
    (usedCut : q = used ++ rest) :
    TerminalTruePoll used ∧ (∃ err, res = .Err err) ∧ ck'.en.aborted = false ∧
      ck'.en.budget.reached = some .Cancelled ∧
      (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  rw [Twin.Body.Kernel.check.Checker.infer_sort.eq_body] at run
  obtain ⟨⟨inferredValue, en₁⟩, mid, step, run⟩ := body_bind_ok run
  obtain ⟨valueEngine, midEq⟩ := Prod.mk.inj (Result.ok_injective (step.symm.trans infer))
  obtain ⟨valueEq, enEq⟩ := Prod.mk.inj valueEngine
  subst inferredValue
  subst en₁
  subst mid
  obtain ⟨⟨result, after⟩, mid, step, run⟩ := body_bind_ok run
  rw [Twin.Body.Kernel.nbe.Engine.level_of_sort.eq_body] at step
  obtain ⟨⟨status, en₂⟩, mid₂, step, verdict⟩ := body_bind_ok step
  obtain ⟨rf, midEq⟩ := Prod.mk.inj (Result.ok_injective (step.symm.trans sort))
  obtain ⟨statusEq, enEq⟩ := Prod.mk.inj rf
  subst status
  subst en₂
  subst mid₂
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i1271201899.LeapRefinement.Host.Twin.Bodies.L021_1.eq_body]
    at verdict
  obtain ⟨_, failure⟩ := cancelled.2.2
  obtain ⟨⟨tail, tailCut, noPoll⟩, ⟨err, rfl⟩, rfl⟩ :=
    verdict_plain_failure_no_poll failure verdict
  obtain ⟨mapped, map, run⟩ := body_bind_lift_ok run
  unfold core.result.Result.map_err at map
  obtain ⟨_, _, map⟩ := bind_eq_ok map
  cases Result.ok_injective map
  obtain ⟨returned, same⟩ := body_lift_ok run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
  subst mid
  have full : q = (usedInfer ++ (usedSort ++ tail)) ++ rest := by
    rw [inferCut, sortCut, tailCut, List.append_assoc, List.append_assoc]
  have usedEq := List.append_cancel_right (usedCut.symm.trans full)
  have prefixPoll := (terminal.append_no_poll noPoll).prepend_false preFalse
  refine ⟨usedEq ▸ prefixPoll, ⟨_, rfl⟩, cancelled.1, cancelled.2.1, ?_⟩
  intro recorded
  have infer := infer_term_success_infer infer
  rw [Twin.Body.Kernel.nbe.Engine.infer.eq_body] at infer
  rw [Twin.Body.Kernel.nbe.Engine.sort_level.eq_body] at sort
  have static := WF.EvalTransferWF.toStatic wf
  have inferredPost := (RecL014.l014_rec_uncond own ck.en.t ck.en.env ck.en.context static
    Engine.infer.index (ck.en, check₁, nbe.ROOT, e) q (.Ok v, inferred) middle infer).2 legal
      ⟨⟨rfl, rfl, rfl, wf.storeLevelsWF, wf.storeLevelMapFlat⟩, trivial, trivial, trivial⟩
      true ⟨Rec.HasRecMode.ofRecordedModeOK recorded, trivial, trivial, trivial⟩
  have stoppedPost := (RecL014.l014_rec_uncond own ck.en.t ck.en.env ck.en.context static
    Engine.sort_level.index (inferred, v) middle (.Err (), stopped) afterSort sort).2
      (allReplies_suffix (inferCut ▸ legal)) ⟨inferredPost.1.2, trivial⟩
      true ⟨inferredPost.2.2, trivial⟩
  exact Rec.HasRecMode.toRecordedModeOK stoppedPost.2.2

private theorem l014_cancel_as_nat_step (own : Option InputId) (x : In Engine.as_nat.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.as_nat.index x) (members Engine.as_nat.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, v⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  change (Twin.Body.Kernel.nbe.Engine.as_nat.member (en, v)).evalWith calls _ q =
    .ok (out, rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.as_nat.member at run
  obtain ⟨⟨r, en₁⟩, mid, step, run⟩ := bind_call_ok run
  have first := (ih _ _ _ _ _ step)
  have post := first.2 legal ready
  cases r with
  | Err _ =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    subst mid
    rw [← Result.ok_injective finish]
    exact post
  | Ok _ =>
    obtain ⟨pre, cut⟩ := first.1
    have next := ih _ _ _ _ _ (MBody.evalWith_call_ok run)
    exact cancel_compose_after_false cut (post.false_of_success cut rfl) next.1
      (next.2 (allReplies_suffix (cut ▸ legal)) (post.1 rfl))

private theorem l014_cancel_pi_domain_step (own : Option InputId) (x : In Engine.pi_domain.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.pi_domain.index x) (members Engine.pi_domain.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, pi⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  change (Twin.Body.Kernel.nbe.Engine.pi_domain.member (en, pi)).evalWith calls _ q =
    .ok (out, rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.pi_domain.member at run
  cases pi <;> exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready

private theorem l014_cancel_nat_from_whnf_step (own : Option InputId) (x : In Engine.nat_from_whnf.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.nat_from_whnf.index x) (members Engine.nat_from_whnf.index x) := by
  intro calls ih q out rest run
  rcases x with ⟨en, v⟩
  change (Twin.Body.Kernel.nbe.Engine.nat_from_whnf.member (en, v)).evalWith calls _ q =
    .ok (out, rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.nat_from_whnf.member at run
  exact ih Engine.nat_from_whnf_loop.index (en, v, 0#u64) q out rest (MBody.evalWith_call_ok run)

private theorem packed_eval_no_poll (view : nbe.View) (e : U32) :
    (Twin.Body.Kernel.nbe.View.impl.packed view e).ReadsWithin
      (fun site : PureSite => site ≠ .cancelPoll) := by
  reads_within

private theorem l014_cancel_ty_pi_step (own : Option InputId) (x : In Engine.ty_pi.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.ty_pi.index x) (members Engine.ty_pi.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, ty⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  change (Twin.Body.Kernel.nbe.Engine.ty_pi.member (en, ty)).evalWith calls _ q =
    .ok (out, rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.ty_pi.member at run
  obtain ⟨route, mid, step, run⟩ := MBody.evalWith_bind_ok run
  have early : ∃ pre, q = pre ++ mid ∧ AllFalsePolls pre ∧
      (route.elim (fun _ => True) (fun out => out.2.aborted = false)) := by
    cases ty with
    | Value _ =>
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok step
      rw [← Result.ok_injective finish]
      exact ⟨[], same.symm, (fun _ mem => nomatch mem), trivial⟩
    | Term env₁ e =>
      obtain ⟨view, _, step⟩ := bind_lift_ok step
      obtain ⟨packed, _, read, step⟩ := bind_body_ok step
      obtain ⟨pre, cut, noPoll⟩ := (packed_eval_no_poll view e).eval_consumed read
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok step
      refine ⟨pre, same ▸ cut, (allFalsePolls_iff_not_hasTruePoll _).mpr (no_true_poll_of_no_poll noPoll), ?_⟩
      obtain ⟨_, _, finish⟩ := bind_eq_ok finish
      obtain ⟨isPi, _, finish⟩ := bind_eq_ok finish
      by_cases yes : isPi = true
      · rw [ite_eq_left yes] at finish
        obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
        rw [← Result.ok_injective finish]
        exact ready
      · rw [ite_eq_right yes] at finish
        rw [← Result.ok_injective finish]
        trivial
  obtain ⟨pre, cut, preFalse, routeReady⟩ := early
  have legal₁ := allReplies_suffix (cut ▸ legal)
  refine cancel_compose_after_false cut preFalse (member_prefix consumed _ _ run) ?_
  cases route with
  | inr out' =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    rw [← Result.ok_injective finish]
    exact .noReads (fun _ => routeReady) same.symm
  | inl ty =>
    obtain ⟨⟨r, en₁⟩, after, call, run⟩ := bind_call_ok run
    have result := ih _ _ _ _ _ call
    have post := result.2 legal₁ ready
    cases r with
    | Err _ =>
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
      subst after
      rw [← Result.ok_injective finish]
      exact post
    | Ok _ =>
      obtain ⟨read, readCut⟩ := result.1
      have legal₂ := allReplies_suffix (readCut ▸ legal₁)
      refine cancel_compose_after_false readCut (post.false_of_success readCut rfl)
        (member_prefix consumed _ _ run) ?_
      obtain ⟨⟨r, en₂⟩, normalAt, normalize, run⟩ := bind_call_ok run
      have post := (ih _ _ _ _ _ normalize).2 legal₂ (post.1 rfl)
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
      subst normalAt
      cases r with
      | Err _ =>
        rw [← Result.ok_injective finish]
        exact post
      | Ok _ =>
        obtain ⟨_, _, finish⟩ := bind_eq_ok finish
        obtain ⟨shape, _, finish⟩ := bind_eq_ok finish
        cases shape <;> rw [← Result.ok_injective finish] <;> exact post

private theorem l014_cancel_type_level_step (own : Option InputId) (x : In Engine.type_level.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.type_level.index x) (members Engine.type_level.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, v⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.type_level.index = Engine.type_level.member from
    member_eq% Engine.type_level.index] at run
  unfold Twin.Body.Kernel.nbe.Engine.type_level.member at run
  obtain ⟨depth, _, run⟩ := bind_lift_ok run
  by_cases overflow : depth > en.depth_limit
  · replace run := (evalWith_dite_pos overflow).symm.trans run
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    obtain ⟨_, _, finish⟩ := bind_eq_ok finish
    obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
    rw [← Result.ok_injective finish]
    exact .noReads (fun impossible => by cases impossible) same.symm
  · replace run := (evalWith_dite_neg overflow).symm.trans run
    obtain ⟨⟨r, en₁⟩, mid, step, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ step).2 legal ready
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    obtain ⟨_, _, finish⟩ := bind_eq_ok finish
    subst mid
    rw [← Result.ok_injective finish]
    exact post

private theorem export_level_reads_no_poll
    (en : nbe.Engine) (level : U32) :
    (Twin.Body.Kernel.nbe.Engine.export_level en level).ReadsWithin
      (fun site : PureSite => site ≠ .cancelPoll) := by
  reads_within

private theorem checker_sort_poll_in_level_of_sort
    {ck ck' : check.Checker} {e : U32} {check₁ : Bool}
    {inferred : nbe.Engine} {v : nbe.V}
    {q middle rest usedInfer used : Cursor pureSignature}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (infer : (Twin.Body.Kernel.nbe.Engine.infer_term ck.en check₁ e).eval
      (Twin.Body.Kernel.nbe.Engine.infer_term ck.en check₁ e).entry q =
        .ok ((.Ok v, inferred), middle))
    (inferCut : q = usedInfer ++ middle) (inferFalse : AllFalsePolls usedInfer)
    (run : (Twin.Body.Kernel.check.Checker.infer_sort ck e check₁).eval
      (Twin.Body.Kernel.check.Checker.infer_sort ck e check₁).entry q =
        .ok ((res, ck'), rest))
    (cut : q = used ++ rest) (polled : HasTruePoll used) :
    ∃ status sorted afterSort usedSort extra,
      (Twin.Body.Kernel.nbe.Engine.level_of_sort inferred v).eval
        (Twin.Body.Kernel.nbe.Engine.level_of_sort inferred v).entry middle =
          .ok ((status, sorted), afterSort) ∧
      middle = usedSort ++ afterSort ∧ afterSort = extra ++ rest ∧
      HasTruePoll usedSort ∧ AllReplies (fun r => r.site ≠ PureSite.cancelPoll) extra ∧
      used = usedInfer ++ (usedSort ++ extra) := by
  rw [Twin.Body.Kernel.check.Checker.infer_sort.eq_body] at run
  obtain ⟨⟨inferredValue, en₁⟩, mid, step, run⟩ := body_bind_ok run
  obtain ⟨valueEngine, midEq⟩ := Prod.mk.inj (Result.ok_injective (step.symm.trans infer))
  obtain ⟨valueEq, enEq⟩ := Prod.mk.inj valueEngine
  subst inferredValue
  subst en₁
  subst mid
  obtain ⟨⟨status, sorted⟩, afterSort, sortRun, run⟩ := body_bind_ok run
  obtain ⟨mapped, _, run⟩ := body_bind_lift_ok run
  have noPoll : ∃ extra, afterSort = extra ++ rest ∧
      AllReplies (fun r => r.site ≠ PureSite.cancelPoll) extra := by
    cases mapped with
    | Err rejected =>
      exact ⟨[], (body_lift_ok run).2.symm, fun _ mem => nomatch mem⟩
    | Ok lv =>
      obtain ⟨_, mid, exportRun, run⟩ := body_bind_ok run
      have same := (body_lift_ok run).2
      rw [← same] at exportRun
      exact (export_level_reads_no_poll sorted lv).eval_consumed exportRun
  obtain ⟨extra, extraCut, noPoll⟩ := noPoll
  obtain ⟨usedSort, sortCut⟩ := body_prefix _ _ sortRun
  have full : q = (usedInfer ++ (usedSort ++ extra)) ++ rest := by
    rw [inferCut, sortCut, extraCut, List.append_assoc, List.append_assoc]
  have usedEq := List.append_cancel_right (cut.symm.trans full)
  have sortPolled : HasTruePoll usedSort := by
    obtain ⟨token, returned, ticket, mem⟩ := usedEq ▸ polled
    rcases List.mem_append.mp mem with early | later
    · exact ((allFalsePolls_iff_not_hasTruePoll _).mp inferFalse ⟨token, returned, ticket, early⟩).elim
    rcases List.mem_append.mp later with within | after
    · exact ⟨token, returned, ticket, within⟩
    · exact (noPoll _ after rfl).elim
  exact ⟨status, sorted, afterSort, usedSort, extra, sortRun, sortCut, extraCut, sortPolled, noPoll, usedEq⟩

private theorem l014_cancel_conv_lambdas_step (own : Option InputId) (x : In Engine.conv_lambdas.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.conv_lambdas.index x)
      (members Engine.conv_lambdas.index x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i y q w mid call => (ih i y q w mid call).1) _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.conv_lambdas.index = Engine.conv_lambdas.member from
    member_eq% Engine.conv_lambdas.index] at run
  rcases x with ⟨en, left, right⟩
  unfold Engine.conv_lambdas.member at run
  dsimp only at run
  obtain ⟨⟨res, c, backArg₀, backArg₁, back⟩, mid, call, finish⟩ := MBody.evalWith_bind_ok run
  obtain ⟨returned, rfl⟩ := MBody.evalWith_lift_ok finish
  cases Result.ok_injective returned
  exact (ih Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index ((left, right, en, en.d), PUnit.unit) q
    (res, c, backArg₀, backArg₁, back) rest (MBody.evalWith_call_ok call)).2 legal ready

private theorem l014_cancel_conv_lambdas_writeback_step (own : Option InputId) (x : In Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x)
      (members Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i y q w mid call => (ih i y q w mid call).1) _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index = Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member from
    member_eq% Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index] at run
  rcases x with ⟨⟨left, right, en, depth⟩, ⟨⟩⟩
  unfold Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member at run
  dsimp only at run
  obtain ⟨⟨res, leftOut, rightOut, enOut⟩, mid, call, finish⟩ := MBody.evalWith_bind_ok run
  obtain ⟨returned, rfl⟩ := MBody.evalWith_lift_ok finish
  cases Result.ok_injective returned
  exact (ih Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index (left, right, en, depth) q
    (res, leftOut, rightOut, enOut) rest (MBody.evalWith_call_ok call)).2 legal ready

private theorem l014_cancel_conv_pis_step (own : Option InputId) (x : In Engine.conv_pis.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.conv_pis.index x)
      (members Engine.conv_pis.index x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i y q w mid call => (ih i y q w mid call).1) _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.conv_pis.index = Engine.conv_pis.member from
    member_eq% Engine.conv_pis.index] at run
  rcases x with ⟨en, left, right⟩
  unfold Engine.conv_pis.member at run
  dsimp only at run
  obtain ⟨⟨res, c, backArg₀, backArg₁, back⟩, mid, call, finish⟩ := MBody.evalWith_bind_ok run
  obtain ⟨returned, rfl⟩ := MBody.evalWith_lift_ok finish
  cases Result.ok_injective returned
  exact (ih Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index ((left, right, en, en.d), PUnit.unit) q
    (res, c, backArg₀, backArg₁, back) rest (MBody.evalWith_call_ok call)).2 legal ready

private theorem l014_cancel_conv_pis_writeback_step (own : Option InputId) (x : In Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x)
      (members Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i y q w mid call => (ih i y q w mid call).1) _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index = Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member from
    member_eq% Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index] at run
  rcases x with ⟨⟨left, right, en, depth⟩, ⟨⟩⟩
  unfold Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member at run
  dsimp only at run
  obtain ⟨⟨res, leftOut, rightOut, enOut⟩, mid, call, finish⟩ := MBody.evalWith_bind_ok run
  obtain ⟨returned, rfl⟩ := MBody.evalWith_lift_ok finish
  cases Result.ok_injective returned
  exact (ih Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index (left, right, en, depth) q
    (res, leftOut, rightOut, enOut) rest (MBody.evalWith_call_ok call)).2 legal ready

private theorem l014_cancel_apply_many_step (own : Option InputId) (x : In Engine.apply_many.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.apply_many.index x)
      (members Engine.apply_many.index x) := by
  intro calls ih q out rest run
  rw [show members Engine.apply_many.index = Engine.apply_many.member from
    member_eq% Engine.apply_many.index] at run
  rcases x with ⟨en, fn, args⟩
  unfold Engine.apply_many.member at run
  exact ih Engine.apply_many_loop0.index (args, en, fn, 0#usize, en.env, en.context) q out rest
    (MBody.evalWith_call_ok run)

private theorem l014_cancel_eval_under_args_step (own : Option InputId)
    (x : In Engine.eval_under_args.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_under_args.index x)
      (members Engine.eval_under_args.index x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i y q w mid call => (ih i y q w mid call).1) _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.eval_under_args.index = Engine.eval_under_args.member from
    member_eq% Engine.eval_under_args.index] at run
  rcases x with ⟨en, env₁, args, body⟩
  unfold Engine.eval_under_args.member at run
  obtain ⟨⟨res, en', env', count⟩, mid, step, finish⟩ := MBody.evalWith_bind_ok run
  obtain ⟨returned, rfl⟩ := MBody.evalWith_lift_ok finish
  cases Result.ok_injective returned
  exact (ih Engine.eval_under_args_mut.index (en, env₁, args, Slice.len args, body) q
    (res, en', env', count) rest (MBody.evalWith_call_ok step)).2 legal ready

private theorem l014_cancel_conv_types_step (own : Option InputId) (x : In Engine.conv_types.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.conv_types.index x)
      (members Engine.conv_types.index x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i y q w mid call => (ih i y q w mid call).1) _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.conv_types.index = Engine.conv_types.member from
    member_eq% Engine.conv_types.index] at run
  rcases x with ⟨en, left, right⟩
  unfold Engine.conv_types.member at run
  obtain ⟨equal, _, run⟩ := bind_lift_ok run
  by_cases same : equal = true
  · obtain ⟨returned, cursor⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos same).symm.trans run)
    cases Result.ok_injective returned
    exact CancelMemberPost.noReads (fun _ => ready) cursor.symm
  · exact (ih Engine.conv.index (en, left, right) q out rest
      (MBody.evalWith_call_ok ((evalWith_dite_neg same).symm.trans run))).2 legal ready

private theorem eval_let_cancel_control {own : Option InputId} {en en' : nbe.Engine}
    {env₁ : nbe.EnvId} {value body : U32} {res : core.result.Result nbe.V nbe.Fail}
    {q rest : Cursor pureSignature}
    (post : L014CancelSpec own Engine.eval_let_loop.index (value, en, env₁, body) q (res, en') rest) :
    L014CancelSpec own Engine.eval_let.index (en, env₁, value, body) q (res, en') rest := by
  refine ⟨post.1, ?_⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed res) en') q rest
  exact post.2 legal ready

private theorem l014_cancel_eval_let_step (own : Option InputId) (x : In Engine.eval_let.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_let.index x)
      (members Engine.eval_let.index x) := by
  intro calls ih q out rest run
  rw [show members Engine.eval_let.index = Engine.eval_let.member from
    member_eq% Engine.eval_let.index] at run
  rcases x with ⟨en, env₁, value, body⟩
  unfold Engine.eval_let.member at run
  rcases out with ⟨res, en'⟩
  exact eval_let_cancel_control (ih Engine.eval_let_loop.index (value, en, env₁, body) q (res, en') rest
    (MBody.evalWith_call_ok run))

private theorem l014_cancel_eval_lam_args_step (own : Option InputId)
    (x : In Engine.eval_lam_args.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_lam_args.index x)
      (members Engine.eval_lam_args.index x) := by
  intro calls ih q out rest run
  rw [show members Engine.eval_lam_args.index = Engine.eval_lam_args.member from
    member_eq% Engine.eval_lam_args.index] at run
  rcases x with ⟨en, env₁, args, index, lamEnv, firstArg, body⟩
  unfold Engine.eval_lam_args.member at run
  obtain ⟨pushed, _, run⟩ := bind_lift_ok run
  exact ih Engine.eval_lam_args_loop0.index
    (args, en, env₁, index, lamEnv, firstArg, body, pushed, 1#usize, nbe.UNUSED, en.env, en.context)
    q out rest (MBody.evalWith_call_ok run)

private theorem l014_cancel_increment_operand_step (own : Option InputId)
    (x : In Engine.increment_operand.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.increment_operand.index x)
      (members Engine.increment_operand.index x) := by
  intro calls ih q out rest run
  rw [show members Engine.increment_operand.index = Engine.increment_operand.member from
    member_eq% Engine.increment_operand.index] at run
  rcases x with ⟨en, root, add, one⟩
  unfold Engine.increment_operand.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨slot, _, run⟩ := bind_lift_ok run
  exact ih Engine.increment_operand_loop.index
    (en, root, add, one, root, alloc.vec.Vec.new _, decide (slot.whnf_or_domain = nbe.NONE),
      nbe.NONE, en.env, en.context) q out rest (MBody.evalWith_call_ok run)

private theorem l014_cancel_unfold_step (own : Option InputId) (x : In Engine.unfold.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.unfold.index x)
      (members Engine.unfold.index x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i y q w mid call => (ih i y q w mid call).1) _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.unfold.index = Engine.unfold.member from
    member_eq% Engine.unfold.index] at run
  rcases x with ⟨en, constant, levels, spine, whnf⟩
  unfold Engine.unfold.member at run
  obtain ⟨⟨res, en'⟩, mid, step, run⟩ := bind_call_ok run
  have first := ih Engine.native_arithmetic.index (en, constant, spine, whnf) q (res, en') mid step
  have post : CancelMemberPost (cancelExit (resultFailed res) en') q mid := first.2 legal ready
  cases res with
  | Err _ =>
    obtain ⟨returned, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective returned
    exact post
  | Ok value =>
    cases value with
    | some _ =>
      obtain ⟨returned, rfl⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective returned
      exact post
    | none =>
      obtain ⟨pre, cut⟩ := first.1
      have next := ih Engine.unfold_body.index (en', constant, levels, spine) mid out rest
        (MBody.evalWith_call_ok run)
      exact cancel_compose_after_false cut (post.false_of_success cut rfl) next.1
        (next.2 (allReplies_suffix (cut ▸ legal)) (post.1 rfl))

private theorem eval_memo_cancel_post {own : Option InputId}
    {en : nbe.Engine} {env₁ : nbe.EnvId} {e : U32} {packed : scope_backend.PackedNode}
    {out : Out Engine.eval.index} {q rest : Cursor pureSignature}
    (post : L014CancelSpec own Engine.eval_memo.index (en, env₁, e, packed) q out rest)
    (legal : AllReplies (LegalReply pureClosures own) q) (ready : en.aborted = false) :
    CancelMemberPost (cancelMemberExit Engine.eval.index out) q rest :=
  post.2 legal ready

private theorem eval_leaf_cancel_post {own : Option InputId}
    {en : nbe.Engine} {env₁ : nbe.EnvId} {e : U32} {packed : scope_backend.PackedNode}
    {out : Out Engine.eval.index} {q rest : Cursor pureSignature}
    (post : L014CancelSpec own Engine.eval_leaf.index (en, env₁, e, packed) q out rest)
    (legal : AllReplies (LegalReply pureClosures own) q) (ready : en.aborted = false) :
    CancelMemberPost (cancelMemberExit Engine.eval.index out) q rest :=
  post.2 legal ready

private theorem l014_cancel_eval_step (own : Option InputId) (x : In Engine.eval.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval.index x)
      (members Engine.eval.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.eval.index = Engine.eval.member from member_eq% Engine.eval.index] at run
  rcases x with ⟨en, env₁, e⟩
  change en.aborted = false at ready
  unfold Engine.eval.member at run
  obtain ⟨view, _, run⟩ := bind_lift_ok run
  obtain ⟨packed, mid, read, run⟩ := bind_body_ok run
  obtain ⟨pre, cut, noPoll⟩ := (packed_eval_no_poll view e).eval_consumed read
  have falseBefore := (allFalsePolls_iff_not_hasTruePoll _).mpr (no_true_poll_of_no_poll noPoll)
  have tailLegal := allReplies_suffix (cut ▸ legal)
  obtain ⟨kind, _, run⟩ := bind_lift_ok run
  cases kind <;> dsimp only at run
  case Bound =>
    obtain ⟨step, same⟩ := MBody.evalWith_lift_ok run
    obtain ⟨idx, _, lookup⟩ := bind_eq_ok step
    have control := Rec.nbe.Engine.lookup.rec_mode en.native en.wanted en.aborted en.probe
      en env₁ idx out ⟨rfl, rfl, rfl, rfl⟩ lookup
    have post := CancelMemberPost.noReads (exit := cancelExit (resultFailed out.1) out.2)
      (fun _ => control.2.2.2.1.trans ready) same.symm
    exact cancel_compose_after_false cut falseBefore ⟨[], same.symm⟩ post
  case App | Lam | Pi | Let | Proj =>
    have call := ih Engine.eval_memo.index (en, env₁, e, packed) mid out rest (MBody.evalWith_call_ok run)
    exact cancel_compose_after_false cut falseBefore call.1 (eval_memo_cancel_post call tailLegal ready)
  all_goals
    have call := ih Engine.eval_leaf.index (en, env₁, e, packed) mid out rest (MBody.evalWith_call_ok run)
    exact cancel_compose_after_false cut falseBefore call.1 (eval_leaf_cancel_post call tailLegal ready)

private theorem extra_eval_no_poll (view : nbe.View) (e : U32) :
    (Twin.Body.Kernel.nbe.View.impl.extra view e).ReadsWithin
      (fun site : PureSite => site ≠ .cancelPoll) := by
  reads_within

private theorem quiet_read_then_member {exit : CancelMemberExit}
    {α : Type} {body : Body pureSignature α} {out : α} {q mid rest : Cursor pureSignature}
    (quiet : body.ReadsWithin (fun site : PureSite => site ≠ .cancelPoll))
    (read : body.eval body.entry q = .ok (out, mid))
    (suffix : ∃ used, mid = used ++ rest) (post : CancelMemberPost exit mid rest) :
    CancelMemberPost exit q rest := by
  obtain ⟨pre, cut, noPoll⟩ := quiet.eval_consumed read
  exact cancel_compose_after_false cut ((allFalsePolls_iff_not_hasTruePoll _).mpr
    (no_true_poll_of_no_poll noPoll)) suffix post

private theorem eval_under_args_aborted (en : nbe.Engine) (env₁ : nbe.EnvId)
    (args : Slice nbe.V) (body : U32) :
    cancelInputAborted Engine.eval_under_args.index (en, env₁, args, body) = en.aborted := rfl

private theorem eval_under_args_exit (res : core.result.Result nbe.V nbe.Fail) (en : nbe.Engine) :
    cancelMemberExit Engine.eval_under_args.index (res, en) = cancelExit (resultFailed res) en := rfl

private theorem eval_let_loop_exit (res : core.result.Result nbe.V nbe.Fail) (en : nbe.Engine) :
    cancelMemberExit Engine.eval_let_loop.index (res, en) = cancelExit (resultFailed res) en := rfl

private theorem eval_let_loop_under_args_post {own : Option InputId}
    {en : nbe.Engine} {env₁ : nbe.EnvId} {args : Slice nbe.V} {body : U32}
    {out : Out Engine.eval_let_loop.index} {q rest : Cursor pureSignature}
    (post : L014CancelSpec own Engine.eval_under_args.index (en, env₁, args, body) q out rest)
    (legal : AllReplies (LegalReply pureClosures own) q) (ready : en.aborted = false) :
    CancelMemberPost (cancelMemberExit Engine.eval_let_loop.index out) q rest := by
  rcases out with ⟨res, en'⟩
  rw [eval_let_loop_exit]
  have fields := post.2 legal ((eval_under_args_aborted en env₁ args body).trans ready)
  rw [eval_under_args_exit] at fields
  exact fields

private theorem l014_cancel_eval_let_loop_step (own : Option InputId) (x : In Engine.eval_let_loop.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_let_loop.index x)
      (members Engine.eval_let_loop.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.eval_let_loop.index = Engine.eval_let_loop.member from
    member_eq% Engine.eval_let_loop.index] at run
  rcases x with ⟨e, en, env₁, body⟩
  change en.aborted = false at ready
  unfold Engine.eval_let_loop.member at run
  obtain ⟨⟨res, en₁⟩, mid, step, run⟩ := bind_call_ok run
  have post := ih Engine.eval.index (en, env₁, e) q (res, en₁) mid step
  have fields : CancelMemberPost (cancelExit (resultFailed res) en₁) q mid := post.2 legal ready
  cases res with
  | Err err =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    subst mid
    cases Result.ok_injective finish
    exact fields
  | Ok value =>
    obtain ⟨pre, cut⟩ := post.1
    have legal₁ := allReplies_suffix (cut ▸ legal)
    have ready₁ := fields.1 rfl
    refine cancel_compose_after_false cut (fields.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
    obtain ⟨view, _, run⟩ := bind_lift_ok run
    obtain ⟨packed, next, read, run⟩ := bind_body_ok run
    obtain ⟨_, readCut, _⟩ := (packed_eval_no_poll view body).eval_consumed read
    have legal₂ := allReplies_suffix (readCut ▸ legal₁)
    refine quiet_read_then_member (packed_eval_no_poll view body) read (member_prefix consumed _ _ run) ?_
    obtain ⟨kind, _, run⟩ := bind_lift_ok run
    obtain ⟨isLet, _, run⟩ := bind_lift_ok run
    by_cases nested : isLet = true
    · replace run := (evalWith_dite_pos nested).symm.trans run
      obtain ⟨extraView, _, run⟩ := bind_lift_ok run
      obtain ⟨index, _, run⟩ := bind_lift_ok run
      obtain ⟨extra, after, read, run⟩ := bind_body_ok run
      obtain ⟨_, readCut', _⟩ := (extra_eval_no_poll extraView index).eval_consumed read
      have legal₃ := allReplies_suffix (readCut' ▸ legal₂)
      refine quiet_read_then_member (extra_eval_no_poll extraView index) read (member_prefix consumed _ _ run) ?_
      obtain ⟨nextValue, _, run⟩ := bind_lift_ok run
      obtain ⟨nextBody, _, run⟩ := bind_lift_ok run
      obtain ⟨⟨nextEnv, en₂⟩, extend, run⟩ := bind_lift_ok run
      have mode := Rec.nbe.Engine.extend.rec_mode en₁.native en₁.wanted en₁.aborted en₁.probe
        en₁ env₁ value (nextEnv, en₂) ⟨rfl, rfl, rfl, rfl⟩ extend
      exact (ih Engine.eval_let_loop.index (nextValue, en₂, nextEnv, nextBody) after out rest
        (MBody.evalWith_call_ok run)).2 legal₃ (mode.2.2.2.1.trans ready₁)
    · replace run := (evalWith_dite_neg nested).symm.trans run
      obtain ⟨args, _, run⟩ := bind_lift_ok run
      have call := MBody.evalWith_call_ok run
      exact eval_let_loop_under_args_post (ih Engine.eval_under_args.index (en₁, env₁, args, body)
        next out rest call) legal₂ ready₁

private theorem l014_cancel_eval_compound_step (own : Option InputId) (x : In Engine.eval_compound.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_compound.index x)
      (members Engine.eval_compound.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.eval_compound.index = Engine.eval_compound.member from
    member_eq% Engine.eval_compound.index] at run
  rcases x with ⟨en, env₁, packed⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  unfold Engine.eval_compound.member at run
  obtain ⟨kind, _, run⟩ := bind_lift_ok run
  cases kind <;> dsimp only at run
  case Bound | Free | «Sort» | Const | Nat | Str =>
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    change Result.fail Error.panic = Result.ok out at finish
    simp at finish
  case Lam | Pi =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    obtain ⟨⟨dom, body⟩, _, finish⟩ := bind_eq_ok finish
    obtain ⟨⟨value, en₁⟩, push, finish⟩ := bind_eq_ok finish
    have mode := Rec.nbe.Engine.push.rec_mode en.native en.wanted en.aborted en.probe
      en _ (value, en₁) ⟨rfl, rfl, rfl, rfl⟩ push
    cases Result.ok_injective finish
    exact CancelMemberPost.noReads (fun _ => mode.2.2.2.1.trans ready) same.symm
  case App =>
    obtain ⟨⟨fn, arg⟩, _, run⟩ := bind_lift_ok run
    have call := MBody.evalWith_call_ok (callCore := calls) (j := Engine.eval_app.index) (x := (en, env₁, fn, arg)) run
    exact (ih Engine.eval_app.index (en, env₁, fn, arg) q out rest call).2 legal ready
  case Let =>
    obtain ⟨view, _, run⟩ := bind_lift_ok run
    obtain ⟨index, _, run⟩ := bind_lift_ok run
    obtain ⟨extra, mid, read, run⟩ := bind_body_ok run
    obtain ⟨_, cut, _⟩ := (extra_eval_no_poll view index).eval_consumed read
    have legal₁ := allReplies_suffix (cut ▸ legal)
    refine quiet_read_then_member (extra_eval_no_poll view index) read (member_prefix consumed _ _ run) ?_
    obtain ⟨value, _, run⟩ := bind_lift_ok run
    obtain ⟨body, _, run⟩ := bind_lift_ok run
    have call := MBody.evalWith_call_ok (callCore := calls) (j := Engine.eval_let.index)
      (x := (en, env₁, value, body)) run
    exact (ih Engine.eval_let.index (en, env₁, value, body) mid out rest call).2 legal₁ ready
  case Proj =>
    obtain ⟨expr, _, run⟩ := bind_lift_ok run
    obtain ⟨view, _, run⟩ := bind_lift_ok run
    obtain ⟨index, _, run⟩ := bind_lift_ok run
    obtain ⟨extra, mid, read, run⟩ := bind_body_ok run
    obtain ⟨_, cut, _⟩ := (extra_eval_no_poll view index).eval_consumed read
    have legal₁ := allReplies_suffix (cut ▸ legal)
    refine quiet_read_then_member (extra_eval_no_poll view index) read (member_prefix consumed _ _ run) ?_
    obtain ⟨projName, _, run⟩ := bind_lift_ok run
    obtain ⟨field, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨res, en₁⟩, after, call, run⟩ := bind_call_ok run
    have evaluated := ih Engine.eval.index (en, env₁, expr) mid (res, en₁) after call
    have post : CancelMemberPost (cancelExit (resultFailed res) en₁) mid after := evaluated.2 legal₁ ready
    cases res with
    | Err _ =>
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
      subst after
      cases Result.ok_injective finish
      exact post
    | Ok val =>
      obtain ⟨pre, cut⟩ := evaluated.1
      have projected := ih Engine.project.index (en₁, val, projName, field) after out rest
        (MBody.evalWith_call_ok (callCore := calls) (j := Engine.project.index)
          (x := (en₁, val, projName, field)) run)
      exact cancel_compose_after_false cut (post.false_of_success cut rfl) projected.1
        (projected.2 (allReplies_suffix (cut ▸ legal₁)) (post.1 rfl))

private theorem l014_cancel_body_type_step (own : Option InputId) (x : In Engine.body_type.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.body_type.index x) (members Engine.body_type.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, v, arg⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.body_type.index = Engine.body_type.member from
    member_eq% Engine.body_type.index] at run
  unfold Twin.Body.Kernel.nbe.Engine.body_type.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨observed, _, run⟩ := bind_lift_ok run
  cases observed with
  | Lam _ env₁ _ =>
    obtain ⟨⟨extended, en₁⟩, grow, run⟩ := bind_lift_ok run
    have mode := Rec.nbe.Engine.extend.rec_mode en.native en.wanted en.aborted en.probe
      en env₁ arg (extended, en₁) ⟨rfl, rfl, rfl, rfl⟩ grow
    exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal (mode.2.2.2.1.trans ready)
  | _ => exact (vis_not_ok (MBody.evalWith_lift_ok run).1).elim

private theorem l014_cancel_major_premise_step (own : Option InputId) (x : In Engine.major_premise.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.major_premise.index x) (members Engine.major_premise.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, constant, levels, args⟩
  intro legal ready
  change en.aborted = false at ready
  rw [show members Engine.major_premise.index = Engine.major_premise.member from
    member_eq% Engine.major_premise.index] at run
  unfold Twin.Body.Kernel.nbe.Engine.major_premise.member at run
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  obtain ⟨⟨result, en₁⟩, mid, step, run⟩ := bind_call_ok run
  have post : CancelMemberPost (cancelExit (resultFailed result) en₁) q mid :=
    (ih Engine.const_type.index (en, constant, levels) q (result, en₁) mid step).2 legal ready
  cases result with
  | Err _ =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    rw [← Result.ok_injective finish, same]
    exact post
  | Ok ty =>
    obtain ⟨_, cut⟩ := consumed _ _ _ _ _ step
    refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨iter, _, run⟩ := bind_lift_ok run
    obtain ⟨result, after, call, run⟩ := bind_call_ok run
    have tail : CancelMemberPost
        (result.elim (fun p => cancelExit (resultFailed p.1) p.2) (fun p => cancelExit (resultFailed p.1) p.2))
        mid after := (ih Engine.major_premise_loop.index (args, iter, en₁, constant, levels, ty)
          mid result after call).2 (allReplies_suffix (cut ▸ legal)) (post.1 rfl)
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    subst after
    cases result <;> cases Result.ok_injective finish <;> exact tail

private theorem cancel_error_sum_tail {α β : Type} {err : nbe.Fail} {en : nbe.Engine}
    {out : α ⊕ (core.result.Result β nbe.Fail × nbe.Engine)} {leftExit : α → CancelMemberExit}
    {q mid rest : Cursor pureSignature}
    (finish : Result.ok (.inr (.Err err, en)) = Result.ok out) (same : rest = mid)
    (post : CancelMemberPost (cancelExit true en) q mid) :
    CancelMemberPost (out.elim leftExit (fun p => cancelExit (resultFailed p.1) p.2)) q rest := by
  subst rest
  cases Result.ok_injective finish
  exact post

private theorem l014_cancel_structure_eta_loop_step (own : Option InputId) (x : In Engine.structure_eta_loop.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.structure_eta_loop.index x) (members Engine.structure_eta_loop.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨range, en, constant, value, args⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost
    (out.elim (fun p => cancelExit false p.1) (fun p => cancelExit (resultFailed p.1) p.2)) q rest
  rw [show members Engine.structure_eta_loop.index = Engine.structure_eta_loop.member from
    member_eq% Engine.structure_eta_loop.index] at run
  unfold Twin.Body.Kernel.nbe.Engine.structure_eta_loop.member at run
  obtain ⟨⟨next, range₁⟩, _, run⟩ := bind_lift_ok run
  cases next with
  | none =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    rw [← Result.ok_injective finish]
    exact .noReads (fun _ => ready) same.symm
  | some _ =>
    obtain ⟨idx, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨result, en₁⟩, mid, step, run⟩ := bind_call_ok run
    have post : CancelMemberPost (cancelExit (resultFailed result) en₁) q mid :=
      (ih Engine.project.index (en, value, constant, idx) q (result, en₁) mid step).2 legal ready
    cases result with
    | Err _ =>
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
      exact cancel_error_sum_tail finish same post
    | Ok _ =>
      obtain ⟨_, cut⟩ := consumed _ _ _ _ _ step
      refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
      obtain ⟨args₁, _, run⟩ := bind_lift_ok run
      have call := MBody.evalWith_call_ok (callCore := calls) (j := Engine.structure_eta_loop.index)
        (x := (range₁, en₁, constant, value, args₁)) run
      exact (ih Engine.structure_eta_loop.index (range₁, en₁, constant, value, args₁) mid out rest call).2
        (allReplies_suffix (cut ▸ legal)) (post.1 rfl)

private theorem l014_cancel_apply_spine_step (own : Option InputId) (x : In Engine.apply_spine.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.apply_spine.index x) (members Engine.apply_spine.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.apply_spine.index = Engine.apply_spine.member from
    member_eq% Engine.apply_spine.index] at run
  unfold Engine.apply_spine.member at run
  rcases x with ⟨en, value, spine⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  by_cases empty : spine = 0#u32
  · replace run := (evalWith_dite_pos empty).symm.trans run
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    exact .noReads (fun _ => ready) same.symm
  · replace run := (evalWith_dite_neg empty).symm.trans run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨args, _, run⟩ := bind_lift_ok run
    have call := MBody.evalWith_call_ok (callCore := calls) (j := Engine.apply_many.index)
      (x := (en, value, args)) run
    exact (ih Engine.apply_many.index (en, value, args) q out rest call).2 legal ready

private theorem infer_after_extend_cancel_step (own : Option InputId) (en : nbe.Engine)
    (env₁ : nbe.EnvId) (arg : nbe.V) (expr : U32) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => (∃ used, q = used ++ rest) ∧
        (AllReplies (LegalReply pureClosures own) q → en.aborted = false →
          CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest))
      ((MBody.lift (en.extend env₁ arg)).bind fun extended =>
        MBody.call Engine.infer.index (extended.2, true, extended.1, expr)) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun j y start value finish call => (ih j y start value finish call).1) _ _ run, ?_⟩
  intro legal ready
  obtain ⟨⟨env₂, extended⟩, extend, run⟩ := bind_lift_ok run
  have mode := Rec.nbe.Engine.extend.rec_mode en.native en.wanted en.aborted en.probe
    en env₁ arg (env₂, extended) ⟨rfl, rfl, rfl, rfl⟩ extend
  have call := MBody.evalWith_call_ok (callCore := calls) (j := Engine.infer.index)
    (x := (extended, true, env₂, expr)) run
  exact (ih Engine.infer.index (extended, true, env₂, expr) q out rest call).2 legal
    (mode.2.2.2.1.trans ready)

private theorem l014_cancel_infer_compound_check_closure_step (own : Option InputId) (x : In Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index x) (members Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index x) := by
  rw [show members Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index = Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.member from
    member_eq% Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index]
  rcases x with ⟨⟨env₁, expr⟩, en, arg⟩
  exact infer_after_extend_cancel_step own en env₁ arg expr

-- An instantiate error returns immediately. Success consumes only false polls
-- before the continuation receives the instantiated value.
local macro "cancel_after_instantiate " input:ident " via " callee:ident : tactic =>
  `(tactic| (
    intro calls ih q out rest run
    have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
    refine ⟨member_prefix consumed _ _ run, ?_⟩
    intro legal ready
    rcases ($input) with ⟨capture, en, value⟩
    change en.aborted = false at ready
    change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
    obtain ⟨⟨result, next⟩, mid, step, run⟩ := bind_call_ok run
    have post : CancelMemberPost (cancelExit (resultFailed result) next) q mid :=
      (ih Engine.instantiate.index (en, capture, value) q (result, next) mid step).2 legal ready
    cases result with
    | Err _ =>
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
      subst mid
      cases Result.ok_injective finish
      exact post
    | Ok ty =>
      obtain ⟨_, cut⟩ := consumed _ _ _ _ _ step
      have call := MBody.evalWith_call_ok (callCore := calls) (j := $callee)
        (x := (next, ty)) run
      have tail := ih $callee (next, ty) mid out rest call
      exact cancel_compose_after_false cut (post.false_of_success cut rfl) tail.1
        (tail.2 (allReplies_suffix (cut ▸ legal)) (post.1 rfl))))

private theorem l014_cancel_fields_are_proofs_closure_step (own : Option InputId)
    (x : In Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index x)
      (members Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index x) := by
  rw [show members Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index =
      Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.member from
    member_eq% Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index]
  unfold Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.member
  cancel_after_instantiate x via Engine.fields_are_proofs.index

private theorem l014_cancel_type_level_body_step (own : Option InputId)
    (x : In Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index x)
      (members Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index x) := by
  rw [show members Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index =
      Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.member from
    member_eq% Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index]
  unfold Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.member
  cancel_after_instantiate x via Engine.type_level.index

private theorem l014_cancel_is_prop_type_body_step (own : Option InputId)
    (x : In Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index x)
      (members Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index x) := by
  rw [show members Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index =
      Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.member from
    member_eq% Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index]
  unfold Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.member
  cancel_after_instantiate x via Engine.is_prop_type.index

private theorem l014_cancel_checked_type_body_step (own : Option InputId)
    (x : In Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index x)
      (members Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index x) := by
  rw [show members Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index =
      Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.member from
    member_eq% Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index]
  rcases x with ⟨⟨env₁, expr⟩, en, arg⟩
  exact infer_after_extend_cancel_step own en env₁ arg expr

private theorem l014_cancel_checked_type_sort_domain_closure_step (own : Option InputId) (x : In Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index x) (members Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index = Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.member from
    member_eq% Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index] at run
  unfold Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.member at run
  rcases x with ⟨capture, en, arg⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  obtain ⟨⟨env₁, extended⟩, extend, run⟩ := bind_lift_ok run
  have mode := Rec.nbe.Engine.extend.rec_mode en.native en.wanted en.aborted en.probe
    en capture.1 arg (env₁, extended) ⟨rfl, rfl, rfl, rfl⟩ extend
  obtain ⟨⟨result, next⟩, mid, step, run⟩ := bind_call_ok run
  have post : CancelMemberPost (cancelExit (resultFailed result) next) q mid :=
    (ih Engine.infer.index (extended, true, env₁, capture.2) q (result, next) mid step).2
      legal (mode.2.2.2.1.trans ready)
  cases result with
  | Err _ =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    subst mid
    cases Result.ok_injective finish
    exact post
  | Ok ty =>
    obtain ⟨_, cut⟩ := consumed _ _ _ _ _ step
    have call := MBody.evalWith_call_ok (callCore := calls) (j := Engine.source_sort_level.index)
      (x := (next, ty, env₁, capture.2)) run
    have tail := ih Engine.source_sort_level.index (next, ty, env₁, capture.2) mid out rest call
    exact cancel_compose_after_false cut (post.false_of_success cut rfl) tail.1
      (tail.2 (allReplies_suffix (cut ▸ legal)) (post.1 rfl))

private theorem l014_cancel_infer_compound_domain_closure_step (own : Option InputId) (x : In Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index x) (members Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index x) := by
  rw [show members Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index = Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.member from
    member_eq% Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index]
  rcases x with ⟨⟨env₁, expr⟩, en, arg⟩
  exact infer_after_extend_cancel_step own en env₁ arg expr

private theorem l014_cancel_infer_compound_sort_closure_step (own : Option InputId) (x : In Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index x) (members Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index = Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.member from
    member_eq% Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index] at run
  unfold Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.member at run
  rcases x with ⟨capture, en, arg⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  obtain ⟨⟨env₁, extended⟩, extend, run⟩ := bind_lift_ok run
  have mode := Rec.nbe.Engine.extend.rec_mode en.native en.wanted en.aborted en.probe
    en capture.1 arg (env₁, extended) ⟨rfl, rfl, rfl, rfl⟩ extend
  obtain ⟨⟨result, next⟩, mid, step, run⟩ := bind_call_ok run
  have post : CancelMemberPost (cancelExit (resultFailed result) next) q mid :=
    (ih Engine.infer.index (extended, capture.2.1, env₁, capture.2.2) q (result, next) mid step).2
      legal (mode.2.2.2.1.trans ready)
  cases result with
  | Err _ =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    subst mid
    cases Result.ok_injective finish
    exact post
  | Ok ty =>
    obtain ⟨_, cut⟩ := consumed _ _ _ _ _ step
    have call := MBody.evalWith_call_ok (callCore := calls) (j := Engine.source_sort_level.index)
      (x := (next, ty, env₁, capture.2.2)) run
    have tail := ih Engine.source_sort_level.index (next, ty, env₁, capture.2.2) mid out rest call
    exact cancel_compose_after_false cut (post.false_of_success cut rfl) tail.1
      (tail.2 (allReplies_suffix (cut ▸ legal)) (post.1 rfl))

private theorem l014_cancel_telescope_signature_closure_step (own : Option InputId) (x : In Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.index x) (members Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.index = Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.member from
    member_eq% Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.index] at run
  unfold Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.member at run
  rcases x with ⟨capture, en, arg⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  obtain ⟨⟨result, next⟩, mid, step, run⟩ := bind_call_ok run
  have post : CancelMemberPost (cancelExit (resultFailed result) next) q mid :=
    (ih Engine.instantiate.index (en, capture.1, arg) q (result, next) mid step).2 legal ready
  cases result with
  | Err _ =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    subst mid
    cases Result.ok_injective finish
    exact post
  | Ok ty =>
    obtain ⟨_, cut⟩ := consumed _ _ _ _ _ step
    obtain ⟨depth, _, run⟩ := bind_lift_ok run
    have call := MBody.evalWith_call_ok (callCore := calls) (j := Engine.telescope_signature.index)
      (x := (next, ty, depth)) run
    have tail := ih Engine.telescope_signature.index (next, ty, depth) mid out rest call
    exact cancel_compose_after_false cut (post.false_of_success cut rfl) tail.1
      (tail.2 (allReplies_suffix (cut ▸ legal)) (post.1 rfl))

-- Compare the two members through their live engine and result, so the kernel
-- reduces each projection separately instead of comparing two dependent tables.
local macro "forward_cancel " engine:term " via " callee:ident args:term : tactic =>
  `(tactic| (
    intro calls ih q out rest run
    have child := ih $callee $args q out rest (MBody.evalWith_call_ok run)
    refine ⟨child.1, ?_⟩
    intro legal ready
    change ($engine).aborted = false at ready
    change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
    exact child.2 legal ready))

private theorem l014_cancel_scoped_eval_closure_step (own : Option InputId)
    (x : In reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index x)
      (members reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index x) := by
  rw [show members reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index =
      reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.member from
    member_eq% reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index]
  forward_cancel x.2 via Engine.eval_compound.index (x.2, x.1.1, x.1.2)

private theorem l014_cancel_eval_memo_keyed_closure_step (own : Option InputId)
    (x : In Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x)
      (members Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x) := by
  rw [show members Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index =
      Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member from
    member_eq% Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index]
  forward_cancel x.2 via Engine.eval_compound.index (x.2, x.1.1, x.1.2)

private theorem l014_cancel_eval_memo_closure_step (own : Option InputId)
    (x : In Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x)
      (members Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x) := by
  rw [show members Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index =
      Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member from
    member_eq% Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index]
  forward_cancel x.2 via Engine.eval_compound.index (x.2, x.1.1, x.1.2)

private theorem l014_cancel_eval_memo_closure_1_step (own : Option InputId)
    (x : In Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x)
      (members Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x) := by
  rw [show members Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index =
      Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member from
    member_eq% Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index]
  forward_cancel x.2 via Engine.eval_compound.index (x.2, x.1.1, x.1.2)

private theorem l014_cancel_value_type_closure_step (own : Option InputId)
    (x : In Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x)
      (members Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x) := by
  rw [show members Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index =
      Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member from
    member_eq% Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index]
  forward_cancel x.2 via Engine.spine_type.index (x.2, x.1.1, x.1.2, false)

private theorem l014_cancel_infer_closure_step (own : Option InputId)
    (x : In Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index x)
      (members Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index x) := by
  rw [show members Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index =
      Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.member from
    member_eq% Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index]
  forward_cancel x.2 via Engine.infer_compound.index (x.2, true, x.1.1, x.1.2.1, x.1.2.2)

private theorem l014_cancel_infer_closure_1_step (own : Option InputId)
    (x : In Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index x)
      (members Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index x) := by
  rw [show members Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index =
      Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.member from
    member_eq% Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index]
  forward_cancel x.2 via Engine.infer_compound.index (x.2, x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2)

private theorem l014_cancel_infer_closure_2_step (own : Option InputId)
    (x : In Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index x)
      (members Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index x) := by
  rw [show members Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index =
      Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.member from
    member_eq% Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index]
  forward_cancel x.2 via Engine.infer_compound.index (x.2, x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2)

private theorem l014_cancel_conv_closure_step (own : Option InputId)
    (x : In Engine.conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail.call_once.index x)
      (members Engine.conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail.call_once.index x) := by
  rw [show members Engine.conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail.call_once.index =
      Engine.conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail.call_once.member from
    member_eq% Engine.conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail.call_once.index]
  forward_cancel x.2 via Engine.conv_step.index (x.2, x.1.1, x.1.2)

private theorem l014_cancel_whnf_walk_step (own : Option InputId) (x : In Engine.whnf_walk.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.whnf_walk.index x)
      (members Engine.whnf_walk.index x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i y q w mid call => (ih i y q w mid call).1) _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.whnf_walk.index = Engine.whnf_walk.member from
    member_eq% Engine.whnf_walk.index] at run
  rcases x with ⟨en, v⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  unfold Engine.whnf_walk.member at run
  obtain ⟨trail, _, run⟩ := bind_lift_ok run
  obtain ⟨s, mid, step, run⟩ := bind_call_ok run
  have first := ih Engine.whnf_walk_loop0.index (en, v, v, trail, en.env, en.context) q s mid step
  have post := first.2 legal ready
  obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
  cases s with
  | inr pair =>
    cases Result.ok_injective finish
    exact post
  | inl state =>
    rcases state with ⟨next, cur, saved, count⟩
    change CancelMemberPost (cancelExit false next) q rest at post
    obtain ⟨iter, _, finish⟩ := bind_eq_ok finish
    obtain ⟨⟨final, val⟩, replay, finish⟩ := bind_eq_ok finish
    cases Result.ok_injective finish
    have mode := Rec.nbe.Engine.whnf_walk_loop1.rec_mode next.native next.wanted next.aborted
      next.probe iter next cur (final, val) ⟨rfl, rfl, rfl, rfl⟩ replay
    refine ⟨fun _ => mode.1.2.2.1.trans (post.1 rfl), ?_⟩
    intro used cut polled
    exact False.elim ((allFalsePolls_iff_not_hasTruePoll _).mp (post.false_of_success cut rfl) polled)

-- Both fixed-size argument buffers evaluate a suffix right-to-left. Only
-- a successful evaluation can continue to the next slot.
local macro "cancel_eval_array " input:ident " via " callee:ident : tactic =>
  `(tactic| (
    rcases ($input) with ⟨en, env₁, args, declName, levels, cls, i, buf, k⟩
    intro calls ih q out rest run
    refine ⟨member_prefix (fun i y q w mid call => (ih i y q w mid call).1) _ _ run, ?_⟩
    intro legal ready
    change en.aborted = false at ready
    change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
    by_cases more : i > 0#usize
    · replace run := (evalWith_dite_pos more).symm.trans run
      obtain ⟨j, _, run⟩ := bind_lift_ok run
      obtain ⟨expr, _, run⟩ := bind_lift_ok run
      obtain ⟨⟨res, next⟩, mid, step, run⟩ := bind_call_ok run
      have first := ih Engine.eval.index (en, env₁, expr) q (res, next) mid step
      have post : CancelMemberPost (cancelExit (resultFailed res) next) q mid := first.2 legal ready
      cases res with
      | Err _ =>
        obtain ⟨finish, cursor⟩ := MBody.evalWith_lift_ok run
        subst mid
        cases Result.ok_injective finish
        exact post
      | Ok val =>
        obtain ⟨_, cut⟩ := first.1
        obtain ⟨buf', _, run⟩ := bind_lift_ok run
        obtain ⟨k', _, run⟩ := bind_lift_ok run
        have tail := ih $callee (next, env₁, args, declName, levels, cls, j, buf', k')
          mid out rest (MBody.evalWith_call_ok run)
        exact cancel_compose_after_false cut (post.false_of_success cut rfl) tail.1
          (tail.2 (allReplies_suffix (cut ▸ legal)) (post.1 rfl))
    · obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg more).symm.trans run)
      obtain ⟨slice, _, finish⟩ := bind_eq_ok finish
      obtain ⟨⟨v, next⟩, applyHead, finish⟩ := bind_eq_ok finish
      cases Result.ok_injective finish
      have mode := Rec.nbe.Engine.neutral_apply_head.rec_mode en.native en.wanted en.aborted en.probe
        en (.Const declName levels cls) slice (v, next) ⟨rfl, rfl, rfl, rfl⟩ applyHead
      exact CancelMemberPost.noReads (fun _ => mode.2.2.2.1.trans ready) same.symm))

private theorem l014_cancel_eval_app_loop2_step (own : Option InputId) (x : In Engine.eval_app_loop2.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_app_loop2.index x)
      (members Engine.eval_app_loop2.index x) := by
  rw [show members Engine.eval_app_loop2.index = Engine.eval_app_loop2.member from
    member_eq% Engine.eval_app_loop2.index]
  unfold Engine.eval_app_loop2.member
  cancel_eval_array x via Engine.eval_app_loop2.index

private theorem l014_cancel_eval_app_loop3_step (own : Option InputId) (x : In Engine.eval_app_loop3.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_app_loop3.index x)
      (members Engine.eval_app_loop3.index x) := by
  rw [show members Engine.eval_app_loop3.index = Engine.eval_app_loop3.member from
    member_eq% Engine.eval_app_loop3.index]
  unfold Engine.eval_app_loop3.member
  cancel_eval_array x via Engine.eval_app_loop3.index

private theorem l014_cancel_eval_app_loop4_step (own : Option InputId) (x : In Engine.eval_app_loop4.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_app_loop4.index x)
      (members Engine.eval_app_loop4.index x) := by
  rw [show members Engine.eval_app_loop4.index = Engine.eval_app_loop4.member from
    member_eq% Engine.eval_app_loop4.index]
  unfold Engine.eval_app_loop4.member
  rcases x with ⟨en, env₁, args, declName, levels, cls, i, buf⟩
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i y q w mid call => (ih i y q w mid call).1) _ _ run, ?_⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  by_cases more : i > 0#usize
  · replace run := (evalWith_dite_pos more).symm.trans run
    obtain ⟨j, _, run⟩ := bind_lift_ok run
    obtain ⟨expr, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨res, next⟩, mid, step, run⟩ := bind_call_ok run
    have first := ih Engine.eval.index (en, env₁, expr) q (res, next) mid step
    have post : CancelMemberPost (cancelExit (resultFailed res) next) q mid := first.2 legal ready
    cases res with
    | Err _ =>
      obtain ⟨finish, cursor⟩ := MBody.evalWith_lift_ok run
      subst mid
      cases Result.ok_injective finish
      exact post
    | Ok val =>
      obtain ⟨_, cut⟩ := first.1
      obtain ⟨buf', _, run⟩ := bind_lift_ok run
      have tail := ih Engine.eval_app_loop4.index (next, env₁, args, declName, levels, cls, j, buf')
        mid out rest (MBody.evalWith_call_ok run)
      exact cancel_compose_after_false cut (post.false_of_success cut rfl) tail.1
        (tail.2 (allReplies_suffix (cut ▸ legal)) (post.1 rfl))
  · obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg more).symm.trans run)
    obtain ⟨⟨v, next⟩, applyHead, finish⟩ := bind_eq_ok finish
    cases Result.ok_injective finish
    have mode := Rec.nbe.Engine.neutral_apply_head.rec_mode en.native en.wanted en.aborted en.probe
      en (.Const declName levels cls) buf.deref (v, next) ⟨rfl, rfl, rfl, rfl⟩ applyHead
    exact CancelMemberPost.noReads (fun _ => mode.2.2.2.1.trans ready) same.symm

private theorem l014_cancel_checked_type_sort_body_step (own : Option InputId)
    (x : In Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index x)
      (members Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index = Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.member from
    member_eq% Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index] at run
  rcases x with ⟨capture, en, value⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  unfold Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.member at run
  obtain ⟨⟨result, next⟩, mid, step, run⟩ := bind_call_ok run
  have post : CancelMemberPost (cancelExit (resultFailed result) next) q mid :=
    (ih Engine.instantiate.index (en, capture, value) q (result, next) mid step).2 legal ready
  cases result with
  | Err _ =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    subst mid
    cases Result.ok_injective finish
    exact post
  | Ok ty =>
    obtain ⟨pre, cut⟩ := consumed _ _ _ _ _ step
    refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
    obtain ⟨⟨result₂, next₂⟩, mid₂, step₂, run⟩ := bind_call_ok run
    have post₂ : CancelMemberPost (cancelExit (resultFailed result₂) next₂) mid mid₂ :=
      (ih Engine.checked_type.index (next, ty) mid (result₂, next₂) mid₂ step₂).2
        (allReplies_suffix (cut ▸ legal)) (post.1 rfl)
    cases result₂ with
    | Err _ =>
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
      subst mid₂
      cases Result.ok_injective finish
      exact post₂
    | Ok lvl =>
      obtain ⟨pre₂, cut₂⟩ := consumed _ _ _ _ _ step₂
      have tail := ih Engine.value_sort_level.index (next₂, lvl, ty) mid₂ out rest
        (MBody.evalWith_call_ok run)
      exact cancel_compose_after_false cut₂ (post₂.false_of_success cut₂ rfl) tail.1
        (tail.2 (allReplies_suffix (cut₂ ▸ allReplies_suffix (cut ▸ legal))) (post₂.1 rfl))

private theorem l014_cancel_head_type_step (own : Option InputId)
    (x : In Engine.head_type.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.head_type.index x)
      (members Engine.head_type.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.head_type.index = Engine.head_type.member from
    member_eq% Engine.head_type.index] at run
  rcases x with ⟨en, head⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  unfold Engine.head_type.member at run
  cases head with
  | Var _ _ =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    exact .noReads (fun _ => ready) same.symm
  | Local _ =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    obtain ⟨i, _, finish⟩ := bind_eq_ok finish
    obtain ⟨li, _, finish⟩ := bind_eq_ok finish
    cases Result.ok_injective finish
    exact .noReads (fun _ => ready) same.symm
  | Proj family field value =>
    obtain ⟨⟨result, next⟩, mid, step, run⟩ := bind_call_ok run
    have post : CancelMemberPost (cancelExit (resultFailed result) next) q mid :=
      (ih Engine.value_type.index (en, value) q (result, next) mid step).2 legal ready
    cases result with
    | Err _ =>
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
      subst mid
      cases Result.ok_injective finish
      exact post
    | Ok ty =>
      obtain ⟨pre, cut⟩ := consumed _ _ _ _ _ step
      have tail := ih Engine.projection_type.index (next, value, ty, family, field, false) mid out rest
        (MBody.evalWith_call_ok run)
      exact cancel_compose_after_false cut (post.false_of_success cut rfl) tail.1
        (tail.2 (allReplies_suffix (cut ▸ legal)) (post.1 rfl))
  | Const constant levels _ =>
    exact (ih Engine.const_type.index (en, constant, levels) q out rest (MBody.evalWith_call_ok run)).2 legal ready

private theorem l014_cancel_unfold_body_step (own : Option InputId)
    (x : In Engine.unfold_body.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.unfold_body.index x)
      (members Engine.unfold_body.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.unfold_body.index = Engine.unfold_body.member from
    member_eq% Engine.unfold_body.index] at run
  rcases x with ⟨en, constant, levels, spine⟩
  rcases out with ⟨res, en'⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed res) en') q rest
  unfold Engine.unfold_body.member at run
  obtain ⟨⟨result, next⟩, mid, step, run⟩ := bind_call_ok run
  have post : CancelMemberPost (cancelExit (resultFailed result) next) q mid :=
    (ih Engine.definition.index (en, constant, levels) q (result, next) mid step).2 legal ready
  cases result with
  | Err _ =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    subst mid
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    exact post
  | Ok value =>
    cases value with
    | none =>
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
      subst mid
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      exact post
    | some val =>
      obtain ⟨pre, cut⟩ := consumed _ _ _ _ _ step
      refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
      obtain ⟨⟨result₂, next₂⟩, mid₂, step₂, run⟩ := bind_call_ok run
      have post₂ : CancelMemberPost (cancelExit (resultFailed result₂) next₂) mid mid₂ :=
        (ih Engine.apply_spine.index (next, val, spine) mid (result₂, next₂) mid₂ step₂).2
          (allReplies_suffix (cut ▸ legal)) (post.1 rfl)
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
      subst mid₂
      simp only [Aeneas.Std.uncurry_apply_pair] at finish
      obtain ⟨mapped, mapRun, finish⟩ := bind_eq_ok finish
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      unfold core.result.Result.map at mapRun
      cases result₂ with
      | Err e =>
        cases Result.ok_injective mapRun
        exact post₂
      | Ok v =>
        obtain ⟨_, _, mapRun⟩ := bind_eq_ok mapRun
        cases Result.ok_injective mapRun
        exact post₂

private theorem l014_cancel_member_steps (own : Option InputId) (i : Fin 147) (x : In i) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own i x) (members i x) := by
  by_cases member : i = Engine.sort_level.index
  · subst i
    exact l014_cancel_sort_step own x
  by_cases member : i = Engine.source_sort_level.index
  · subst i
    exact l014_cancel_source_sort_level_step own x
  by_cases member : i = Engine.value_sort_level.index
  · subst i
    exact l014_cancel_value_sort_level_step own x
  by_cases member : i = Engine.signature.index
  · subst i
    exact l014_cancel_signature_step own x
  by_cases member : i = Engine.ty_value.index
  · subst i
    exact l014_cancel_ty_value_step own x
  by_cases member : i = Engine.lam_domain.index
  · subst i
    exact l014_cancel_lam_domain_step own x
  by_cases member : i = Engine.probe_spines_loop.index
  · subst i
    exact l014_cancel_probe_spines_loop_step own x
  by_cases member : i = Engine.probe_spines.index
  · subst i
    exact l014_cancel_probe_spines_step own x
  by_cases member : i = Engine.conv.index
  · subst i
    exact l014_cancel_conv_step own x
  by_cases member : i = Engine.conv_lambdas.index
  · subst i
    exact l014_cancel_conv_lambdas_step own x
  by_cases member : i = Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index
  · subst i
    exact l014_cancel_conv_lambdas_writeback_step own x
  by_cases member : i = Engine.conv_pis.index
  · subst i
    exact l014_cancel_conv_pis_step own x
  by_cases member : i = Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index
  · subst i
    exact l014_cancel_conv_pis_writeback_step own x
  by_cases member : i = Engine.apply_many.index
  · subst i
    exact l014_cancel_apply_many_step own x
  by_cases member : i = Engine.eval.index
  · subst i
    exact l014_cancel_eval_step own x
  by_cases member : i = Engine.eval_compound.index
  · subst i
    exact l014_cancel_eval_compound_step own x
  by_cases member : i = Engine.body_type.index
  · subst i
    exact l014_cancel_body_type_step own x
  by_cases member : i = Engine.major_premise.index
  · subst i
    exact l014_cancel_major_premise_step own x
  by_cases member : i = Engine.structure_eta_loop.index
  · subst i
    exact l014_cancel_structure_eta_loop_step own x
  by_cases member : i = Engine.apply_spine.index
  · subst i
    exact l014_cancel_apply_spine_step own x
  by_cases member : i = Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index
  · subst i
    exact l014_cancel_infer_compound_check_closure_step own x
  by_cases member : i = Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index
  · subst i
    exact l014_cancel_fields_are_proofs_closure_step own x
  by_cases member : i = Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index
  · subst i
    exact l014_cancel_checked_type_sort_domain_closure_step own x
  by_cases member : i = Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index
  · subst i
    exact l014_cancel_infer_compound_domain_closure_step own x
  by_cases member : i = Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index
  · subst i
    exact l014_cancel_infer_compound_sort_closure_step own x
  by_cases member : i = Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.index
  · subst i
    exact l014_cancel_telescope_signature_closure_step own x
  by_cases member : i = Engine.eval_under_args.index
  · subst i
    exact l014_cancel_eval_under_args_step own x
  by_cases member : i = Engine.conv_types.index
  · subst i
    exact l014_cancel_conv_types_step own x
  by_cases member : i = Engine.eval_let_loop.index
  · subst i
    exact l014_cancel_eval_let_loop_step own x
  by_cases member : i = Engine.eval_let.index
  · subst i
    exact l014_cancel_eval_let_step own x
  by_cases member : i = Engine.eval_lam_args.index
  · subst i
    exact l014_cancel_eval_lam_args_step own x
  by_cases member : i = Engine.increment_operand.index
  · subst i
    exact l014_cancel_increment_operand_step own x
  by_cases member : i = Engine.unfold.index
  · subst i
    exact l014_cancel_unfold_step own x
  by_cases member : i = Engine.native_operands.index
  · subst i
    exact l014_cancel_native_operands_step own x
  by_cases member : i = Engine.as_nat.index
  · subst i
    exact l014_cancel_as_nat_step own x
  by_cases member : i = Engine.pi_domain.index
  · subst i
    exact l014_cancel_pi_domain_step own x
  by_cases member : i = Engine.nat_from_whnf.index
  · subst i
    exact l014_cancel_nat_from_whnf_step own x
  by_cases member : i = Engine.ty_pi.index
  · subst i
    exact l014_cancel_ty_pi_step own x
  by_cases member : i = Engine.type_level.index
  · subst i
    exact l014_cancel_type_level_step own x
  by_cases member : i = reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index
  · subst i
    exact l014_cancel_scoped_eval_closure_step own x
  by_cases member : i = Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index
  · subst i
    exact l014_cancel_eval_memo_keyed_closure_step own x
  by_cases member : i = Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index
  · subst i
    exact l014_cancel_eval_memo_closure_step own x
  by_cases member : i = Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index
  · subst i
    exact l014_cancel_eval_memo_closure_1_step own x
  by_cases member : i = Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index
  · subst i
    exact l014_cancel_value_type_closure_step own x
  by_cases member : i = Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index
  · subst i
    exact l014_cancel_infer_closure_step own x
  by_cases member : i = Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index
  · subst i
    exact l014_cancel_infer_closure_1_step own x
  by_cases member : i = Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index
  · subst i
    exact l014_cancel_infer_closure_2_step own x
  by_cases member : i = Engine.conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail.call_once.index
  · subst i
    exact l014_cancel_conv_closure_step own x
  by_cases member : i = Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index
  · subst i
    exact l014_cancel_type_level_body_step own x
  by_cases member : i = Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index
  · subst i
    exact l014_cancel_is_prop_type_body_step own x
  by_cases member : i = Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index
  · subst i
    exact l014_cancel_checked_type_body_step own x
  by_cases member : i = Engine.whnf_walk.index
  · subst i
    exact l014_cancel_whnf_walk_step own x
  by_cases member : i = Engine.eval_app_loop2.index
  · subst i
    exact l014_cancel_eval_app_loop2_step own x
  by_cases member : i = Engine.eval_app_loop3.index
  · subst i
    exact l014_cancel_eval_app_loop3_step own x
  by_cases member : i = Engine.eval_app_loop4.index
  · subst i
    exact l014_cancel_eval_app_loop4_step own x
  by_cases member : i = Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index
  · subst i
    exact l014_cancel_checked_type_sort_body_step own x
  by_cases member : i = Engine.head_type.index
  · subst i
    exact l014_cancel_head_type_step own x
  by_cases member : i = Engine.unfold_body.index
  · subst i
    exact l014_cancel_unfold_body_step own x
  sorry

private theorem l014_cancel_run {own : Option InputId} (i : Fin 147) (x : In i)
    {q rest : Cursor pureSignature} {out : Out i}
    (legal : AllReplies (LegalReply pureClosures own) q) (ready : cancelInputAborted i x = false)
    (run : (Body.mutual members i x).eval (Body.mutual members i x).entry q = .ok (out, rest)) :
    CancelMemberPost (cancelMemberExit i out) q rest :=
  (Body.mutual_spec (spec := L014CancelSpec own) members (l014_cancel_member_steps own)
    i x q out rest run).2 legal ready

private theorem infer_cancel_post {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {check₁ : Bool} {env₁ : nbe.EnvId} {e : U32}
    {res : core.result.Result nbe.V nbe.Fail} (ready : en.aborted = false)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.infer en check₁ env₁ e).eval
      (Twin.Body.Kernel.nbe.Engine.infer en check₁ env₁ e).entry q = .ok ((res, en'), rest)) :
    CancelMemberPost (cancelExit (resultFailed res) en') q rest := by
  rw [Twin.Body.Kernel.nbe.Engine.infer.eq_body] at run
  exact l014_cancel_run Engine.infer.index (en, check₁, env₁, e) legal ready run

private theorem sort_cancel_post {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V}
    {res : core.result.Result U32 nbe.Fail} (ready : en.aborted = false)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.sort_level en v).eval
      (Twin.Body.Kernel.nbe.Engine.sort_level en v).entry q = .ok ((res, en'), rest)) :
    CancelMemberPost (cancelExit (resultFailed res) en') q rest := by
  rw [Twin.Body.Kernel.nbe.Engine.sort_level.eq_body] at run
  exact l014_cancel_run Engine.sort_level.index (en, v) legal ready run

/-- The control postcondition for an inference run from a non-aborted engine.
This carries the plain cancellation error through the evaluator before verdict extraction. -/
theorem engine_infer_cancel_control :
  ∀ {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {check₁ : Bool} {env₁ : nbe.EnvId} {e : U32}
    {res : core.result.Result nbe.V nbe.Fail},
    en.aborted = false →
    AllReplies (LegalReply pureClosures own) q →
    (Twin.Body.Kernel.nbe.Engine.infer en check₁ env₁ e).eval
      (Twin.Body.Kernel.nbe.Engine.infer en check₁ env₁ e).entry q = .ok ((res, en'), rest) →
    ∀ used, q = used ++ rest → HasTruePoll used →
      TerminalTruePoll used ∧ res = .Err () ∧ EngineCancelled en' := by
  intro own q rest en en' check₁ env₁ e res ready legal run used cut polled
  obtain ⟨terminal, refused, ready', reached, d, _, failed⟩ :=
    (infer_cancel_post ready legal run).2 used cut polled
  cases res with
  | Ok _ => cases refused
  | Err err =>
    cases err
    exact ⟨terminal, rfl, ready', reached, d, failed⟩

private theorem infer_term_after_cancel
    {own : Option InputId} {check₁ : Bool} {e : U32}
    {en stopped en' : nbe.Engine} {r : core.result.Result nbe.V nbe.Fail}
    {res : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    {q mid rest used : Cursor pureSignature}
    (notAborted : en.aborted = false)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (infer : (Twin.Body.Kernel.nbe.Engine.infer en check₁ nbe.ROOT e).eval
      (Twin.Body.Kernel.nbe.Engine.infer en check₁ nbe.ROOT e).entry q = .ok ((r, stopped), mid))
    (verdict : (Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L021_1 stopped r).eval
      (Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L021_1 stopped r).entry mid = .ok ((res, en'), rest))
    (consumed : q = used ++ mid) (truePoll : HasTruePoll used) :
    ∃ tail, mid = tail ++ rest ∧ TerminalTruePoll (used ++ tail) ∧
      (∃ err, res = .Err err) ∧ en' = { stopped with failure := none } ∧ EngineCancelled stopped := by
  obtain ⟨cut, rfl, cancelled⟩ :=
    engine_infer_cancel_control notAborted legal infer used consumed truePoll
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L021_1.eq_body]
    at verdict
  obtain ⟨_, failure⟩ := cancelled.2.2
  obtain ⟨⟨tail, tailCut, noPoll⟩, refusal⟩ := verdict_plain_failure_no_poll failure verdict
  exact ⟨tail, tailCut, cut.append_no_poll noPoll, refusal.1, refusal.2, cancelled⟩

/-- If the generated evaluator call is where the first true poll occurs, the
checker returns at the inference error without entering sort reduction. -/
private theorem checker_refusal_of_infer_cancelled
    {own : Option InputId} {q mid rest usedInfer used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {check₁ : Bool}
    {stopped : nbe.Engine} {r : core.result.Result nbe.V nbe.Fail}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (wf : EvalTransferWF ck.en) (ready : ck.en.aborted = false)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (infer : (Twin.Body.Kernel.nbe.Engine.infer ck.en check₁ nbe.ROOT e).eval
      (Twin.Body.Kernel.nbe.Engine.infer ck.en check₁ nbe.ROOT e).entry q =
        .ok ((r, stopped), mid))
    (inferCut : q = usedInfer ++ mid) (truePoll : HasTruePoll usedInfer)
    (run : (Twin.Body.Kernel.check.Checker.infer_sort ck e check₁).eval
      (Twin.Body.Kernel.check.Checker.infer_sort ck e check₁).entry q =
        .ok ((res, ck'), rest))
    (usedCut : q = used ++ rest) :
    TerminalTruePoll used ∧ (∃ err, res = .Err err) ∧ ck'.en.aborted = false ∧
      ck'.en.budget.reached = some .Cancelled ∧
      (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  rw [Twin.Body.Kernel.check.Checker.infer_sort.eq_body] at run
  obtain ⟨⟨inferred, en₁⟩, mid₁, termRun, run⟩ := body_bind_ok run
  rw [Twin.Body.Kernel.nbe.Engine.infer_term.eq_body] at termRun
  obtain ⟨⟨r₁, stopped₁⟩, mid₂, infer₁, verdict⟩ := body_bind_ok termRun
  obtain ⟨verdictEq, cursorEq⟩ := Prod.mk.inj (Result.ok_injective (infer₁.symm.trans infer))
  obtain ⟨rEq, engineEq⟩ := Prod.mk.inj verdictEq
  subst r₁
  subst stopped₁
  subst mid₂
  obtain ⟨tail, tailCut, terminal, ⟨err, rfl⟩, rfl, cancelled⟩ :=
    infer_term_after_cancel ready legal infer verdict inferCut truePoll
  obtain ⟨finish, same⟩ := body_lift_ok run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
  subst mid₁
  have usedEq : used = usedInfer ++ tail :=
    List.append_cancel_right (usedCut.symm.trans (by rw [inferCut, tailCut, List.append_assoc]))
  refine ⟨usedEq ▸ terminal, ⟨err, rfl⟩, cancelled.1, cancelled.2.1, ?_⟩
  intro recorded
  rw [Twin.Body.Kernel.nbe.Engine.infer.eq_body] at infer
  have post := (RecL014.l014_rec_uncond own ck.en.t ck.en.env ck.en.context
      (WF.EvalTransferWF.toStatic wf) Engine.infer.index
      (ck.en, check₁, nbe.ROOT, e) q (r, stopped) mid infer).2 legal
    ⟨⟨rfl, rfl, rfl, wf.storeLevelsWF, wf.storeLevelMapFlat⟩, trivial, trivial, trivial⟩
    true ⟨Rec.HasRecMode.ofRecordedModeOK recorded, trivial, trivial, trivial⟩
  exact Rec.HasRecMode.toRecordedModeOK post.2.2

private inductive VerdictFailureOrigin (own : Option InputId) :
    nbe.Engine → nbe.Engine → Cursor pureSignature → Prop
  | infer {en stopped : nbe.Engine} {check₁ : Bool} {e : U32}
      {q rest : Cursor pureSignature}
      (wf : EvalTransferWF en) (ready : en.aborted = false)
      (legal : AllReplies (LegalReply pureClosures own) q)
      (run : (Twin.Body.Kernel.nbe.Engine.infer en check₁ nbe.ROOT e).eval
        (Twin.Body.Kernel.nbe.Engine.infer en check₁ nbe.ROOT e).entry q =
          .ok ((.Err (), stopped), rest)) :
      VerdictFailureOrigin own en stopped rest
  | sort {en stopped : nbe.Engine} {v : nbe.V}
      {q rest : Cursor pureSignature}
      (wf : EvalTransferWF en) (ready : en.aborted = false)
      (legal : AllReplies (LegalReply pureClosures own) q)
      (run : (Twin.Body.Kernel.nbe.Engine.sort_level en v).eval
        (Twin.Body.Kernel.nbe.Engine.sort_level en v).entry q =
          .ok ((.Err (), stopped), rest)) :
      VerdictFailureOrigin own en stopped rest

/-- Diagnostic readback enters the pending snapshot captured by the failed evaluator subrun. -/
private theorem verdict_readback_cancel_control
    {α : Type} {own : Option InputId} {en stopped out : nbe.Engine}
    {q rest used : Cursor pureSignature}
    {res : core.result.Result α (error_ast.Error error.Diagnostic)}
    (origin : VerdictFailureOrigin own en stopped q)
    (run : (verdictFailureBody (α := α) stopped).eval
      (verdictFailureBody (α := α) stopped).entry q = .ok ((res, out), rest))
    (cut : q = used ++ rest) (polled : HasTruePoll used) :
    TerminalTruePoll used ∧ (∃ err, res = .Err err) ∧ out.aborted = false ∧
      out.budget.reached = some .Cancelled ∧ (RecordedModeOK en → RecordedModeOK out) := by
  sorry

private theorem infer_success_control
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {check₁ : Bool} {e : U32} {v : nbe.V}
    (wf : EvalTransferWF en) (ready : en.aborted = false)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.infer en check₁ nbe.ROOT e).eval
      (Twin.Body.Kernel.nbe.Engine.infer en check₁ nbe.ROOT e).entry q = .ok ((.Ok v, en'), rest)) :
    EvalTransferWF en' ∧ en'.aborted = false ∧ (RecordedModeOK en → RecordedModeOK en') := by
  have ready' := (infer_cancel_post ready legal run).1 rfl
  rw [Twin.Body.Kernel.nbe.Engine.infer.eq_body] at run
  have static := WF.EvalTransferWF.toStatic wf
  have input : L014InTEUC en.t en.env en.context Engine.infer.index (en, check₁, nbe.ROOT, e) :=
    ⟨⟨rfl, rfl, rfl, wf.storeLevelsWF, wf.storeLevelMapFlat⟩, trivial, trivial, trivial⟩
  have frame := (ArbL014.l014_teuc_uncond own en.t en.env en.context static
    Engine.infer.index (en, check₁, nbe.ROOT, e) q (.Ok v, en') rest run).2 legal input
  obtain ⟨terms, environment, _, levels, levelMap⟩ := frame.2
  refine ⟨{
    storeWF := terms.symm ▸ wf.storeWF
    termLevelsWF := terms.symm ▸ wf.termLevelsWF
    termLevelMapFlat := terms.symm ▸ wf.termLevelMapFlat
    hintHeadsFlat := terms.symm ▸ wf.hintHeadsFlat
    hintPrevFlat := terms.symm ▸ wf.hintPrevFlat
    namesWF := environment.symm ▸ wf.namesWF
    declsFlat := environment.symm ▸ wf.declsFlat
    nameMapFlat := environment.symm ▸ wf.nameMapFlat
    storeLevelsWF := levels
    storeLevelMapFlat := levelMap }, ready', ?_⟩
  intro recorded
  have post := (RecL014.l014_rec_uncond own en.t en.env en.context static
    Engine.infer.index (en, check₁, nbe.ROOT, e) q (.Ok v, en') rest run).2 legal input
      true ⟨Rec.HasRecMode.ofRecordedModeOK recorded, trivial, trivial, trivial⟩
  exact Rec.HasRecMode.toRecordedModeOK post.2.2

/-- The checker refusal control postcondition after diagnostic extraction.
The diagnostic may be replaced by the native-verdict error. -/
theorem checker_infer_sort_cancel_control :
  ∀ {own : Option InputId} {q rest : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {check₁ : Bool}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → ck.en.aborted = false →
    AllReplies (LegalReply pureClosures own) q →
    (Twin.Body.Kernel.check.Checker.infer_sort ck e check₁).eval
      (Twin.Body.Kernel.check.Checker.infer_sort ck e check₁).entry q = .ok ((res, ck'), rest) →
    ∀ used, q = used ++ rest → HasTruePoll used →
      TerminalTruePoll used ∧ (∃ err, res = .Err err) ∧ ck'.en.aborted = false ∧
        ck'.en.budget.reached = some .Cancelled ∧ (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  intro own q rest ck ck' e check₁ res wf ready legal run used cut polled
  have checkerRun := run
  rw [Twin.Body.Kernel.check.Checker.infer_sort.eq_body] at checkerRun
  obtain ⟨⟨result, inferred⟩, middle, inferTerm, finish⟩ := body_bind_ok checkerRun
  have inferTermRun := inferTerm
  rw [Twin.Body.Kernel.nbe.Engine.infer_term.eq_body] at inferTerm
  obtain ⟨⟨status, stopped⟩, afterInfer, infer, verdict⟩ := body_bind_ok inferTerm
  obtain ⟨usedVerdict, verdictCut⟩ := body_prefix _ _ verdict
  obtain ⟨usedFinish, finishCut⟩ := body_prefix _ _ finish
  have suffix : ∃ tail, afterInfer = tail ++ rest :=
    ⟨usedVerdict ++ usedFinish, by rw [verdictCut, finishCut, List.append_assoc]⟩
  obtain ⟨usedInfer, _, inferCut, _, split⟩ := split_consumed_true_poll (body_prefix _ _ infer) suffix
  rcases split used cut polled with inferPolled | ⟨inferFalse, laterPolled⟩
  · exact checker_refusal_of_infer_cancelled wf ready legal infer inferCut inferPolled run cut
  · cases result with
    | Ok value =>
      have success := infer_term_success_infer inferTermRun
      have same := (Prod.mk.inj (Result.ok_injective (infer.symm.trans success))).2
      have inferredCut : q = usedInfer ++ middle := same ▸ inferCut
      obtain ⟨inferWF, inferReady, inferRecorded⟩ := infer_success_control wf ready legal success
      obtain ⟨sortStatus, sorted, afterSort, usedSort, exportReplies,
        sort, sortCut, exportCut, sortPolled, _, usedEq⟩ :=
        checker_sort_poll_in_level_of_sort inferTermRun inferredCut inferFalse run cut polled
      have sortLegal := allReplies_suffix (inferredCut ▸ legal)
      have levelRun := sort
      rw [Twin.Body.Kernel.nbe.Engine.level_of_sort.eq_body] at sort
      obtain ⟨⟨reduced, stoppedSort⟩, middleSort, reduction, readback⟩ := body_bind_ok sort
      obtain ⟨beforeReadback, afterReduction⟩ := body_prefix _ _ readback
      obtain ⟨reducedReplies, verdictReplies, reducedCut, readbackCut, reducedSplit⟩ :=
        split_consumed_true_poll (body_prefix _ _ reduction) ⟨beforeReadback, afterReduction⟩
      rcases reducedSplit usedSort sortCut sortPolled with inReduction | ⟨reductionFalse, inReadback⟩
      · obtain ⟨terminal, refused, ready', reached, d, _, failed⟩ :=
          (sort_cancel_post inferReady sortLegal reduction).2 reducedReplies reducedCut inReduction
        cases reduced with
        | Ok _ => cases refused
        | Err _ =>
          exact checker_refusal_of_sort_cancelled wf legal inferTermRun inferredCut inferFalse
            reduction reducedCut terminal ⟨ready', reached, d, failed⟩ run cut
      · rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i1271201899.LeapRefinement.Host.Twin.Bodies.L021_1.eq_body]
          at readback
        cases reduced with
        | Ok level =>
          have same := (body_lift_ok readback).2
          have empty : verdictReplies = [] := List.append_cancel_right (readbackCut.symm.trans
            (show middleSort = [] ++ afterSort from same.symm))
          subst verdictReplies
          obtain ⟨_, _, _, mem⟩ := inReadback
          cases mem
        | Err _ =>
          obtain ⟨terminal, ⟨err, errEq⟩, ready', reached, recorded'⟩ :=
            verdict_readback_cancel_control (.sort inferWF inferReady sortLegal reduction)
              readback readbackCut inReadback
          subst sortStatus
          obtain ⟨⟨status, next⟩, mid, step, finish⟩ := body_bind_ok finish
          obtain ⟨outEq, tailEq⟩ := Prod.mk.inj (Result.ok_injective (step.symm.trans levelRun))
          obtain ⟨statusEq, stateEq⟩ := Prod.mk.inj outEq
          subst status
          subst next
          subst mid
          obtain ⟨mapped, mapAt, finish⟩ := body_bind_lift_ok finish
          unfold core.result.Result.map_err at mapAt
          obtain ⟨_, _, mapAt⟩ := bind_eq_ok mapAt
          cases Result.ok_injective mapAt
          obtain ⟨final, same⟩ := body_lift_ok finish
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective final)
          have whole : q = (usedInfer ++ (reducedReplies ++ verdictReplies)) ++ rest := by
            rw [inferredCut, reducedCut, readbackCut, same, List.append_assoc, List.append_assoc]
          have cutEq := List.append_cancel_right (cut.symm.trans whole)
          exact ⟨cutEq ▸ (terminal.prepend_false reductionFalse).prepend_false inferFalse,
            ⟨_, rfl⟩, ready', reached, fun recorded => recorded' (inferRecorded recorded)⟩
    | Err err =>
      have same := (body_lift_ok finish).2
      have full : q = (usedInfer ++ usedVerdict) ++ rest := by
        rw [inferCut, verdictCut, same, List.append_assoc]
      have usedEq := List.append_cancel_right (cut.symm.trans full)
      have verdictPolled : HasTruePoll usedVerdict := by
        obtain ⟨token, returned, ticket, mem⟩ := usedEq ▸ polled
        rcases List.mem_append.mp mem with early | inVerdict
        · exact ((allFalsePolls_iff_not_hasTruePoll _).mp inferFalse ⟨token, returned, ticket, early⟩).elim
        · exact ⟨token, returned, ticket, inVerdict⟩
      rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L021_1.eq_body]
        at verdict
      cases status with
      | Ok value =>
        cases (Prod.mk.inj (Result.ok_injective (body_lift_ok verdict).1)).1
      | Err _ =>
        obtain ⟨terminal, _, ready', reached, recorded'⟩ :=
          verdict_readback_cancel_control (.infer wf ready legal infer) verdict verdictCut verdictPolled
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok finish).1)
        exact ⟨usedEq ▸ terminal.prepend_false inferFalse, ⟨err, rfl⟩, ready', reached, recorded'⟩

/-- A successful sort check consumes only false polls. A failed evaluator
verdict returns an error regardless of the diagnostic's own reads. -/
theorem checker_infer_sort_success_false_polls
    {own : Option InputId} {q rest used : Cursor pureSignature}
    {ck ck' : check.Checker} {e level : U32} {checked : Bool}
    (ready : ck.en.aborted = false) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.infer_sort ck e checked).eval
      (Twin.Body.Kernel.check.Checker.infer_sort ck e checked).entry q =
        .ok ((.Ok level, ck'), rest))
    (cut : q = used ++ rest) : AllFalsePolls used := by
  rw [Twin.Body.Kernel.check.Checker.infer_sort.eq_body] at run
  obtain ⟨⟨result, inferred⟩, middle, term, run⟩ := body_bind_ok run
  cases result with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
  | Ok v =>
    have infer := infer_term_success_infer term
    obtain ⟨front, frontCut⟩ := body_prefix _ _ infer
    have post := infer_cancel_post ready legal infer
    have frontFalse := post.false_of_success frontCut rfl
    obtain ⟨⟨status, sorted⟩, afterSort, sort, run⟩ := body_bind_ok run
    obtain ⟨mapped, mapAt, run⟩ := body_bind_lift_ok run
    unfold core.result.Result.map_err at mapAt
    cases status with
    | Err _ =>
      obtain ⟨_, _, mapAt⟩ := bind_eq_ok mapAt
      cases Result.ok_injective mapAt
      cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
    | Ok lv =>
      cases Result.ok_injective mapAt
      obtain ⟨_, mid, exportRun, run⟩ := body_bind_ok run
      have same := (body_lift_ok run).2
      rw [← same] at exportRun
      obtain ⟨extra, extraCut, noPoll⟩ := (export_level_reads_no_poll sorted lv).eval_consumed exportRun
      rw [Twin.Body.Kernel.nbe.Engine.level_of_sort.eq_body] at sort
      obtain ⟨⟨reduced, stopped⟩, cursor, reduction, verdict⟩ := body_bind_ok sort
      rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i1271201899.LeapRefinement.Host.Twin.Bodies.L021_1.eq_body]
        at verdict
      cases reduced with
      | Err _ =>
        obtain ⟨_, absurd⟩ := verdict_failure_returns_error verdict
        cases absurd
      | Ok _ =>
        obtain ⟨_, rfl⟩ := body_lift_ok verdict
        obtain ⟨segment, segmentCut⟩ := body_prefix _ _ reduction
        have sortPost := sort_cancel_post (post.1 rfl) (allReplies_suffix (frontCut ▸ legal)) reduction
        have full : q = (front ++ (segment ++ extra)) ++ rest := by
          rw [frontCut, segmentCut, extraCut, List.append_assoc, List.append_assoc]
        rw [List.append_cancel_right (cut.symm.trans full)]
        refine allFalsePolls_append.mpr ⟨frontFalse, allFalsePolls_append.mpr
          ⟨sortPost.false_of_success segmentCut rfl, ?_⟩⟩
        apply (allFalsePolls_iff_not_hasTruePoll _).mpr
        rintro ⟨_, _, _, mem⟩
        exact noPoll _ mem rfl

end Layered.Stateful.EvalPollSim
