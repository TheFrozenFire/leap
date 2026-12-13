import Layered.Stateful.EvalPollSimRecBase
import LeapRefinement.Host.Twin.Bodies.L020_1
import LeapRefinement.Host.Twin.Bodies.L021_1
import LeapRefinement.Host.Twin.Reads.L020_0
import LeapRefinement.Host.ReadsCores

set_option autoImplicit false

namespace Layered.Stateful.EvalPollSim

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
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

private theorem budget_beat_poll_split
    {budget budget' : limits.Budget} {res : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.limits.Budget.beat budget).eval
      (Twin.Body.Kernel.limits.Budget.beat budget).entry q = .ok ((res, budget'), rest)) :
    ∃ flag token ticket, q = ⟨.cancelPoll, budget.cancel, (flag, token), ticket⟩ :: rest ∧
      (flag = true → ∃ err, limits.exceeded .Cancelled = .ok (.Unsupported err) ∧
        res = .Err (.Unsupported err) ∧ budget' = { budget with cancel := token, reached := some .Cancelled }) := by
  rw [Twin.Body.Kernel.limits.Budget.beat.eq_body] at run
  obtain ⟨⟨flag, token⟩, mid, read, run⟩ := body_bind_ok run
  obtain ⟨ticket, cursor⟩ := body_read_ok read
  obtain ⟨finish, same⟩ := body_lift_ok run
  refine ⟨flag, token, ticket, same ▸ cursor, ?_⟩
  intro h
  subst flag
  obtain ⟨err, errEq, finish⟩ := bind_eq_ok finish
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
  have cancelledEq := errEq
  unfold limits.exceeded at errEq
  obtain ⟨diagnostic, _, errEq⟩ := bind_eq_ok errEq
  cases Result.ok_injective errEq
  exact ⟨diagnostic, cancelledEq, rfl, rfl⟩

private def InterruptedFailure (en : nbe.Engine) : Prop :=
  ∃ diagnostic, limits.exceeded .Cancelled = .ok (.Unsupported diagnostic) ∧
    en.failure = some (.Error (.Unsupported diagnostic))

private theorem heartbeat_consumed_poll
    {en en' : nbe.Engine} {res : core.result.Result Unit nbe.Fail} {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.nbe.Engine.heartbeat en).eval
      (Twin.Body.Kernel.nbe.Engine.heartbeat en).entry q = .ok ((res, en'), rest)) :
    ∃ flag token ticket, q = ⟨.cancelPoll, en.budget.cancel, (flag, token), ticket⟩ :: rest ∧
      (flag = true → res = .Err () ∧ en'.aborted = en.aborted ∧
        en'.budget.reached = some .Cancelled ∧
        InterruptedFailure en') := by
  rw [Twin.Body.Kernel.nbe.Engine.heartbeat.eq_body] at run
  obtain ⟨⟨beat, budget⟩, mid, step, run⟩ := body_bind_ok run
  obtain ⟨flag, token, ticket, cursor, stopped⟩ := budget_beat_poll_split step
  cases beat with
  | Ok _ =>
    obtain ⟨_, same⟩ := body_lift_ok run
    exact ⟨flag, token, ticket, same ▸ cursor, fun h => by
      obtain ⟨_, _, eq, _⟩ := stopped h
      cases eq⟩
  | Err err =>
    obtain ⟨finish, same⟩ := body_lift_ok run
    refine ⟨flag, token, ticket, same ▸ cursor, ?_⟩
    intro h
    obtain ⟨diagnostic, exactError, errEq, budgetEq⟩ := stopped h
    cases errEq
    subst budget
    obtain ⟨⟨fail, stopped⟩, failure, finish⟩ := bind_eq_ok finish
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    simp only [nbe.Engine.fail, core.convert.IntoFrom.into,
      nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.from, bind_ok] at failure
    cases Result.ok_injective failure
    exact ⟨rfl, rfl, rfl, diagnostic, exactError, rfl⟩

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
  obtain ⟨flag, token, ticket, cursor, stopped⟩ := heartbeat_consumed_poll step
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
    obtain ⟨beatErr, aborted, reached, plain⟩ := stopped rfl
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

private theorem interrupted_binder_failure {en : nbe.Engine}
    (interrupted : InterruptedFailure en) (dom : nbe.V) :
    nbe.diagnostic.Engine.binder_failure en dom = .ok ((), en) := by
  obtain ⟨d, _, failure⟩ := interrupted
  unfold nbe.diagnostic.Engine.binder_failure
  rw [failure]
  simp only [nbe.diagnostic.Engine.diagnostic_state, core.option.Option.as_mut, bind_ok,
    Aeneas.Std.uncurry_apply_pair, Option.getD_some]
  rw [← failure]

private theorem interrupted_source_binder {en : nbe.Engine}
    (interrupted : InterruptedFailure en) (binder : U32) :
    nbe.diagnostic.Engine.source_binder en binder = .ok ((), en) := by
  obtain ⟨d, _, failure⟩ := interrupted
  unfold nbe.diagnostic.Engine.source_binder
  rw [failure]
  simp only [core.option.Option.as_mut, bind_ok, Aeneas.Std.uncurry_apply_pair, Option.getD_some]
  rw [← failure]

private theorem interrupted_replace_invalid_proj {en : nbe.Engine}
    (interrupted : InterruptedFailure en) (env₁ : nbe.EnvId) (expr : U32) :
    nbe.diagnostic.Engine.replace_invalid_proj en env₁ expr = .ok en := by
  obtain ⟨d, _, failure⟩ := interrupted
  unfold nbe.diagnostic.Engine.replace_invalid_proj
  rw [failure]
  simp only [nbe.diagnostic.Engine.diagnostic_state, core.option.Option.as_mut, bind_ok,
    Aeneas.Std.uncurry_apply_pair, Option.getD_some]
  rw [← failure]

private theorem plain_exception_consumes_no_replies
    {en en' : nbe.Engine} {err res : error_ast.Error error.Diagnostic}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.nbe.diagnostic.exception en (.Error err)).eval
      (Twin.Body.Kernel.nbe.diagnostic.exception en (.Error err)).entry q = .ok ((res, en'), rest)) :
    q = rest ∧ res = err ∧ en' = en := by
  rw [Twin.Body.Kernel.nbe.diagnostic.exception.eq_body,
    Twin.Body.Kernel.nbe.diagnostic.exception_loop0.eq_body] at run
  obtain ⟨calls, _, step⟩ := Body.mutual_local_run _ run
  dsimp only at step
  obtain ⟨_, returned, step⟩ := bind_lift_ok step
  cases Result.ok_injective returned
  obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok step
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
  exact ⟨same.symm, rfl, rfl⟩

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

private theorem verdict_cancelled_failure_no_poll
    {α : Type} {en en' : nbe.Engine}
    {q rest : Cursor pureSignature} {res : core.result.Result α (error_ast.Error error.Diagnostic)}
    (cancelled : EngineCancelled en)
    (run : (verdictFailureBody (α := α) en).eval (verdictFailureBody (α := α) en).entry q =
      .ok ((res, en'), rest)) :
    (∃ extra, q = extra ++ rest ∧ AllReplies (fun r => r.site ≠ PureSite.cancelPoll) extra) ∧
      (∃ err, res = .Err err) ∧ en' = { en with failure := none } := by
  obtain ⟨_, _, d, failure⟩ := cancelled
  unfold verdictFailureBody at run
  obtain ⟨⟨f, en₁⟩, take, run⟩ := body_bind_lift_ok run
  have clear : nbe.Engine.take_failure en =
      .ok (.Error (.Unsupported d), { en with failure := none }) := by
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

/-- The control postcondition for an inference run from a non-aborted engine.
This carries the plain cancellation error through the evaluator before verdict extraction. -/
theorem engine_infer_cancel_control :
  ∀ {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {check₁ : Bool} {env₁ : nbe.EnvId} {e : U32}
    {res : core.result.Result nbe.V nbe.Fail},
    EvalTransferWF en → en.aborted = false →
    AllReplies (LegalReply pureClosures own) q →
    (Twin.Body.Kernel.nbe.Engine.infer en check₁ env₁ e).eval
      (Twin.Body.Kernel.nbe.Engine.infer en check₁ env₁ e).entry q = .ok ((res, en'), rest) →
    ∀ used, q = used ++ rest → HasTruePoll used →
      TerminalTruePoll used ∧ res = .Err () ∧ EngineCancelled en' := by
  sorry

private theorem infer_term_after_cancel
    {own : Option InputId} {check₁ : Bool} {e : U32}
    {en stopped en' : nbe.Engine} {r : core.result.Result nbe.V nbe.Fail}
    {res : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    {q mid rest used : Cursor pureSignature}
    (wf : EvalTransferWF en) (notAborted : en.aborted = false)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (infer : (Twin.Body.Kernel.nbe.Engine.infer en check₁ nbe.ROOT e).eval
      (Twin.Body.Kernel.nbe.Engine.infer en check₁ nbe.ROOT e).entry q = .ok ((r, stopped), mid))
    (verdict : (Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L021_1 stopped r).eval
      (Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L021_1 stopped r).entry mid = .ok ((res, en'), rest))
    (consumed : q = used ++ mid) (truePoll : HasTruePoll used) :
    ∃ tail, mid = tail ++ rest ∧ TerminalTruePoll (used ++ tail) ∧
      (∃ err, res = .Err err) ∧ en' = { stopped with failure := none } := by
  obtain ⟨cut, rfl, stopped⟩ :=
    engine_infer_cancel_control wf notAborted legal infer used consumed truePoll
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L021_1.eq_body]
    at verdict
  obtain ⟨⟨tail, tailCut, noPoll⟩, refusal⟩ := verdict_cancelled_failure_no_poll stopped verdict
  exact ⟨tail, tailCut, cut.append_no_poll noPoll, refusal⟩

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
  sorry

end Layered.Stateful.EvalPollSim
