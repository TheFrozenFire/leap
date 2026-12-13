import Layered.Stateful.EvalPollSimRecBase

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

/-- The control postcondition for an inference run from a non-aborted engine.
This carries the plain cancellation error through the evaluator before verdict extraction. -/
def EngineInferCancelControlSpec : Prop :=
  ∀ {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {check₁ : Bool} {env₁ : nbe.EnvId} {e : U32}
    {res : core.result.Result nbe.V nbe.Fail},
    EvalTransferWF en → en.aborted = false →
    AllReplies (LegalReply pureClosures own) q →
    (Twin.Body.Kernel.nbe.Engine.infer en check₁ env₁ e).eval
      (Twin.Body.Kernel.nbe.Engine.infer en check₁ env₁ e).entry q = .ok ((res, en'), rest) →
    ∀ used, q = used ++ rest → HasTruePoll used →
      TerminalTruePoll used ∧ res = .Err () ∧ EngineCancelled en'

/-- The checker refusal control postcondition after diagnostic extraction.
The diagnostic may be replaced by the native-verdict error. -/
def CheckerInferSortCancelControlSpec : Prop :=
  ∀ {own : Option InputId} {q rest : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {check₁ : Bool}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → ck.en.aborted = false →
    AllReplies (LegalReply pureClosures own) q →
    (Twin.Body.Kernel.check.Checker.infer_sort ck e check₁).eval
      (Twin.Body.Kernel.check.Checker.infer_sort ck e check₁).entry q = .ok ((res, ck'), rest) →
    ∀ used, q = used ++ rest → HasTruePoll used →
      TerminalTruePoll used ∧ (∃ err, res = .Err err) ∧ ck'.en.aborted = false ∧
        ck'.en.budget.reached = some .Cancelled ∧ (RecordedModeOK ck.en → RecordedModeOK ck'.en)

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

private theorem heartbeat_consumed_poll
    {en en' : nbe.Engine} {res : core.result.Result Unit nbe.Fail} {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.nbe.Engine.heartbeat en).eval
      (Twin.Body.Kernel.nbe.Engine.heartbeat en).entry q = .ok ((res, en'), rest)) :
    ∃ flag token ticket, q = ⟨.cancelPoll, en.budget.cancel, (flag, token), ticket⟩ :: rest ∧
      (flag = true → res = .Err () ∧ en'.aborted = en.aborted ∧
        en'.budget.reached = some .Cancelled ∧
        ∃ diagnostic, en'.failure = some (.Error (.Unsupported diagnostic))) := by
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
    obtain ⟨diagnostic, _, errEq, budgetEq⟩ := stopped h
    cases errEq
    subst budget
    obtain ⟨⟨fail, stopped⟩, failure, finish⟩ := bind_eq_ok finish
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    simp only [nbe.Engine.fail, core.convert.IntoFrom.into,
      nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.from, bind_ok] at failure
    cases Result.ok_injective failure
    exact ⟨rfl, rfl, rfl, diagnostic, rfl⟩

theorem charge_probe_true_poll
    {en en' : nbe.Engine} {res : core.result.Result Unit nbe.Fail} {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.nbe.Engine.charge_probe en).eval
      (Twin.Body.Kernel.nbe.Engine.charge_probe en).entry q = .ok ((res, en'), rest))
    (notAborted : en.aborted = false) {used : Cursor pureSignature}
    (consumed : q = used ++ rest) (cancelled : HasTruePoll used) :
    TerminalTruePoll used ∧ res = .Err () ∧ EngineCancelled en' := by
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

theorem engine_infer_cancel_control : EngineInferCancelControlSpec := by
  sorry

theorem checker_infer_sort_cancel_control : CheckerInferSortCancelControlSpec := by
  sorry

end Layered.Stateful.EvalPollSim
