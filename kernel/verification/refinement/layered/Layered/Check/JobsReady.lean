import Layered.Check.DeclareDecls
import Layered.Check.NestedRestore

/-!
# The Queued Jobs' Readiness

Every queued job's context resolves the known names (`KnownResolutions`), and its type and value are closed terms of
the store. A queued job's context is dead, so its resolutions do not read the environment (`resolve_dead`); a closed
term stays closed when the store grows (`termClosed_mono`). So a call that keeps the queue keeps its readiness, and a
call that drains it (`flush`, a submission) leaves nothing to keep.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Session Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- The queued jobs' readiness, as `flush_workers` reads it at the flushed input. -/
def JobsReady (inp : parse.Input) : Prop :=
  ∀ j ∈ inp.jobs.val, KnownResolutions inp.env j.context j.context.known ∧ TermClosed inp.t j.decl.ty ∧
    ∀ v ∈ j.value.toList, TermClosed inp.t v

theorem KnownResolutions.dead {ev ev' : env.Environment} {ctx : synthetic.Context} {k : nbe.Known}
    (h : KnownResolutions ev ctx k) (hl : ctx.live = false) : KnownResolutions ev' ctx k :=
  fun i text o ht ho => (resolve_dead ev ev' ctx text hl).trans (h i text o ht ho)

/-- A call that keeps the queue and grows the store keeps the queued jobs' readiness, over dead job contexts. -/
theorem JobsReady.transport {a b : parse.Input} (h : JobsReady a) (hjobs : b.jobs = a.jobs)
    (hx : ArenaExtends a.t.scope.nodes b.t.scope.nodes) (hdead : ∀ j ∈ a.jobs.val, j.context.live = false) :
    JobsReady b := by
  intro j hj
  rw [hjobs] at hj
  obtain ⟨hk, hty, hval⟩ := h j hj
  exact ⟨hk.dead (hdead j hj), termClosed_mono hty hx, fun v hv => termClosed_mono (hval v hv) hx⟩

/-- An empty queue is ready. -/
theorem JobsReady.empty {a : parse.Input} (h : a.jobs.val = []) : JobsReady a := by
  intro j hj
  rw [h] at hj
  cases hj

/-- `flush` drains the queue (`parse.rs:1996`). -/
theorem flush_jobsReady {inp out : parse.Input} (h : parse.Input.flush inp = Result.ok (.Ok (), out)) :
    JobsReady out :=
  JobsReady.empty (flush_ok (fun r t t' hh => (settle_map_err_ok hh).1) h).2.2.1

end Layered.Check
