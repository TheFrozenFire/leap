import Layered.Session.FlushReady
import Layered.Check.FlushWorkers

/-!
# A flush of a ready input without a pending batch

A ready input coupled to its journal supplies every premise of the flush workers' theorem: its core, its live-context
environment invariant as the owner's reader, its pool, base verdicts and closed declarations, and the flush premises of
its waiting jobs. A returning flush then leaves a pool of eligible stores and a typing certificate for each job it
waited on.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.SessionTheory
open Layered.Check Layered.Nbe Layered.Nbe.Physical Layered.Terms

namespace Layered.Session

theorem InputReach.flushWorkers
    (pool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool)) (f : F)
      (h : parse.checkers.Handle T) (r : T), parse.checkers.run inst f = Result.ok (.Ok h) →
      h.wait = Result.ok (.Ok r) → ∃ b, inst.call_once f () = Result.ok (r, b))
    (catchWorker : ∀ {S O A F : Type} (inst : core.ops.function.FnOnce F (S × O) (A × O)) (s : S) (o o' : O) (f : F)
      (a : A), parse.catch_worker inst s o f = Result.ok (.Ok a, o') → inst.call_once f (s, o) = Result.ok (a, o'))
    (arc : ArcGetMutLaw)
    (mapErr : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    (vf : VerifierFrame)
    (epilogue : ∀ {ev t0 t1 s0 s1 job base b0 b1}, parse.check_one t0 ev s0 job base b0 = Result.ok ((t1, s1, .Ok ()), b1) →
      ∃ next keep, parse.check_job t0 ev s0 job = Result.ok (next, keep, .Ok ()) ∧
        ((t1 = next ∧ s1 = keep ∧ term.Terms.checkpoint next = Result.ok base) ∨
          (term.Terms.rewind next base = Result.ok t1 ∧
            (nbe.Store.release_values keep = Result.ok s1 ∨ nbe.Store.clear keep = Result.ok s1))))
    {fullInd : Bool} {p : RustPrefix} {owners : List Nat} {ij : InputJournal} {inp out : parse.Input}
    {d : ReachData} (hR : InputReach fullInd p ij inp d) (hc : InputCoupled p owners ij inp)
    (hok : inp.transaction_failed = false) (hnb : d.batch = none)
    (run : inp.flush = Result.ok (.Ok (), out)) :
    (∀ s ∈ out.stores.val, StorePoolEntryOK out d.rows s) ∧
      ∀ job ∈ inp.jobs.val,
        DeclDerivesCert (staticWorld out.t out.env job.context job.context.known) job.decl job.value job.theorem := by
  have hr := hR.ready hok
  have batch : inp.pending_batch = none := by
    have := hr.batch
    rw [hnb] at this
    exact this.1
  obtain ⟨jobFacts, unique⟩ := hR.waitingJobs hc hok
  exact flush_workers_of_checkpoint pool catchWorker arc mapErr vf epilogue hR.core.store hR.core.levels
    hR.core.inst hR.core.keys.tables.flush hr.live batch hr.pool hr.baseHolder (hR.declsClosed hc hok) jobFacts
    unique run

end Layered.Session
