import Proof.Reader.DeclarationCapture
import Proof.Inductive.CheckerCreation

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Reader

noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- A job has an actual successful generated checker execution against the batch environment. -/
def CheckedJob (environment : env.Environment) (job : parse.Job) : Prop :=
  ∃ terms store terms' store',
    parse.check_job terms environment store job = ok (terms', store', .Ok ())

/-- Successful traversal checks every remaining job, including across store clearing and term rewinding. -/
theorem check_jobs_loop_checked {environment base} : ∀ iter terms store terms' store',
    parse.check_jobs_loop iter terms environment store base = ok (terms', store', .Ok ()) →
    ∀ job ∈ iter.slice.val.drop iter.i, CheckedJob environment job := by
  partial_induct parse.check_jobs_loop
  intro loop ih iter terms store terms' store' h
  dsimp only at h
  obtain ⟨⟨item, next⟩, hn, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hn
  split at hn
  · next hlt =>
    cases Result.ok_injective hn
    change iter.i < iter.slice.val.length at hlt
    rw [List.drop_eq_getElem_cons hlt]
    repeat' (first
      | (guard_cursor_call h parse.check_job
         have hs := bind_eq_ok h
         clear h
         obtain ⟨⟨checked, kept, status⟩, hc, h⟩ := hs
         cases status)
      | dependency_step h)
    all_goals first
    | (have tail := ih _ _ _ _ _ h
       intro job member
       rcases List.mem_cons.mp member with rfl | member
       · exact ⟨terms, store, _, _, hc⟩
       · exact tail job member)
    | cases Result.ok_injective h
  · next notLt =>
    cases Result.ok_injective hn
    change ¬ iter.i < iter.slice.val.length at notLt
    have hge : iter.slice.val.length ≤ iter.i := by omega
    simp [List.drop_eq_nil_iff.mpr hge]

/-- Successful generated slice checking supplies a successful execution for each slice member. -/
theorem check_jobs_checked {terms environment store jobs base terms' store'}
    (h : parse.check_jobs terms environment store jobs base = ok (terms', store', .Ok ())) :
    ∀ job ∈ jobs.val, CheckedJob environment job := by
  simp only [parse.check_jobs,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at h
  exact check_jobs_loop_checked _ _ _ _ _ h

/-- A successful worker run has checked every job in its assigned slice. -/
theorem check_run_checked {terms environment store jobs base terms' store'}
    (h : parse.check_run terms environment store jobs base = ok (.Ok (), terms', store')) :
    ∀ job ∈ jobs.val, CheckedJob environment job := by
  unfold parse.check_run at h
  obtain ⟨⟨takenTerms, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨takenStore, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨checked, kept, status⟩, hc, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact check_jobs_checked hc

/-- All runs assigned to a successful worker have successful generated executions. -/
theorem checkRuns_checked {environment jobs base} : ∀ runs terms store finalStore,
    Shell.checkRuns environment jobs base runs terms store = ok (.Ok (), finalStore) →
    ∀ a b, (a, b) ∈ runs →
      ∀ job ∈ (jobs.val.drop a.val).take (b.val - a.val), CheckedJob environment job
  | [], _, _, _, _ => by simp
  | (a, b) :: runs, terms, store, finalStore, h => by
    simp only [Shell.checkRuns] at h
    obtain ⟨outcome, ho, h⟩ := bind_eq_ok h
    rcases outcome with _ | ⟨status, nextTerms, nextStore⟩
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
    · cases status with
      | Err error => cases Result.ok_injective h
      | Ok unit =>
        cases unit
        have head := check_run_checked (Shell.caught_some ho)
        have tail := checkRuns_checked _ _ _ _ h
        intro a' b' member job hj
        rcases List.mem_cons.mp member with he | member
        · cases he; exact head job (by simpa only [Slice.from_val] using hj)
        · exact tail a' b' member job hj

/-- A successful joined worker checked every job in each run it claimed. -/
theorem worker_checked {environment jobs runs worker finalStore}
    (h : Shell.caught (Shell.worker environment jobs runs worker) = ok (some (.Ok (), finalStore))) :
    ∀ a b, (a, b) ∈ runs →
      ∀ job ∈ (jobs.val.drop a.val).take (b.val - a.val), CheckedJob environment job := by
  have execution := Shell.caught_some h
  unfold Shell.worker at execution
  obtain ⟨base, _, execution⟩ := bind_eq_ok execution
  exact checkRuns_checked _ _ _ _ execution

/-- A consecutive run partition covers every index between its endpoints. -/
theorem runs_cover {start stop runs} (partition : Shell.Runs start stop runs) :
    ∀ index, start ≤ index → index < stop →
      ∃ a b, (a, b) ∈ runs ∧ a.val ≤ index ∧ index < b.val := by
  induction partition with
  | nil => intro index lo hi; omega
  | @cons a b stop runs positive rest ih =>
    intro index lo hi
    by_cases before : index < b.val
    · exact ⟨a, b, by simp, lo, before⟩
    · obtain ⟨x, y, member, lower, upper⟩ := ih index (by omega) hi
      exact ⟨x, y, List.mem_cons_of_mem _ member, lower, upper⟩

/-- Every run in a completely claimed partition belongs to its recorded owner's claims. -/
theorem run_claimed {runs : List (Usize × Usize)} {owners : List Nat}
    (complete : owners.length = runs.length) {run} (member : run ∈ runs) :
    ∃ index, ∃ bound : index < owners.length, run ∈ Shell.claims runs owners owners[index] := by
  obtain ⟨index, bound, eq⟩ := List.getElem_of_mem member
  have ownerBound : index < owners.length := by omega
  refine ⟨index, ownerBound, ?_⟩
  unfold Shell.claims
  apply List.mem_filterMap.mpr
  refine ⟨(run, owners[index]), ?_, by simp⟩
  exact List.mem_iff_getElem.mpr ⟨index, by simp; omega, by simp [eq]⟩

/-- Successful finishing of a spawned batch checks every queued job against its checking snapshot. -/
theorem spawned_checked {batch : Shell.Batch} {handles : alloc.vec.Vec Shell.Handle} {finalState}
    (prepared : ∃ input, Shell.prepare input = ok batch)
    (spawned : Shell.Spawned Shell.joinResult batch handles.val)
    (finished : parse.Input.finish {batch.input with pending := handles} = ok (.Ok (), finalState)) :
    ∀ job ∈ batch.jobs.val, CheckedJob batch.env job := by
  obtain ⟨input, prepared⟩ := prepared
  obtain ⟨runs, owners, spawned⟩ := spawned
  rw [Shell.finish_spec] at finished
  obtain ⟨complete, joined⟩ :=
    (Shell.finish_first_error (Shell.prepare_workers prepared) spawned finished).1 rfl
  intro job member
  obtain ⟨index, bound, eq⟩ := List.getElem_of_mem member
  obtain ⟨a, b, runMember, lower, upper⟩ := runs_cover spawned.2.1 index (by omega) bound
  obtain ⟨runIndex, ownerBound, claimed⟩ := run_claimed complete runMember
  have workerBound := spawned.2.2.2.1 owners[runIndex] (List.getElem_mem ownerBound)
  have workerBound' : owners[runIndex] < batch.workers.length := by
    have := spawned.1
    omega
  let handle := handles.val[owners[runIndex]]
  obtain ⟨store, checked⟩ := joined handle (List.getElem_mem workerBound)
  have actual := spawned.2.2.2.2.1 owners[runIndex] handle batch.workers[owners[runIndex]]
    (List.getElem?_eq_getElem workerBound) (List.getElem?_eq_getElem workerBound')
  rw [actual] at checked
  apply worker_checked checked a b claimed job
  apply List.mem_iff_getElem.mpr
  refine ⟨index - a.val, ?_, ?_⟩
  · simp only [List.length_take, List.length_drop]
    omega
  · simp only [List.getElem_take, List.getElem_drop]
    simpa only [Nat.add_sub_of_le lower] using eq

/-- The shell contract supplies a successful execution of every queued job; it does not assert an evaluator invariant for those executions. -/
theorem queuedJobsChecked : Spec.QueuedJobsChecked := by
  intro before joined batch submitted finalState finishBefore prepared submit finishAfter job member
  obtain ⟨spawn, spawnSpec, submitSpec⟩ := Shell.submit_spec
  rw [submitSpec] at submit
  unfold Shell.submitModel at submit
  rw [finishBefore, bind_ok] at submit
  dsimp! only at submit
  split at submit
  · next empty =>
    unfold Shell.prepare at prepared
    repeat' dependency_step prepared
    all_goals
      cases Result.ok_injective prepared
      have : joined.jobs.val = [] := List.length_eq_zero_iff.mp empty
      simpa [this] using member
  · rw [prepared, bind_ok] at submit
    rcases spawnSpec batch with ⟨handles, spawned, execution⟩ | ⟨error, state, execution⟩
    · rw [execution] at submit
      cases Result.ok_injective submit
      exact spawned_checked ⟨joined, prepared⟩ spawned finishAfter job member
    · rw [execution] at submit
      cases Result.ok_injective submit

end

end Kernel.Proof.Reader
