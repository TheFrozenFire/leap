import Layered.Stateful.Flush
import Layered.Stateful.Query
import Layered.Stateful.Marks
import LeapRefinement.Host.Twin.Program
import LeapRefinement.Host.PureRun

/-!
# Milestone 4 over pure runs: the flush, its workers and the queries

`stateful-layer-rep.md` §4, `stateful-layer-frame.md` §4 and `stateful-layer-plan.md` §4 row 5. The flush's stages
restated over the generated body's runs. A stage whose body reaches only the cancellation poll, page reads, the borrow,
memory sites and range claims takes its run on a legal cursor (`bodyAt`, `AllReplies (LegalReply …)`). A stage that
reaches the pool, a catch site or a draw takes the connected derivation of the replies it consumes (`SimpleReplies`,
`BodyRun`). All replies are the generated program's (`pureSessionProgram.closures`).

In place of the worker contracts (`FlushWorkerContracts`): a dispatched handle is recorded in the reply state with its
work, and every legal run of that work delivers a checked outcome (`WorkRunsOK`, from `work_run_soundP`); a successful
wait returns the outcome of that run (`ReplyOK.waitOk`), and a successful catch the run of the generated closure
(`ReplyOK.catchOk`). A checked job is checked on a run of the generated `check_job` (`JobCheckedOKP`).

The (A) rows use the lemmas here in place of the source stage lemmas of `Layered.Stateful.Flush` over
`FlushWorkerContracts`; the stages that reach no site (`covered_indices_sound`, `settle_worker_outcome_sound`)
and the functions that reach only page reads and the borrow (through their transfer lemmas) keep their source lemmas.
-/

namespace Layered.Stateful

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Session Layered.Sim Layered.Nbe Layered.Nbe.Physical Layered.Stateful.HostBridge
open Leap.Statement Leap.Host Leap.Host.PureRun
open Leap.Host.Occurrence (Body)

/-- A run of the pure body `b` that consumes the replies `used` and leaves `rest` unread, returning `a`. At a public
entry `rest = []`; a nested run threads the reply state over `used`. -/
def BodyRun {α : Type} (b : Body pureSignature α) (used rest : Cursor pureSignature) (a : α) : Prop :=
  b.eval b.entry (used ++ rest) = Result.ok (a, rest)

/-! ### Raw arena equality across the batch -/

/-- Two term stores hold the same decoded cells and level values (`TermsCellsEq`) and the same raw values in the six
node arenas (`TermArenasEq`): what a fork (`terms_fork_leased_phys_frame`), a freeze and a rewind to a checkpoint
(`terms_rewind_phys_frame`) keep. -/
def TermsForkEq (t₁ t₂ : term.Terms) : Prop :=
  TermsCellsEq t₁ t₂ ∧ TermArenasEq t₁.scope t₂.scope

/-- `BatchActive` with the leased input's node arenas raw-equal to the pre-dispatch input's, as the freeze in
`dispatch_batch` leaves them; settlement needs it for the two-way `ArenasExtend`. -/
def BatchActiveP (s₀ : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat)
    (batch : parse.Batch) (s : parse.Input) (nTermLeases : Nat) : Prop :=
  BatchActive s₀ k g ctr batch s nTermLeases ∧ TermArenasEq s.t.scope s₀.t.scope

/-! ### Checked jobs and worker outcomes over pure runs -/

/-- `JobCheckedOK` with the job checked on a run of the generated `check_job` on a legal cursor. -/
def JobCheckedOKP (o : Option InputId) (s₀ : parse.Input) (rows : U32 → Option env.Decl)
    (ev : env.Environment) (job : parse.Job) : Prop :=
  ∃ (t t' : term.Terms) (st st' : nbe.Store) (q : Cursor pureSignature),
    TermsPhysOK t ∧ TermNamesIn t ev.names ∧ TermsForkEq t s₀.t ∧
    StorePhysOK st t.scope ev.names ∧ StorePoolEntryOK s₀ rows st ∧
    AllReplies (LegalReply pureSessionProgram.closures o) q ∧
    bodyAt (Leap.Host.Twin.Body.Kernel.parse.check_job t ev st job) q = .ok (t', st', .Ok ())

/-- `CoveredJobsChecked` over `JobCheckedOKP`. -/
def CoveredJobsCheckedP (o : Option InputId) (s₀ : parse.Input) (rows : U32 → Option env.Decl)
    (ev : env.Environment) (jobs : List parse.Job)
    (order : List Usize) (covered : List (Usize × Usize)) : Prop :=
  ∀ seg ∈ covered, ∀ (pos : Nat), seg.1.val ≤ pos → pos < seg.2.val →
    ∃ (origIdx : Usize) (job : parse.Job),
      order[pos]? = some origIdx ∧
      jobs[origIdx.val]? = some job ∧
      JobCheckedOKP o s₀ rows ev job

/-- `WorkerOutcomeOK` over `CoveredJobsCheckedP`. -/
def WorkerOutcomeOKP (o : Option InputId) (s₀ : parse.Input) (rows : U32 → Option env.Decl) (batch : parse.Batch)
    (outcome : WorkerOutcome) : Prop :=
  let (r, st, _, _, cov) := outcome
  StorePhysOK st s₀.t.scope batch.env.names ∧
  StorePoolEntryOK s₀ rows st ∧
  CoveredJobsCheckedP o s₀ rows batch.env batch.jobs.val batch.order.val cov.val ∧
  ∀ idx err, r = .Err (idx, err) → ErrorPhysOK err batch.env.names

/-- Every run of the generated `Work.run` closure on `work`, on replies that obey the simple host's rules from a state
without handles (as a successful wait carries it), delivers a checked outcome. -/
def WorkRunsOK (o : Option InputId) (s₀ : parse.Input) (rows : U32 → Option env.Decl) (batch : parse.Batch)
    (work : parse.Work) : Prop :=
  ∀ (σw σw' : ReplyState) (qw : Cursor pureSignature) (outcome : WorkOutcome) (b : Bool),
    σw.handles = [] → SimpleReplies pureSessionProgram.closures o σw qw σw' →
    pureSessionProgram.closures.workRun work qw = .ok ((outcome, b), []) →
    WorkerOutcomeOKP o s₀ rows batch outcome

/-- The work `dispatch_batch` hands to a worker for `batch`: the batch's jobs, order and environment snapshot, a term
fork of `s₀`'s terms and a pooled store, with the premises of the worker's run. -/
def WorkReady (s₀ : parse.Input) (g : RepGhost) (batch : parse.Batch) (work : parse.Work) : Prop :=
  work.jobs = batch.jobs ∧ work.order = batch.order ∧ work.env = batch.env ∧
  (∀ j ∈ work.jobs.val, j ∈ s₀.jobs.val) ∧
  TermsPhysOK work.terms ∧ TermNamesIn work.terms work.env.names ∧ TermsForkEq work.terms s₀.t ∧
  EnvRows work.env g.rows ∧ EnvNamesIn g.rows (arenaLen work.env.names) ∧
  FlushNameKeysOK work.env ∧ EnvSnapshotOf work.env s₀.env ∧
  StorePhysOK work.store work.terms.scope work.env.names ∧ StorePoolEntryOK s₀ g.rows work.store ∧
  ∀ j ∈ work.jobs.val, ContextNamesIn j.context work.env.names ∧
    DeclNamesIn (arenaLen work.env.names) j.decl ∧
    j.decl.ty.val < termLen work.terms.scope ∧
    ∀ v, j.value = some v → v.val < termLen work.terms.scope

/-! ### Job checking on a legal cursor -/

/-- frame §4, plan §4 row 5: `check_typed_sound` for the checker's body run on a legal cursor. -/
theorem check_typed_soundP
    {o : Option InputId} {q : Cursor pureSignature}
    {s : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {en en' : nbe.Engine}
    {G : Ghost}
    {j idx : Nat}
    {job : parse.Job}
    {e : Model.Entry}
    (hrep : Rep s k g ctr)
    (hinv : Model.Inv k)
    (hj : s.jobs.val[j]? = some job)
    (hidx : (deferredIndices k.entries)[j]? = some idx)
    (he : k.entries[idx]? = some e)
    (ht : TermsPhysOK en.t)
    (htn : TermNamesIn en.t en.env.names)
    (henT : TermsPrefix s.t en.t)
    (henE : EnvRows en.env g.rows ∧ EnvSnapshotOf en.env s.env ∧ FlushNameKeysOK en.env)
    (henCtx : en.context = job.context)
    (henKnown : en.known = job.context.known ∧ KnownOK en.env en.context en.known)
    (henEnvOK : EnvOK en.t en.env en.context g.rows)
    (henInv : Inv (staticWorld en.t en.env en.context en.known) G
      { depth := 0
        context := en.s.context.val
        params := job.decl.params.val
        scope := en.scope.val
        unsafe_ := job.decl.unsafe_
        partial_ := job.decl.«partial»
        locals := fun _ => none } en)
    (hlocEmpty : en.locals.val = [])
    (hhold : HolderOK en.t en.env en.s.verdict_known en.s.native)
    (hwanted : nbe.Engine.impl.wanted en' = .ok none)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.check.check_typed en job.decl job.value job.theorem) q = .ok (.Ok (), en')) :
    Model.Checks e.spelled (k.entries.take idx) e.decl e.rows := by
  sorry
/-- frame §4, plan §4 row 5: `check_declaration_sound` for the body run on a legal cursor. -/
theorem check_declaration_soundP
    {o : Option InputId} {q : Cursor pureSignature}
    {s : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {t t' : term.Terms}
    {ev : env.Environment}
    {st st' : nbe.Store}
    {j idx : Nat}
    {job : parse.Job}
    {e : Model.Entry}
    (hrep : Rep s k g ctr)
    (hinv : Model.Inv k)
    (hj : s.jobs.val[j]? = some job)
    (hidx : (deferredIndices k.entries)[j]? = some idx)
    (he : k.entries[idx]? = some e)
    (hsnapT : TermsPhysOK t ∧ TermNamesIn t ev.names ∧ TermsForkEq t s.t)
    (hsnapE : EnvRows ev g.rows ∧ EnvSnapshotOf ev s.env ∧ FlushNameKeysOK ev)
    (hst : StorePoolEntryOK s g.rows st ∧ StorePhysOK st t.scope ev.names)
    (hgen : st.generation = none ∨ st.generation = some job.context.generation)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.check.check_declaration t ev job.context st job.decl job.value job.theorem job.limits) q = .ok (t', st', .Ok ())) :
    Model.Checks e.spelled (k.entries.take idx) e.decl e.rows := by
  sorry
/-- rep §4, plan §4 row 5: `check_job_sound` for the job check's body run on a legal cursor. -/
theorem check_job_soundP
    {o : Option InputId} {q : Cursor pureSignature}
    {s : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {t t' : term.Terms}
    {ev : env.Environment}
    {st st' : nbe.Store}
    {j idx : Nat}
    {job : parse.Job}
    {e : Model.Entry}
    (hrep : Rep s k g ctr)
    (hinv : Model.Inv k)
    (hj : s.jobs.val[j]? = some job)
    (hidx : (deferredIndices k.entries)[j]? = some idx)
    (he : k.entries[idx]? = some e)
    (hsnapT : TermsPhysOK t ∧ TermNamesIn t ev.names ∧ TermsForkEq t s.t)
    (hsnapE : EnvRows ev g.rows ∧ EnvSnapshotOf ev s.env ∧ FlushNameKeysOK ev)
    (hst : StorePoolEntryOK s g.rows st ∧ StorePhysOK st t.scope ev.names)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.check_job t ev st job) q = .ok (t', st', .Ok ())) :
    Model.Checks e.spelled (k.entries.take idx) e.decl e.rows := by
  sorry
/-- frame §4, plan §4 row 5: `check_job_phys_frame` for the body run on a legal cursor. -/
theorem check_job_phys_frameP
    {o : Option InputId} {q : Cursor pureSignature}
    {s₀ : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {t t' : term.Terms}
    {ev : env.Environment}
    {st st' : nbe.Store}
    {job : parse.Job}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s₀ k g ctr)
    (hjobMem : job ∈ s₀.jobs.val)
    (ht : TermsPhysOK t)
    (hn : TermNamesIn t ev.names)
    (htEq : TermsForkEq t s₀.t)
    (hrows : EnvRows ev g.rows)
    (hen : EnvNamesIn g.rows (arenaLen ev.names))
    (hkeys : FlushNameKeysOK ev)
    (hsnap : EnvSnapshotOf ev s₀.env)
    (hst : StorePhysOK st t.scope ev.names)
    (hpool : StorePoolEntryOK s₀ g.rows st)
    (hctx : ContextNamesIn job.context ev.names)
    (hjobDecl : DeclNamesIn (arenaLen ev.names) job.decl ∧ job.decl.ty.val < termLen t.scope)
    (hjobVal : ∀ v, job.value = some v → v.val < termLen t.scope)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.check_job t ev st job) q = .ok (t', st', r)) :
    TermsPhysOK t' ∧ TermNamesIn t' ev.names ∧ TermsPrefix t t' ∧
    StorePhysOK st' t'.scope ev.names ∧ CheckedStoreOK t' ev job.context st' ∧
    (∀ err, r = .Err err → ErrorPhysOK err ev.names) := by
  sorry
/-- frame §4, plan §4 row 5: `check_one_phys_frame` for the body run on a legal cursor; a checked job is checked on such a run (`JobCheckedOKP`). -/
theorem check_one_phys_frameP
    {o : Option InputId} {q : Cursor pureSignature}
    {s₀ : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {t t' : term.Terms}
    {ev : env.Environment}
    {st st' : nbe.Store}
    {job : parse.Job}
    {base : term.TermsCheckpoint}
    {budget budget' : parse.CheckingBudget}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s₀ k g ctr)
    (hjobMem : job ∈ s₀.jobs.val)
    (ht : TermsPhysOK t)
    (hn : TermNamesIn t ev.names)
    (htEq : TermsForkEq t s₀.t)
    (hrows : EnvRows ev g.rows)
    (hen : EnvNamesIn g.rows (arenaLen ev.names))
    (hkeys : FlushNameKeysOK ev)
    (hsnap : EnvSnapshotOf ev s₀.env)
    (hst : StorePhysOK st t.scope ev.names)
    (hpool : StorePoolEntryOK s₀ g.rows st)
    (hctx : ContextNamesIn job.context ev.names)
    (hcp : term.Terms.checkpoint t = .ok base)
    (hjobDecl : DeclNamesIn (arenaLen ev.names) job.decl ∧ job.decl.ty.val < termLen t.scope)
    (hjobVal : ∀ v, job.value = some v → v.val < termLen t.scope)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.check_one t ev st job base budget) q = .ok ((t', st', r), budget')) :
    TermsPhysOK t' ∧ TermNamesIn t' ev.names ∧ TermsPrefix t t' ∧
    StorePhysOK st' s₀.t.scope ev.names ∧ StorePoolEntryOK s₀ g.rows st' ∧
    (r = .Ok () → TermsForkEq t' t ∧ term.Terms.checkpoint t' = .ok base ∧
      JobCheckedOKP o s₀ g.rows ev job) ∧
    (∀ err, r = .Err err → ErrorPhysOK err ev.names) := by
  sorry
/-- frame §4, plan §4 row 5: `check_positions_phys_sound` for the body run on a legal cursor. -/
theorem check_positions_phys_soundP
    {o : Option InputId} {q : Cursor pureSignature}
    {s₀ : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {t t' : term.Terms}
    {ev : env.Environment}
    {st st' : nbe.Store}
    {jobs : Slice parse.Job}
    {order : Slice Usize}
    {seg : Usize × Usize}
    {covered covered' : alloc.vec.Vec (Usize × Usize)}
    {base : term.TermsCheckpoint}
    {budget budget' : parse.CheckingBudget}
    {r : core.result.Result Unit (Usize × error_ast.Error error.Diagnostic)}
    (hrep : Rep s₀ k g ctr)
    (hjobsSub : ∀ j ∈ jobs.val, j ∈ s₀.jobs.val)
    (ht : TermsPhysOK t)
    (hn : TermNamesIn t ev.names)
    (htEq : TermsForkEq t s₀.t)
    (hrows : EnvRows ev g.rows)
    (hen : EnvNamesIn g.rows (arenaLen ev.names))
    (hkeys : FlushNameKeysOK ev)
    (hsnap : EnvSnapshotOf ev s₀.env)
    (hst : StorePhysOK st t.scope ev.names)
    (hpool : StorePoolEntryOK s₀ g.rows st)
    (hcp : term.Terms.checkpoint t = .ok base)
    (hjobs : ∀ j ∈ jobs.val, ContextNamesIn j.context ev.names ∧
      DeclNamesIn (arenaLen ev.names) j.decl ∧
      j.decl.ty.val < termLen t.scope ∧
      ∀ v, j.value = some v → v.val < termLen t.scope)
    (hcov : CoveredJobsCheckedP o s₀ g.rows ev jobs.val order.val covered.val)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.check_positions t ev st jobs order seg covered base budget) q = .ok ((t', st', r), covered', budget')) :
    TermsPhysOK t' ∧ TermNamesIn t' ev.names ∧ TermsPrefix t t' ∧
    StorePhysOK st' s₀.t.scope ev.names ∧ StorePoolEntryOK s₀ g.rows st' ∧
    CoveredJobsCheckedP o s₀ g.rows ev jobs.val order.val covered'.val ∧
    (r = .Ok () → TermsForkEq t' t ∧ term.Terms.checkpoint t' = .ok base) ∧
    (∀ idx err, r = .Err (idx, err) → ErrorPhysOK err ev.names) := by
  sorry
/-- rep §4, plan §4 row 5: `check_job_sound_of_checkedOK` for a job checked on a pure run. -/
theorem check_job_sound_of_checkedOKP {o : Option InputId} {s : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {ev : env.Environment} {j idx : Nat} {job : parse.Job} {e : Model.Entry}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hj : s.jobs.val[j]? = some job)
    (hidx : (deferredIndices k.entries)[j]? = some idx)
    (he : k.entries[idx]? = some e)
    (hsnapE : EnvRows ev g.rows ∧ EnvSnapshotOf ev s.env ∧ FlushNameKeysOK ev)
    (hchk : JobCheckedOKP o s g.rows ev job) :
    Model.Checks e.spelled (k.entries.take idx) e.decl e.rows := by
  obtain ⟨t, t', st, st', q, ht, hn, hteq, hst, hpool, hq, hrun⟩ := hchk
  exact check_job_soundP hrep hinv hj hidx he ⟨ht, hn, hteq⟩ hsnapE ⟨hpool, hst⟩ hq hrun

/-! ### The workers -/

/-- frame §4, plan §4 row 5: `worker_run_phys_sound` for the generated `catch_worker` closure of the cursor worker (`catchRun .workerCursor`), run on a legal cursor. A caught worker run is this run (`catchOk`). -/
theorem worker_catch_cursor_soundP
    {o : Option InputId} {q : Cursor pureSignature}
    {s₀ : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {state : parse.WorkerState parse.Cursor}
    {prog prog' : parse.Progress}
    {r : core.result.Result Unit (Usize × error_ast.Error error.Diagnostic)}
    {st' : nbe.Store}
    {covered : alloc.vec.Vec (Usize × Usize)}
    (hrep : Rep s₀ k g ctr)
    (hjobsSub : ∀ j ∈ state.jobs.val, j ∈ s₀.jobs.val)
    (ht : TermsPhysOK state.terms)
    (hn : TermNamesIn state.terms state.env.names)
    (htEq : TermsForkEq state.terms s₀.t)
    (hrows : EnvRows state.env g.rows)
    (hen : EnvNamesIn g.rows (arenaLen state.env.names))
    (hkeys : FlushNameKeysOK state.env)
    (hsnap : EnvSnapshotOf state.env s₀.env)
    (hst : StorePhysOK state.store state.terms.scope state.env.names)
    (hpool : StorePoolEntryOK s₀ g.rows state.store)
    (hcp : term.Terms.checkpoint state.terms = .ok state.base)
    (hjobs : ∀ j ∈ state.jobs.val, ContextNamesIn j.context state.env.names ∧
      DeclNamesIn (arenaLen state.env.names) j.decl ∧
      j.decl.ty.val < termLen state.terms.scope ∧
      ∀ v, j.value = some v → v.val < termLen state.terms.scope)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : pureSessionProgram.closures.catchRun .workerCursor (state, prog, ()) q =
      .ok (((r, st', covered), prog'), [])) :
    StorePhysOK st' s₀.t.scope state.env.names ∧
    StorePoolEntryOK s₀ g.rows st' ∧
    CoveredJobsCheckedP o s₀ g.rows state.env state.jobs.val state.order.val covered.val ∧
    (∀ idx err, r = .Err (idx, err) → ErrorPhysOK err state.env.names) := by
  sorry

/-- frame §4, plan §4 row 5: `worker_run_phys_sound` for the generated `catch_worker` closure of the shared worker (`catchRun .workerShared`), run on a legal cursor. A caught worker run is this run (`catchOk`). -/
theorem worker_catch_shared_soundP
    {o : Option InputId} {q : Cursor pureSignature}
    {s₀ : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {state : parse.WorkerState parse.Shared}
    {prog prog' : parse.Progress}
    {r : core.result.Result Unit (Usize × error_ast.Error error.Diagnostic)}
    {st' : nbe.Store}
    {covered : alloc.vec.Vec (Usize × Usize)}
    (hrep : Rep s₀ k g ctr)
    (hjobsSub : ∀ j ∈ state.jobs.val, j ∈ s₀.jobs.val)
    (ht : TermsPhysOK state.terms)
    (hn : TermNamesIn state.terms state.env.names)
    (htEq : TermsForkEq state.terms s₀.t)
    (hrows : EnvRows state.env g.rows)
    (hen : EnvNamesIn g.rows (arenaLen state.env.names))
    (hkeys : FlushNameKeysOK state.env)
    (hsnap : EnvSnapshotOf state.env s₀.env)
    (hst : StorePhysOK state.store state.terms.scope state.env.names)
    (hpool : StorePoolEntryOK s₀ g.rows state.store)
    (hcp : term.Terms.checkpoint state.terms = .ok state.base)
    (hjobs : ∀ j ∈ state.jobs.val, ContextNamesIn j.context state.env.names ∧
      DeclNamesIn (arenaLen state.env.names) j.decl ∧
      j.decl.ty.val < termLen state.terms.scope ∧
      ∀ v, j.value = some v → v.val < termLen state.terms.scope)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : pureSessionProgram.closures.catchRun .workerShared (state, prog, ()) q =
      .ok (((r, st', covered), prog'), [])) :
    StorePhysOK st' s₀.t.scope state.env.names ∧
    StorePoolEntryOK s₀ g.rows st' ∧
    CoveredJobsCheckedP o s₀ g.rows state.env state.jobs.val state.order.val covered.val ∧
    (∀ idx err, r = .Err (idx, err) → ErrorPhysOK err state.env.names) := by
  sorry

/-- rep §4, frame §4, plan §4 row 5: the work `dispatch_batch` hands out runs to a checked outcome on every legal run
(the generated `Work.run` enters `worker_entry`, whose caught run is the worker closure's, `worker_catch_*_soundP`). -/
theorem work_run_soundP {o : Option InputId} {s₀ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {batch : parse.Batch} {work : parse.Work}
    (hrep : Rep s₀ k g ctr) (hready : WorkReady s₀ g batch work) :
    WorkRunsOK o s₀ g.rows batch work := by
  sorry

/-! ### Dispatch, settlement and recheck -/

/-- frame §4: a run of a generated catch closure (the two workers' and `recheck_run`'s) records and consumes no
handle: those closures reach no dispatch or wait. A settlement step uses it across a `catchOk` reply. -/
theorem catchRun_handles {o : Option InputId} {k : CatchKind} {a : k.Arg} {q : Cursor pureSignature}
    {σ σ' : ReplyState} {res : k.OkVal} {out' : parse.Progress}
    (hq : SimpleReplies pureSessionProgram.closures o σ q σ')
    (hrun : pureSessionProgram.closures.catchRun k a q = .ok ((res, out'), [])) :
    σ'.handles = σ.handles := by
  sorry

/-- frame §4, plan §4 row 5: `recheck_run_phys_frame` for the body run on a legal cursor. -/
theorem recheck_run_phys_frameP
    {o : Option InputId} {q : Cursor pureSignature}
    {s₀ : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {state : parse.RecheckState}
    {prog prog' : parse.Progress}
    {oerr : Option (Usize × error_ast.Error error.Diagnostic)}
    {st' : nbe.Store}
    (hrep : Rep s₀ k g ctr)
    (hjobsSub : ∀ j ∈ state.batch.jobs.val, j ∈ s₀.jobs.val)
    (ht : TermsPhysOK state.terms)
    (hn : TermNamesIn state.terms state.batch.env.names)
    (htEq : TermsForkEq state.terms s₀.t)
    (hrows : EnvRows state.batch.env g.rows)
    (hen : EnvNamesIn g.rows (arenaLen state.batch.env.names))
    (hkeys : FlushNameKeysOK state.batch.env)
    (hsnap : EnvSnapshotOf state.batch.env s₀.env)
    (hst : StorePhysOK state.store state.terms.scope state.batch.env.names)
    (hpool : StorePoolEntryOK s₀ g.rows state.store)
    (hcp : term.Terms.checkpoint state.terms = .ok state.base)
    (hjobs : ∀ j ∈ state.batch.jobs.val, ContextNamesIn j.context state.batch.env.names ∧
      DeclNamesIn (arenaLen state.batch.env.names) j.decl ∧
      j.decl.ty.val < termLen state.terms.scope ∧
      ∀ v, j.value = some v → v.val < termLen state.terms.scope)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.recheck_run state prog) q = .ok ((oerr, st'), prog')) :
    StorePhysOK st' s₀.t.scope state.batch.env.names ∧
    StorePoolEntryOK s₀ g.rows st' ∧
    (∀ idx err, oerr = some (idx, err) → ErrorPhysOK err state.batch.env.names) := by
  sorry
/-- frame §4, plan §4 row 5: `recheck_phys_frame` for the body run on replies that obey the simple host's rules; a caught run is the generated `recheck_run` closure's run (`catchOk`). -/
theorem recheck_phys_frameP
    {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s₀ s s' : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {batch : parse.Batch}
    {seen : Slice Bool}
    {before : Usize}
    {oerr : Option (error_ast.Error error.Diagnostic)}
    (hact : BatchActiveP s₀ k g ctr batch s 0)
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.recheck s batch seen before) used rest (oerr, s')) :
    BatchActiveP s₀ k g ctr batch s' 0 ∧
    (∀ err, oerr = some err → ErrorPhysOK err batch.env.names) := by
  sorry
/-- rep §4, frame §4, plan §4 row 5: `dispatch_batch_phys_frame` for the body run on replies that obey the simple host's rules. Each dispatched handle is recorded in the final reply state, and every work recorded with it delivers a checked outcome on every legal run (`WorkRunsOK`); this replaces the worker contracts. -/
theorem dispatch_batch_phys_frameP
    {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s₀ s' : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {storeBudget : Usize × Usize}
    {useNsLex : Bool}
    {r : core.result.Result (alloc.vec.Vec parse.Dispatched × parse.Batch)
      (error_ast.Error error.Diagnostic)}
    (hrep : Rep s₀ k g ctr)
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.dispatch_batch { s₀ with transaction_failed := true } storeBudget useNsLex) used rest (r, s')) :
    ArenasExtend s₀ s' ∧ ArenasExtend s' s₀ ∧
    s'.transaction_failed = true ∧
    (∀ dispatched batch, r = .Ok (dispatched, batch) →
      BatchActiveP s₀ k g ctr batch s' dispatched.val.length ∧
      ∀ d ∈ dispatched.val, (∃ work, (d.handle, work) ∈ σ'.handles) ∧
        ∀ work, (d.handle, work) ∈ σ'.handles → WorkRunsOK o s₀ g.rows batch work) ∧
    (∀ err, r = .Err err →
      IndFailCore s₀ k g ctr { s' with transaction_failed := false }) := by
  sorry
/-- frame §4, plan §4 row 5: `join_abandoned_frame` for the body run on replies that obey the simple host's rules; every work recorded with a handle it waits on delivers a checked outcome (`hreg`). -/
theorem join_abandoned_frameP
    {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s₀ s s' : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {batch : parse.Batch}
    {dispatched : alloc.vec.Vec parse.Dispatched}
    (hact : BatchActiveP s₀ k g ctr batch s dispatched.val.length)
    (hreg : ∀ d ∈ dispatched.val, ∀ work, (d.handle, work) ∈ σ.handles → WorkRunsOK o s₀ g.rows batch work)
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.join_abandoned s dispatched) used rest s') :
    BatchActiveP s₀ k g ctr batch s' 0 := by
  sorry
/-- rep §4, frame §4, plan §4 row 5: `settle_batch_loop_phys_and_coverage` for the body run on replies that obey the simple host's rules; a successful wait returns the outcome of the recorded work's run (`waitOk`). -/
theorem settle_batch_loop_phys_and_coverageP
    {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s₀ s s' : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {iter : alloc.vec.into_iter.IntoIter parse.Dispatched}
    {batch : parse.Batch}
    {seen seen' : alloc.vec.Vec Bool}
    {covCount covCount' : Usize}
    {covOk covOk' : Bool}
    {earliest earliest' panic1 panic1' : Option (Usize × error_ast.Error error.Diagnostic)}
    (hact : BatchActiveP s₀ k g ctr batch s iter.val.length)
    (hseenLen : seen.val.length = batch.jobs.val.length)
    (hseen : ∀ (j : Nat) (job : parse.Job),
      seen.val[j]? = some true → batch.jobs.val[j]? = some job →
      JobCheckedOKP o s₀ g.rows batch.env job)
    (hfailErr : (∀ idx err, earliest = some (idx, err) → ErrorPhysOK err batch.env.names) ∧
      (∀ idx err, panic1 = some (idx, err) → ErrorPhysOK err batch.env.names))
    (hreg : ∀ d ∈ iter.val, ∀ work, (d.handle, work) ∈ σ.handles → WorkRunsOK o s₀ g.rows batch work)
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.settle_batch_loop iter s batch seen covCount covOk earliest panic1) used rest (s', seen', covCount', covOk', earliest', panic1')) :
    BatchActiveP s₀ k g ctr batch s' 0 ∧
    seen'.val.length = batch.jobs.val.length ∧
    (∀ (j : Nat) (job : parse.Job),
      seen'.val[j]? = some true → batch.jobs.val[j]? = some job →
      JobCheckedOKP o s₀ g.rows batch.env job) ∧
    (∀ idx err, earliest' = some (idx, err) → ErrorPhysOK err batch.env.names) ∧
    (∀ idx err, panic1' = some (idx, err) → ErrorPhysOK err batch.env.names) := by
  sorry
/-- frame §4, plan §4 row 5: `settle_batch_phys_frame` for the body run on replies that obey the simple host's rules. -/
theorem settle_batch_phys_frameP
    {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s₀ s s' : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {dispatched : alloc.vec.Vec parse.Dispatched}
    {batch : parse.Batch}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hact : BatchActiveP s₀ k g ctr batch s dispatched.val.length)
    (hreg : ∀ d ∈ dispatched.val, ∀ work, (d.handle, work) ∈ σ.handles → WorkRunsOK o s₀ g.rows batch work)
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.settle_batch s dispatched batch) used rest (r, s')) :
    ArenasExtend s₀ s' ∧
    s'.transaction_failed = true ∧
    IndFailCore s₀ k g ctr { s' with transaction_failed := false } := by
  sorry
/-- rep §4, plan §4 row 5: `settle_batch_coverage_ok` for the body run on replies that obey the simple host's rules. -/
theorem settle_batch_coverage_okP
    {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s₀ s s' : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {dispatched : alloc.vec.Vec parse.Dispatched}
    {batch : parse.Batch}
    (hact : BatchActiveP s₀ k g ctr batch s dispatched.val.length)
    (hreg : ∀ d ∈ dispatched.val, ∀ work, (d.handle, work) ∈ σ.handles → WorkRunsOK o s₀ g.rows batch work)
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.settle_batch s dispatched batch) used rest (.Ok (), s')) :
    ∀ (j : Nat) (job : parse.Job), batch.jobs.val[j]? = some job →
      JobCheckedOKP o s₀ g.rows batch.env job := by
  sorry
/-- rep §4, plan §4 row 5: `settle_batch_sound` for the body run on replies that obey the simple host's rules. -/
theorem settle_batch_soundP
    {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s₀ s s' : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {dispatched : alloc.vec.Vec parse.Dispatched}
    {batch : parse.Batch}
    (hinv : Model.Inv k)
    (hact : BatchActiveP s₀ k g ctr batch s dispatched.val.length)
    (hreg : ∀ d ∈ dispatched.val, ∀ work, (d.handle, work) ∈ σ.handles → WorkRunsOK o s₀ g.rows batch work)
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.settle_batch s dispatched batch) used rest (.Ok (), s')) :
    k.FlushOK ∧ ArenasExtend s₀ s' ∧ ArenasExtend s' s₀ ∧
    s'.jobs.val = [] ∧
    Rep { s' with transaction_failed := false } k.flushed g ctr := by
  sorry
/-! ### The flush -/

/-- rep §4, frame §4, plan §4 row 5: `check_queued_with_order_sim` for the body run on replies that obey the simple host's rules from a state without handles. -/
theorem check_queued_with_order_simP
    {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s s' : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {store_budget : Usize × Usize}
    {use_ns_lex : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr)
    (hinv : Model.Inv k)
    (hσ : σ.handles = [])
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.check_queued_with_order s store_budget use_ns_lex) used rest (r, s')) :
    ArenasExtend s s' ∧
    (r = .Ok () → k.FlushOK ∧ ArenasExtend s' s ∧ Rep s' k.flushed g ctr ∧ s'.jobs.val = []) ∧
    (∀ err, r = .Err err → IndFailCore s k g ctr s') := by
  sorry
/-- rep §4, plan §4 row 5: `flush_with_order_sim` for the body run on replies that obey the simple host's rules from a state without handles. -/
theorem flush_with_order_simP
    {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s s' : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {use_ns_lex : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr)
    (hinv : Model.Inv k)
    (hσ : σ.handles = [])
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.flush_with_order s use_ns_lex) used rest (r, s')) :
    ∃ k' g',
      Model.Step k .flush (match r with | .Ok _ => .ok | .Err _ => .err) k' ∧
      ArenasExtend s s' ∧
      (r = .Ok () → k' = k.flushed ∧ g' = g ∧ ArenasExtend s' s ∧
        s'.jobs.val = [] ∧ Rep s' k' g ctr) ∧
      (∀ err, r = .Err err → k' = { k with failed := true } ∧ g'.marks = g.marks ∧ RepFailed s' k' g' ctr) := by
  sorry

/-! ### Checkpoint and rollback -/

/-- rep §2, plan §4 row 5: `rep_checkpoint_ok` for the body run of `checkpoint_after_flush` on a legal cursor (it reaches capacity sites, so it has no source equation). -/
theorem rep_checkpoint_okP
    {o : Option InputId} {q : Cursor pureSignature}
    {s s' : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {owner : Option U64}
    {cp : parse.transaction.Checkpoint}
    {tid : TokenId}
    (hrep : Rep s k g ctr)
    (hquiesc : s.jobs.val = [])
    (hown : ctr < cp.owner.val)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint_after_flush s owner) q = .ok (.Ok cp, s')) :
    ∃ (e0 : env.Environment),
      let m : SavedMark := ⟨s', cp, tid, e0, g.rows⟩
      let k' : Model.K := { k with marks := k.entries.length :: k.marks }
      let g' : RepGhost := { g with marks := m :: g.marks }
      owner = some cp.owner ∧ Rep s' k' g' cp.owner.val ∧ ArenasExtend s s' ∧ ArenasExtend s' s := by
  sorry

/-- rep §2, plan §4 row 5: a refused `checkpoint_after_flush` on a represented, quiescent input, run on a legal cursor.
The identities may be exhausted (an early refusal) or `env.begin_transaction` may refuse after `t.freeze`; either way
the input stays represented with the same model state and ghost. -/
theorem rep_checkpoint_after_flush_errP
    {o : Option InputId} {q : Cursor pureSignature}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {owner : Option U64} {err : error_ast.Error error.Diagnostic}
    (hrep : Rep s k g ctr)
    (hquiesc : s.jobs.val = [])
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint_after_flush s owner) q =
      .ok (.Err err, s')) :
    Rep s' k g ctr ∧ ArenasExtend s s' := by
  sorry

/-- rep §2, plan §4 row 5: `rep_rollback_owned` for the rollback body run on a legal cursor (it reaches capacity sites). -/
theorem rep_rollback_ownedP
    {o : Option InputId} {q : Cursor pureSignature}
    {s s' : parse.Input}
    {k : Model.K}
    {m : SavedMark}
    {rest : List SavedMark}
    {rows : U32 → Option env.Decl}
    {ctr : Nat}
    {cut : Nat}
    {krest : List Nat}
    (hp : RepPhysFailed s rows)
    (hm : RepMarks s { k with marks := cut :: krest } ⟨rows, m :: rest⟩ ctr)
    (hc : RepCachesFailed s)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.rollback s m.cp) q = .ok (.Ok (), s')) :
    Rep s' ⟨k.entries.take cut, krest, false⟩ ⟨m.rowsC, rest⟩ ctr ∧
    ArenasExtend m.inpC s' ∧ ArenasExtend s' m.inpC := by
  sorry

/-- rep §2, plan §4 row 5: `rep_rollback_wrong_owner` for the rollback body run on a legal cursor. -/
theorem rep_rollback_wrong_ownerP
    {o : Option InputId} {q : Cursor pureSignature}
    {s s' : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {cp : parse.transaction.Checkpoint}
    {err : error_ast.Error error.Diagnostic}
    (hm : RepMarks s k g ctr)
    (hnot : ∀ m rest, g.marks = m :: rest → m.cp.owner ≠ cp.owner)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.rollback s cp) q = .ok (.Err err, s')) :
    s' = s := by
  sorry

/-- rep §2, rep §4, end §1.3 (A): `release_checking_memory` on a represented or failed input, run on a legal cursor
(it reaches page reads and the page-cache trim, so it has no source equation). A refusal returns the input; a
successful run releases the pooled stores' values and trims decoded pages, keeping the model state, the ghost and the
arenas both ways. -/
theorem rep_release_checking_memoryP {o : Option InputId} {q : Cursor pureSignature}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : if k.failed then RepFailed s k g ctr else Rep s k g ctr)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.Input.release_checking_memory s) q = .ok (r, s')) :
    (if k.failed then RepFailed s' k g ctr else Rep s' k g ctr) ∧
      ArenasExtend s s' ∧ ArenasExtend s' s := by
  sorry

/-! ### The queries -/

/-- m1a §6.5, plan §4 row 5: `query_loop_sim` for the query loop's body run on a legal cursor. -/
theorem query_loop_simP
    {o : Option InputId} {qc : Cursor pureSignature}
    {s s' : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {params : alloc.vec.Vec U32}
    {q : parse.query.Query}
    {n : Usize}
    {st : nbe.Store}
    {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    {ps : List Model.Name}
    (hrep : Rep s k g ctr)
    (hinv : Model.Inv k)
    (hquiesc : s.jobs.val = [])
    (hps : List.Forall₂ (DenotesName s) params.val ps)
    (hnd : ps.Nodup)
    (hst : StorePhysOK st s.t.scope s.env.names)
    (hhold : HolderOK s.t s.env st.verdict_known st.native)
    {kn : nbe.Known}
    (hkn : nbe.Known.new s.env synthetic.Context.LIVE = .ok kn)
    (hkr : KnownResolutions s.env synthetic.Context.LIVE kn)
    (hstate : QueryState g.rows s.env kn s.t st)
    (hq : match q with
      | .Whnf e | .Infer e => e.val < termLen s.t.scope
      | .DefEq a b => a.val < termLen s.t.scope ∧ b.val < termLen s.t.scope)
    (hnoFree : match q with
      | .Whnf e | .Infer e => scope_backend.Storage.has_free_at s.t.scope e = .ok false
      | .DefEq a b =>
          scope_backend.Storage.has_free_at s.t.scope a = .ok false ∧
          scope_backend.Storage.has_free_at s.t.scope b = .ok false)
    (hlit : match q with
      | .Whnf e | .Infer e =>
          HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) e → s.string_package = true
      | .DefEq a b =>
          (HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) a ∨
           HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) b) → s.string_package = true)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) qc)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.query.Input.query_loop0_loop0 s params q n st) qc = .ok (r, s')) :
    Rep s' k g ctr ∧ ArenasExtend s s' ∧ s'.env = s.env ∧
    (∀ res, r = .Ok (.Term res) → res.val < termLen s'.t.scope) ∧
    (∀ ans, r = .Ok ans → ∀ (mq : Model.Query) (mans : Model.QueryAnswer),
      (match q, mq with
        | .Whnf e, .whnf ps' tm m => ps' = ps ∧ DenotesTerm s e tm ∧ m = n.val
        | .Infer e, .infer ps' tm m => ps' = ps ∧ DenotesTerm s e tm ∧ m = n.val
        | .DefEq a b, .defEq ps' ta tb m =>
            ps' = ps ∧ DenotesTerm s a ta ∧ DenotesTerm s b tb ∧ m = n.val
        | _, _ => False) →
      (match ans, mans with
        | .Term e, .term tm => DenotesTerm s' e tm
        | .DefEq b, .flag b' => b = b'
        | _, _ => False) →
      Model.Answers k.entries mq mans) := by
  sorry

/-- m1a §6.5: what a `query` run from `s` to `s'` with result `r` establishes: on an answer, the parameters and the
query's operands denote a model query whose answer the result denotes, and the model steps to it; on a refusal, the
model refuses, poisoned or not. The saved marks are unchanged. -/
def QuerySimPost (s : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat) (params : alloc.vec.Vec U32)
    (qry : parse.query.Query) (n : Usize)
    (r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)) (s' : parse.Input) : Prop :=
  ∃ k' g',
    g'.marks = g.marks ∧ ArenasExtend s s' ∧
    (∀ ans, r = .Ok ans →
      ∃ (ps : List Model.Name) (mq : Model.Query) (mans : Model.QueryAnswer),
        List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
        (match qry, mq with
          | .Whnf e, .whnf ps' tm m => ps' = ps ∧ DenotesTerm s' e tm ∧ m = n.val
          | .Infer e, .infer ps' tm m => ps' = ps ∧ DenotesTerm s' e tm ∧ m = n.val
          | .DefEq a b, .defEq ps' ta tb m =>
              ps' = ps ∧ DenotesTerm s' a ta ∧ DenotesTerm s' b tb ∧ m = n.val
          | _, _ => False) ∧
        (match ans, mans with
          | .Term e, .term tm => DenotesTerm s' e tm
          | .DefEq b, .flag b' => b = b'
          | _, _ => False) ∧
        Model.Step k (.query mq) (.answer mans) k' ∧
        Rep s' k' g' ctr) ∧
    (∀ err, r = .Err err →
      (∃ q, Model.Step k (.query q) .err k') ∧
      (k'.failed = false → Rep s' k' g' ctr) ∧
      (k'.failed = true → RepFailed s' k' g' ctr))

/-- m1a §6.5, rep §4, plan §4 row 5: a query on a represented input, run on replies that obey the simple host's rules
from a state without handles. The body validates the parameters and operands, flushes (`flush_with_order_simP`
through the nested run), checks the parameters for duplicates and runs the query loop (`query_loop_simP`). -/
theorem query_simP {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {qry : parse.query.Query} {n : Usize}
    {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hσ : σ.handles = [])
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.query.Input.query s params qry n) used rest (r, s')) :
    QuerySimPost s k g ctr params qry n r s' := by
  sorry

end Layered.Stateful
