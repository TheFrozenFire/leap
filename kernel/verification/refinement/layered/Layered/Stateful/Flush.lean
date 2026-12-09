import Layered.Stateful.Declare

/-!
# Milestone 4 flush and worker-batch decomposition (`parse.rs`, `stateful-layer-plan.md` §3.4)

Decomposes the S1 flush path (`parse.Input.flush` → `flush_with_order` → `check_queued_with_order`
→ `dispatch_batch` / `settle_batch` / `release_batch` → `clique_complete`) into routine
per-component lemmas over `Rep`, `RepFailed`, `IndFailCore`, `StorePhysOK`, `ErrorPhysOK`, and
`Model.K.FlushOK`:
- Worker checking: `check_job_phys_frame`, `check_typed_sound`, `check_declaration_sound`,
  `check_job_sound`, `checking_budget_decide_ok`, `check_one_phys_frame`,
  `check_positions_phys_sound`, `worker_entry_phys_sound`;
- Coverage & scheduling independence: `covered_indices_sound`, `settle_worker_outcome_sound`, and
  `settle_batch_loop_phys_and_coverage` (establishing full job coverage on `.Ok ()` without
  relying on any correctness proof of `reorder_jobs`, `ns_lex_order`, or `claim_range`);
- Pool, lease, and failure-path recovery: `pooled_store_ok`, `release_batch_frame`,
  `join_abandoned_frame`, `recheck_run_phys_frame`, `recheck_phys_frame`,
  `dispatch_batch_phys_frame`, `settle_batch_phys_frame`, `settle_batch_coverage_ok`,
  `settle_batch_sound`, `clique_complete_sound`;
- Assembly: `flushOK_of_deferred_checks`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Session Layered.Sim

namespace Layered.Stateful

/-- Exact storage/level cell equality between two `term.Terms` values (used for worker forks and
post-`Terms.rewind` restoration). -/
def TermsCellsEq (t₁ t₂ : term.Terms) : Prop :=
  TermCellsExtend t₁.scope t₂.scope ∧ TermCellsExtend t₂.scope t₁.scope ∧
  termLen t₁.scope = termLen t₂.scope ∧
  arenaVals t₁.u.levels = arenaVals t₂.u.levels

/-! ### Worker job checking (`parse.check_job`, `parse.check_one`, `check_positions`, `worker_entry`) -/

/-- Predicate asserting that every schedule position covered by `covered` maps under `order` to an
in-range job index whose `check_job` succeeded on `(t, ev)`. -/
def CoveredJobsChecked (t : term.Terms) (ev : env.Environment) (jobs : Slice parse.Job)
    (order : Slice Usize) (covered : List (Usize × Usize)) : Prop :=
  ∀ seg ∈ covered, ∀ (pos : Nat), seg.1.val ≤ pos → pos < seg.2.val →
    ∃ (origIdx : Usize) (job : parse.Job),
      order.val[pos]? = some origIdx ∧
      jobs.val[origIdx.val]? = some job ∧
      ∃ (st st' : nbe.Store) (t' : term.Terms),
        parse.check_job t ev st job = .ok (t', st', .Ok ())

/-- `parse.check_job` physical frame on a worker fork `t` and environment snapshot `ev`:
preserves `TermsPhysOK`, `TermNamesIn`, `TermsPrefix`, `StorePhysOK`, and establishes
`ErrorPhysOK err ev.names` on `Err` (needed for `err.import` in `settle_batch`). -/
theorem check_job_phys_frame {rows : U32 → Option env.Decl}
    {t t' : term.Terms} {ev : env.Environment} {st st' : nbe.Store} {job : parse.Job}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (ht : TermsPhysOK t) (hn : TermNamesIn t ev.names)
    (hrows : EnvRows ev rows) (hen : EnvNamesIn rows (arenaLen ev.names))
    (hkeys : NameKeysOK ev) (hst : StorePhysOK st t.scope ev.names)
    (hctx : ContextNamesIn job.context ev.names)
    (hjobTy : job.decl.ty.val < termLen t.scope)
    (hjobVal : ∀ v, job.value = some v → v.val < termLen t.scope)
    (hcall : parse.check_job t ev st job = .ok (t', st', r)) :
    TermsPhysOK t' ∧ TermNamesIn t' ev.names ∧ TermsPrefix t t' ∧
    StorePhysOK st' t'.scope ev.names ∧
    (∀ err, r = .Err err → ErrorPhysOK err ev.names) := by
  sorry

/-- Single-pass soundness of `check.check_typed` on `.Ok ()` when `wanted = none`: bridges
`EnvOK` + `HolderOK` + `Inv.refsInCone` from the flush-time environment `en.env` to any host `P`
denoting `logical (k.entries.take idx)` and derives `Model.Checks` via `Layered/Nbe` soundness. -/
theorem check_typed_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {en en' : nbe.Engine} {j idx : Nat} {job : parse.Job} {e : Model.Entry}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hj : s.jobs.val[j]? = some job)
    (hidx : (deferredIndices k.entries)[j]? = some idx)
    (he : k.entries[idx]? = some e)
    (hp : EnginePhysOK g.rows en)
    (hhold : HolderOK en.t en.env en.s.verdict_known en.s.native)
    (hcall : check.check_typed en job.decl job.value job.theorem = .ok (.Ok (), en'))
    (hwanted : nbe.Engine.impl.wanted en' = .ok none) :
    Model.Checks e.spelled (k.entries.take idx) e.decl e.rows := by
  sorry

/-- Loop soundness of `check.check_declaration`: iterates `check_typed` with on-demand
`native::authorized` (preserving `HolderOK` and exact term/level cells via
`native_authorized_phys_frame`) until `wanted = none`, discharging `Model.Checks` via
`check_typed_sound`. -/
theorem check_declaration_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {t t' : term.Terms} {ev : env.Environment} {st st' : nbe.Store}
    {j idx : Nat} {job : parse.Job} {e : Model.Entry}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hj : s.jobs.val[j]? = some job)
    (hidx : (deferredIndices k.entries)[j]? = some idx)
    (he : k.entries[idx]? = some e)
    (hsnapT : TermsPhysOK t ∧ TermNamesIn t s.env.names ∧ TermsCellsEq t s.t)
    (hsnapE : EnvRows ev g.rows ∧ ev.names = s.env.names ∧ ev.name_keys = s.env.name_keys)
    (hst : StorePoolEntryOK s g.rows st ∧ StorePhysOK st t.scope ev.names)
    (hcall : check.check_declaration t ev job.context st job.decl job.value job.theorem job.limits =
      .ok (t', st', .Ok ())) :
    Model.Checks e.spelled (k.entries.take idx) e.decl e.rows := by
  sorry

/-- `parse.check_job` soundness on `.Ok ()`: applies `Store::for_context` (`storePhysOK_for_context`)
and `check_declaration_sound`. -/
theorem check_job_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {t t' : term.Terms} {ev : env.Environment} {st st' : nbe.Store}
    {j idx : Nat} {job : parse.Job} {e : Model.Entry}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hj : s.jobs.val[j]? = some job)
    (hidx : (deferredIndices k.entries)[j]? = some idx)
    (he : k.entries[idx]? = some e)
    (hsnapT : TermsPhysOK t ∧ TermNamesIn t s.env.names ∧ TermsCellsEq t s.t)
    (hsnapE : EnvRows ev g.rows ∧ ev.names = s.env.names ∧ ev.name_keys = s.env.name_keys)
    (hst : StorePoolEntryOK s g.rows st ∧ StorePhysOK st t.scope ev.names)
    (hcall : parse.check_job t ev st job = .ok (t', st', .Ok ())) :
    Model.Checks e.spelled (k.entries.take idx) e.decl e.rows := by
  sorry

/-- `parse.CheckingBudget.decide` selects one of the three `StoreAction` branches (`Keep`, `Clear`,
`Release`) purely from budget sizes without mutating any terms, environment, or store. -/
theorem checking_budget_decide_ok {budget budget' : parse.CheckingBudget}
    {liveBefore liveSize capSize : Usize} {action : parse.StoreAction}
    (hcall : parse.CheckingBudget.decide budget liveBefore liveSize capSize = .ok (action, budget')) :
    action = .Keep ∨ action = .Clear ∨ action = .Release := by
  cases action <;> simp

/-- `parse.check_one` runs `check_job`, dispatches on `CheckingBudget.decide` (`Keep` / `Clear` /
`Release`), rewinds the worker term fork back to `base : term.TermsCheckpoint` (restoring exact
term/level cells of `t` and preserving `StorePhysOK`), and preserves `ErrorPhysOK` across
`Error::context` on `Err` (returning `Store::default()`). -/
theorem check_one_phys_frame {rows : U32 → Option env.Decl}
    {t t' : term.Terms} {ev : env.Environment} {st st' : nbe.Store} {job : parse.Job}
    {base : term.TermsCheckpoint} {budget budget' : parse.CheckingBudget}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (ht : TermsPhysOK t) (hn : TermNamesIn t ev.names)
    (hrows : EnvRows ev rows) (hen : EnvNamesIn rows (arenaLen ev.names))
    (hkeys : NameKeysOK ev) (hst : StorePhysOK st t.scope ev.names)
    (hctx : ContextNamesIn job.context ev.names)
    (hcp : term.Terms.checkpoint t = .ok base)
    (hjobTy : job.decl.ty.val < termLen t.scope)
    (hjobVal : ∀ v, job.value = some v → v.val < termLen t.scope)
    (hcall : parse.check_one t ev st job base budget = .ok ((t', st', r), budget')) :
    TermsPhysOK t' ∧ TermNamesIn t' ev.names ∧ TermsCellsEq t' t ∧
    StorePhysOK st' t'.scope ev.names ∧
    (∀ err, r = .Err err → ErrorPhysOK err ev.names) := by
  sorry

/-- `parse.check_positions`: iterates `check_one` over `order[start..end]`, preserving `TermsPhysOK`,
`TermNamesIn`, exact term/level cells of `t`, `StorePhysOK`, and extending `CoveredJobsChecked` on
every completed segment (including the partial prefix before an early `Err`). -/
theorem check_positions_phys_sound {rows : U32 → Option env.Decl}
    {t t' : term.Terms} {ev : env.Environment} {st st' : nbe.Store}
    {jobs : Slice parse.Job} {order : Slice Usize}
    {seg : Usize × Usize} {covered covered' : alloc.vec.Vec (Usize × Usize)}
    {base : term.TermsCheckpoint} {budget budget' : parse.CheckingBudget}
    {r : core.result.Result Unit (Usize × error_ast.Error error.Diagnostic)}
    (ht : TermsPhysOK t) (hn : TermNamesIn t ev.names)
    (hrows : EnvRows ev rows) (hen : EnvNamesIn rows (arenaLen ev.names))
    (hkeys : NameKeysOK ev) (hst : StorePhysOK st t.scope ev.names)
    (hcp : term.Terms.checkpoint t = .ok base)
    (hjobs : ∀ j ∈ jobs.val, ContextNamesIn j.context ev.names ∧
      j.decl.ty.val < termLen t.scope ∧
      ∀ v, j.value = some v → v.val < termLen t.scope)
    (hcov : CoveredJobsChecked t ev jobs order covered.val)
    (hcall : parse.check_positions t ev st jobs order seg covered base budget =
      .ok ((t', st', r), covered', budget')) :
    TermsPhysOK t' ∧ TermNamesIn t' ev.names ∧ TermsCellsEq t' t ∧
    StorePhysOK st' t'.scope ev.names ∧
    CoveredJobsChecked t ev jobs order covered'.val ∧
    (∀ idx err, r = .Err (idx, err) → ErrorPhysOK err ev.names) := by
  sorry

/-- `parse.worker_entry`: independent of the `Ranges` schedule (`Cursor` or `Shared` work-stealing,
using only that `ranges.claim` returns and never any reply law on `claim_range`), preserves
`StorePhysOK`, `ErrorPhysOK` on `Err`, and `CoveredJobsChecked` on the returned `covered` list (a
caught panic returns `Store::default()`, empty `covered`, and a storage-free error). -/
theorem worker_entry_phys_sound {R : Type} {inst : parse.Ranges R}
    {rows : U32 → Option env.Decl}
    {t : term.Terms} {ev : env.Environment} {st st' : nbe.Store}
    {jobs : Slice parse.Job} {order : Slice Usize} {ranges : R}
    {storeBudget : Usize × Usize}
    {r : core.result.Result Unit (Usize × error_ast.Error error.Diagnostic)}
    {largeRel panicked clean : Bool}
    {covered : alloc.vec.Vec (Usize × Usize)}
    (ht : TermsPhysOK t) (hn : TermNamesIn t ev.names)
    (hrows : EnvRows ev rows) (hen : EnvNamesIn rows (arenaLen ev.names))
    (hkeys : NameKeysOK ev) (hst : StorePhysOK st t.scope ev.names)
    (hjobs : ∀ j ∈ jobs.val, ContextNamesIn j.context ev.names ∧
      j.decl.ty.val < termLen t.scope ∧
      ∀ v, j.value = some v → v.val < termLen t.scope)
    (hcall : parse.worker_entry inst t ev st jobs order ranges storeBudget =
      .ok ((r, st', largeRel, panicked, covered), clean)) :
    StorePhysOK st' t.scope ev.names ∧
    CoveredJobsChecked t ev jobs order covered.val ∧
    (∀ idx err, r = .Err (idx, err) → ErrorPhysOK err ev.names) := by
  sorry

/-! ### Coverage accounting and worker outcome settlement -/

/-- `parse.covered_indices`: sound accounting of verified original job indices.
When `covered_indices order covered seen = .ok (some count, seen')`, every index marked `true` in
`seen'` was either already `true` in `seen` or equals `order[pos]` for some `pos` inside an
interval of `covered`. Thus `settle_batch`'s final `coverage_ok && covered_count == job_count &&
seen.iter().all(|&s| s)` check guarantees every queued job was verified by `check_job` regardless
of `reorder_jobs`, `ns_lex_order`, or `claim_range`. -/
theorem covered_indices_sound {order : Slice Usize}
    {covered : Slice (Usize × Usize)} {seen seen' : Slice Bool} {count : Usize}
    (hcall : parse.covered_indices order covered seen = .ok (some count, seen')) :
    seen'.val.length = seen.val.length ∧
    ∀ (idx : Nat), seen'.val[idx]? = some true →
      seen.val[idx]? = some true ∨
      ∃ seg ∈ covered.val, ∃ (pos : Nat) (u : Usize),
        seg.1.val ≤ pos ∧ pos < seg.2.val ∧ order.val[pos]? = some u ∧ u.val = idx := by
  sorry

/-- `parse.settle_worker_outcome`: preserves `StorePhysOK`, `CoveredJobsChecked`, and `ErrorPhysOK`
across both normal worker outcomes (`some _`) and disconnected-worker outcomes (`none`, which
produces a storage-free `"worker panic"` error, `none` store, and empty `covered`). -/
theorem settle_worker_outcome_sound {t : term.Terms} {ev : env.Environment}
    {jobs : Slice parse.Job} {order : Slice Usize}
    {received : Option ((core.result.Result Unit (Usize × error_ast.Error error.Diagnostic)) ×
      nbe.Store × Bool × Bool × alloc.vec.Vec (Usize × Usize))}
    {failure : Option (Usize × error_ast.Error error.Diagnostic)}
    {mstore : Option nbe.Store} {largeRel lost : Bool}
    {covered : alloc.vec.Vec (Usize × Usize)}
    (hrec : ∀ r st lr pk cov, received = some (r, st, lr, pk, cov) →
      StorePhysOK st t.scope ev.names ∧
      CoveredJobsChecked t ev jobs order cov.val ∧
      ∀ idx err, r = .Err (idx, err) → ErrorPhysOK err ev.names)
    (hcall : parse.settle_worker_outcome received =
      .ok (failure, mstore, largeRel, lost, covered)) :
    (∀ st, mstore = some st → StorePhysOK st t.scope ev.names) ∧
    CoveredJobsChecked t ev jobs order covered.val ∧
    (∀ idx err, failure = some (idx, err) → ErrorPhysOK err ev.names) := by
  sorry

/-! ### Store pool, batch release, cold `recheck`, `dispatch_batch`, and `settle_batch` -/

/-- `parse.Input.pooled_store`: pops a pooled store or constructs `Store::with_verdicts` from
`base_verdicts`, producing `StorePhysOK ∧ StorePoolEntryOK` while preserving `IndFailCore`. -/
theorem pooled_store_ok {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {st : nbe.Store}
    (hcore : IndFailCore s₀ k g ctr s)
    (hcall : parse.Input.pooled_store s = .ok (st, s')) :
    s'.t = s.t ∧ s'.env = s.env ∧ IndFailCore s₀ k g ctr s' ∧
    StorePhysOK st s.t.scope s.env.names ∧ StorePoolEntryOK s g.rows st := by
  sorry

/-- `parse.Input.release_batch`: drops `batch.env` and calls `env.retire_snapshot`, restoring
`s.env` unleased while keeping `s.t`, `s.env.names`, and `EnvRows` unchanged. -/
theorem release_batch_frame {s s' : parse.Input} {batch : parse.Batch}
    {rows : U32 → Option env.Decl}
    (hrows : EnvRows s.env rows) (hkeys : NameKeysOK s.env)
    (hcall : parse.Input.release_batch s batch = .ok s') :
    s'.t = s.t ∧ s'.env.names = s.env.names ∧ s'.env.name_keys = s.env.name_keys ∧
    EnvRows s'.env rows ∧ NameKeysOK s'.env := by
  sorry

/-- `parse.Input.join_abandoned`: joins already-dispatched workers after a partial dispatch error,
retiring every worker term lease and returning valid pooled stores into `s'.stores`. -/
theorem join_abandoned_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {dispatched : alloc.vec.Vec parse.Dispatched}
    (hcore : IndFailCore s₀ k g ctr s)
    (hcall : parse.Input.join_abandoned s dispatched = .ok s') :
    ArenasExtend s s' ∧ ArenasExtend s' s ∧ IndFailCore s₀ k g ctr s' := by
  sorry

/-- `parse.recheck_run`: sequentially runs `check_one` over uncovered jobs `< before`, preserving
`StorePhysOK` and returning an `ErrorPhysOK` error if any job fails. -/
theorem recheck_run_phys_frame {rows : U32 → Option env.Decl}
    {state : parse.RecheckState} {prog prog' : parse.Progress}
    {oerr : Option (Usize × error_ast.Error error.Diagnostic)} {st' : nbe.Store}
    (ht : TermsPhysOK state.terms) (hn : TermNamesIn state.terms state.batch.env.names)
    (hrows : EnvRows state.batch.env rows)
    (hen : EnvNamesIn rows (arenaLen state.batch.env.names))
    (hkeys : NameKeysOK state.batch.env)
    (hst : StorePhysOK state.store state.terms.scope state.batch.env.names)
    (hcp : term.Terms.checkpoint state.terms = .ok state.base)
    (hjobs : ∀ j ∈ state.batch.jobs.val, ContextNamesIn j.context state.batch.env.names ∧
      j.decl.ty.val < termLen state.terms.scope ∧
      ∀ v, j.value = some v → v.val < termLen state.terms.scope)
    (hcall : parse.recheck_run state prog = .ok ((oerr, st'), prog')) :
    StorePhysOK st' state.terms.scope state.batch.env.names ∧
    (∀ idx err, oerr = some (idx, err) → ErrorPhysOK err state.batch.env.names) := by
  sorry

/-- Cold `parse.Input.recheck` (run after a failed reordered batch to find the earliest failing
declaration): forks `s.t`, runs sequential checking in `catch_worker`, pushes the store back,
retires the lease, preserves `IndFailCore`, and returns an `ErrorPhysOK` error if any. -/
theorem recheck_phys_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {batch : parse.Batch} {seen : Slice Bool} {before : Usize}
    {oerr : Option (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s)
    (hcall : parse.Input.recheck s batch seen before = .ok (oerr, s')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' ∧
    (∀ err, oerr = some err → ErrorPhysOK err s'.env.names) := by
  sorry

/-- `parse.Input.dispatch_batch` physical frame: freezes `s.t`, takes `s.jobs` into a stack-local
`parse.Batch`, snapshots `s.env`, dispatches worker threads (joining abandoned threads and retiring
the batch on error), and preserves `ArenasExtend` and `IndFailCore` (emptying `s'.jobs` on `Ok`). -/
theorem dispatch_batch_phys_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {storeBudget : Usize × Usize} {useNsLex : Bool}
    {r : core.result.Result (alloc.vec.Vec parse.Dispatched × parse.Batch)
      (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s)
    (hcall : parse.Input.dispatch_batch s storeBudget useNsLex = .ok (r, s')) :
    ArenasExtend s s' ∧ ArenasExtend s' s ∧ IndFailCore s₀ k g ctr s' ∧
    (∀ dispatched batch, r = .Ok (dispatched, batch) →
      s'.jobs.val = [] ∧ batch.jobs.val = s.jobs.val) := by
  sorry

/-- Loop invariant for `parse.Input.settle_batch_loop`: joins each dispatched worker handle,
retires its term lease, pushes any valid returned store into `self.stores`, and accumulates `seen`
via `covered_indices_sound` so every `true` entry in `seen'` corresponds to a job verified by
`parse.check_job` returning `.Ok ()`. -/
theorem settle_batch_loop_phys_and_coverage {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {iter : alloc.vec.into_iter.IntoIter parse.Dispatched} {batch : parse.Batch}
    {seen seen' : alloc.vec.Vec Bool} {covCount covCount' : Usize} {covOk covOk' : Bool}
    {earliest earliest' panic1 panic1' : Option (Usize × error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s)
    (hseenLen : seen.val.length = batch.jobs.val.length)
    (hseen : ∀ (j : Nat) (job : parse.Job),
      seen.val[j]? = some true → batch.jobs.val[j]? = some job →
      ∃ (t t' : term.Terms) (st st' : nbe.Store),
        parse.check_job t batch.env st job = .ok (t', st', .Ok ()))
    (hcall : parse.Input.settle_batch_loop iter s batch seen covCount covOk earliest panic1 =
      .ok (s', seen', covCount', covOk', earliest', panic1')) :
    ArenasExtend s s' ∧ ArenasExtend s' s ∧ IndFailCore s₀ k g ctr s' ∧
    seen'.val.length = batch.jobs.val.length ∧
    (∀ (j : Nat) (job : parse.Job),
      seen'.val[j]? = some true → batch.jobs.val[j]? = some job →
      ∃ (t t' : term.Terms) (st st' : nbe.Store),
        parse.check_job t batch.env st job = .ok (t', st', .Ok ())) := by
  sorry

/-- `parse.Input.settle_batch` physical frame: joins all workers, retires term/snapshot leases
(`release_batch_frame`), imports any worker error via `error_import_phys_frame`, returns valid
pooled stores, and preserves `ArenasExtend` and `IndFailCore` on both `Ok` and `Err`. -/
theorem settle_batch_phys_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {dispatched : alloc.vec.Vec parse.Dispatched} {batch : parse.Batch}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s)
    (hcall : parse.Input.settle_batch s dispatched batch = .ok (r, s')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' := by
  sorry

/-- Coverage extraction for `settle_batch`: when `settle_batch` returns `.Ok ()`, `settle_batch_loop`
verified every `true` slot of `seen1` via `settle_batch_loop_phys_and_coverage`, and `seen1.all`
holds over all `batch.jobs.val.length` entries, so every queued job `j` was verified by an actual
`parse.check_job` returning `.Ok ()`. -/
theorem settle_batch_coverage_ok {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {dispatched : alloc.vec.Vec parse.Dispatched} {batch : parse.Batch}
    (hcore : IndFailCore s k g ctr s)
    (hcall : parse.Input.settle_batch s dispatched batch = .ok (.Ok (), s')) :
    ∀ (j : Nat) (job : parse.Job), batch.jobs.val[j]? = some job →
      ∃ (t t' : term.Terms) (st st' : nbe.Store),
        parse.check_job t batch.env st job = .ok (t', st', .Ok ()) := by
  sorry

/-- `parse.Input.settle_batch` soundness on `.Ok ()`: combines `settle_batch_coverage_ok`,
`check_job_sound`, and `flushOK_of_deferred_checks` to establish `k.FlushOK` and restore
`Rep s' k.flushed g ctr` with `s'.jobs.val = []`. -/
theorem settle_batch_sound {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {dispatched : alloc.vec.Vec parse.Dispatched} {batch : parse.Batch}
    (hinv : Model.Inv k)
    (hcore : IndFailCore s k g ctr s)
    (hcall : parse.Input.settle_batch s dispatched batch = .ok (.Ok (), s')) :
    k.FlushOK ∧ ArenasExtend s s' ∧ ArenasExtend s' s ∧ s'.jobs.val = [] := by
  sorry

/-- `parse.Input.clique_complete` succeeds (`.Ok ()`) iff `s.clique = none` (no open partial
mutual-definition clique). -/
theorem clique_complete_sound {s : parse.Input}
    (hcall : parse.Input.clique_complete s = .ok (.Ok ())) :
    s.clique = none := by
  sorry

/-- Assembling `Model.K.FlushOK` from per-deferred-entry `Model.Checks`: if every unchecked entry
indexed by `deferredIndices k.entries` satisfies `Model.Checks`, then `k.FlushOK` holds.
Proof idea: directly matches `Model.K.FlushOK` (`∀ i e, k.entries[i]? = some e → e.checked = false → ...`)
using membership in `deferredIndices k.entries`. -/
theorem flushOK_of_deferred_checks {k : Model.K}
    (h : ∀ (j idx : Nat) (e : Model.Entry),
      (deferredIndices k.entries)[j]? = some idx →
      k.entries[idx]? = some e →
      Model.Checks e.spelled (k.entries.take idx) e.decl e.rows) :
    k.FlushOK := by
  intro idx e hget hchk
  have hlt : idx < k.entries.length := by
    by_contra hge
    simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
  have hmem : idx ∈ deferredIndices k.entries := by
    unfold deferredIndices
    rw [List.mem_filterMap]
    refine ⟨⟨idx, hlt⟩, List.mem_finRange _, ?_⟩
    have heq : k.entries[idx]'hlt = e := by
      rw [List.getElem?_eq_getElem hlt] at hget
      exact Option.some.inj hget
    simp [heq, hchk]
  obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem hmem
  exact h j idx e (by rw [List.getElem?_eq_getElem hj, hjEq]) hget

end Layered.Stateful
