import Layered.Stateful.Declare

/-!
# Milestone 4 flush and worker-batch decomposition (`parse.rs`, `stateful-layer-plan.md` §3.4)

Decomposes `parse.Input.flush` and `parse.Input.submit_jobs` (`Declare.lean`) into routine
per-component lemmas over `Rep`, `RepFailed`, `StorePhysOK`, and `Model.K.FlushOK`:
- `parse.check_job` physical frame (on worker fork `t` + snapshot `env`) and logical soundness
  (producing `Model.ConstCheckEv` for every host `P` denoting `logical (k.entries.take idx)`);
- `parse.check_one` physical frame (preserving `StorePhysOK`, `HolderOK`, and worker `Terms`
  rewound back to `base` via `Terms.rewind`) and logical soundness;
- `parse.Input.settle_batch` (retiring worker leases, merging pooled stores satisfying
  `StorePoolEntryOK ∧ StorePhysOK`, and collecting full coverage of `s.jobs` on `Ok`);
- `parse.Input.recheck` (cold sequential recheck after a failed reordered batch: preserves
  `IndFailCore` on exit, with `Terms.freeze`/`fork_leased`/`retire` and pooled store);
- Assembling `k.FlushOK` from per-job `ConstCheckEv` over `deferredIndices k.entries`.

Re-pin note (`kernel/src` at `c34cd01426`): S1 removes `pending`/`pending_batch`/`defer_submit`
so `settle_batch` takes explicit `dispatched` and `batch` arguments inside `submit_jobs`, and
`check_one` uses the three-way `StoreAction` dispatch (`parse.rs:3527-3561`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Session Layered.Sim

namespace Layered.Stateful

/-! ### Worker job checking (`parse.check_job`, `parse.check_one`) -/

/-- `parse.check_job` physical frame on a worker fork `t` and environment snapshot `ev`:
preserves `TermsPhysOK`, `TermNamesIn`, `TermsPrefix`, `StorePhysOK`, and `HolderOK` on both
`Ok` and `Err` (and preserves `StorePoolEntryOK`'s store-level invariants). -/
theorem check_job_phys_frame {rows : U32 → Option env.Decl}
    {t t' : term.Terms} {ev : env.Environment} {st st' : nbe.Store} {job : parse.Job}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (ht : TermsPhysOK t) (hn : TermNamesIn t ev.names)
    (hrows : EnvRows ev rows) (hen : EnvNamesIn rows (arenaLen ev.names))
    (hkeys : NameKeysOK ev) (hst : StorePhysOK st t.scope.nodes ev.names)
    (hctx : ContextNamesIn job.context ev.names)
    (hjobTy : job.decl.ty.val < arenaLen t.scope.nodes)
    (hjobVal : ∀ v, job.value = some v → v.val < arenaLen t.scope.nodes)
    (hcall : parse.check_job t ev st job = .ok (t', st', r)) :
    TermsPhysOK t' ∧ TermNamesIn t' ev.names ∧ TermsPrefix t t' ∧
    StorePhysOK st' t'.scope.nodes ev.names := by
  sorry

/-- `parse.check_job` soundness on `.Ok ()`: for a queued deferred job `job = s.jobs[j]`
corresponding to unchecked entry `e = k.entries[idx]`, checking `job` establishes `Model.Checks`
for `e.spelled`, `k.entries.take idx`, `e.decl`, and `e.rows`.
Proof idea: `EnvOK` + `HolderOK` + `RepJobsModel` relate `ev`/`job.context` to any host `P`
denoting `logical (k.entries.take idx)`; `Checker.infer`/`defeq` soundness produces the
`ConstCheckEv` witness in `P.E`. -/
theorem check_job_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {t t' : term.Terms} {ev : env.Environment} {st st' : nbe.Store}
    {j idx : Nat} {job : parse.Job} {e : Model.Entry}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hj : s.jobs.val[j]? = some job)
    (hidx : (deferredIndices k.entries)[j]? = some idx)
    (he : k.entries[idx]? = some e)
    (hsnapT : TermsPhysOK t ∧ TermNamesIn t s.env.names ∧
      arenaVals t.scope.nodes = arenaVals s.t.scope.nodes ∧
      arenaVals t.scope.«meta» = arenaVals s.t.scope.«meta» ∧
      arenaVals t.u.levels = arenaVals s.t.u.levels)
    (hsnapE : EnvRows ev g.rows ∧ ev.names = s.env.names ∧ ev.name_keys = s.env.name_keys)
    (hst : StorePoolEntryOK s g.rows st ∧ StorePhysOK st t.scope.nodes ev.names)
    (hcall : parse.check_job t ev st job = .ok (t', st', .Ok ())) :
    Model.Checks e.spelled (k.entries.take idx) e.decl e.rows := by
  sorry

/-- `parse.check_one` runs `check_job`, manages the worker store budget (`clear`/`release_values`),
and rewinds the worker term fork back to `base`, restoring exact `arenaVals` of `t` (preserving
`StorePhysOK` and `HolderOK` across the rewind). -/
theorem check_one_phys_frame {rows : U32 → Option env.Decl}
    {t t' : term.Terms} {ev : env.Environment} {st st' : nbe.Store} {job : parse.Job}
    {base : Usize × Usize} {budget budget' : parse.CheckingBudget}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (ht : TermsPhysOK t) (hn : TermNamesIn t ev.names)
    (hrows : EnvRows ev rows) (hen : EnvNamesIn rows (arenaLen ev.names))
    (hkeys : NameKeysOK ev) (hst : StorePhysOK st t.scope.nodes ev.names)
    (hctx : ContextNamesIn job.context ev.names)
    (hcp : term.Terms.checkpoint t = .ok base)
    (hjobTy : job.decl.ty.val < arenaLen t.scope.nodes)
    (hjobVal : ∀ v, job.value = some v → v.val < arenaLen t.scope.nodes)
    (hcall : parse.check_one t ev st job base budget = .ok ((t', st', r), budget')) :
    TermsPhysOK t' ∧ TermNamesIn t' ev.names ∧
    arenaVals t'.scope.nodes = arenaVals t.scope.nodes ∧
    arenaVals t'.scope.«meta» = arenaVals t.scope.«meta» ∧
    arenaVals t'.u.levels = arenaVals t.u.levels ∧
    StorePhysOK st' t'.scope.nodes ev.names := by
  sorry

/-! ### Batch settlement, cold `recheck`, and `K.FlushOK` assembly -/

/-- Cold `parse.Input.recheck` (run after a failed reordered batch to find the earliest failing
declaration): freezes and forks `s.t`, runs sequential checking in a caught worker, retires the
lease, and preserves `IndFailCore` on exit. -/
theorem recheck_phys_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {batch : parse.PendingBatch} {seen : Slice Bool} {before : Usize}
    {oerr : Option (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s)
    (hcall : parse.Input.recheck s batch seen before = .ok (oerr, s')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' := by
  sorry

/-- `parse.Input.settle_batch` joins all workers, retires term/snapshot leases (`Unleased` restored),
returns valid pooled stores (`StorePoolEntryOK ∧ StorePhysOK`), and:
- on `.Ok ()`, establishes `k.FlushOK` and restores `Rep s' k.flushed g ctr` with `s'.jobs.val = []`;
- on `.Err _`, preserves `IndFailCore`. -/
theorem settle_batch_phys_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s)
    (hcall : parse.Input.settle_batch s = .ok (r, s')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' := by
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
  sorry

end Layered.Stateful
