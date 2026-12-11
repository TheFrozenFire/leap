import Layered.Stateful.Declare

/-!
# Flush invariants and source frames

`BatchActive` tracks term and environment snapshot leases during queued-job checking.
`FlushWorkerContracts` describes worker delivery for the module flush paths.
The source lemmas here cover coverage accounting, worker outcomes, pooled stores, and
batch release. Settlement in `Layered.Stateful.FlushP` tracks coverage with
`JobCheckedOKP`, which records generated-body runs. `Layered.Stateful.PureSim` composes
the pure-session flush with checkpoint, commit, and query bodies.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Session Layered.Sim Layered.Nbe Layered.Nbe.Physical

namespace Layered.Stateful

/-! ### Exact cell equality, flush-snapshot name keys, and mid-batch leased invariants -/

/-- Name-key invariant for a read-only checking snapshot (`env.Environment.snapshot_for_checking`,
`env.rs:446`, which leaves `name_intern = Map::default()`): identical to `NameKeysOK` except using
`FlushNameTablesOK` (`InternName.lean:99-105`), which omits the unused `name_intern` table. -/
structure FlushNameKeysOK (ev : env.Environment) : Prop where
  tables : FlushNameTablesOK ev
  strParent : ∀ i p s, arenaCell ev.name_keys i = some (.Str p s) → p.val < i
  numParent : ∀ i p k, arenaCell ev.name_keys i = some (.Num p k) → p.val < i
  utf8 : ∀ i p s, arenaCell ev.name_keys i = some (.Str p s) → ∃ str, strToUTF8? s = some str
  spelling : ∀ sp ∈ fixedSpellings, ∀ (n : U32) q, NameKeyDenotes (arenaCell ev.name_keys) n sp →
    arenaCell ev.names n.val = some q → nameGet ev q = Result.ok (some n)

theorem NameKeysOK.flush {ev : env.Environment} (h : NameKeysOK ev) : FlushNameKeysOK ev :=
  ⟨h.tables.flush, h.strParent, h.numParent, h.utf8, h.spelling⟩

/-- Exact storage/level cell equality between two `term.Terms` values (used for worker forks,
`Terms.freeze`, and post-`Terms.rewind` restoration). -/
def TermsCellsEq (t₁ t₂ : term.Terms) : Prop :=
  TermCellsExtend t₁.scope t₂.scope ∧ TermCellsExtend t₂.scope t₁.scope ∧
  termLen t₁.scope = termLen t₂.scope ∧
  arenaVals t₁.u.levels = arenaVals t₂.u.levels

/-- Exact name/key arena cell equality between two `env.Environment` values (preserved across
`snapshot_for_checking`'s `Arena.freeze` / `fork_leased` even when `local` entries merge into
`base`). -/
def NamesCellsEq (ev₁ ev₂ : env.Environment) : Prop :=
  arenaVals ev₁.names = arenaVals ev₂.names ∧
  arenaVals ev₁.name_keys = arenaVals ev₂.name_keys

/-- Relation between a read-only checking snapshot `ev` (`env.Environment.snapshot_for_checking`,
`env.rs:433-462`) and its source environment `ev₀`: identical `decls` and `name_map` maps
(equating declaration, `nameGet`, and `synthetic.resolve` lookups despite `ev`'s fresh
`checking_cache` and empty `name_intern`) and identical `names` / `name_keys` arena cells. -/
def EnvSnapshotOf (ev ev₀ : env.Environment) : Prop :=
  ev.decls = ev₀.decls ∧
  ev.name_map = ev₀.name_map ∧
  NamesCellsEq ev ev₀

/-- Every lease counter on `t : term.Terms` (the 7 packed storage arenas, 2 hint interners,
level arena, and level interner; `Types.lean:3668-3686`) equals `n`. -/
def TermsLeasesEq (t : term.Terms) (n : Nat) : Prop :=
  t.scope.packed.leases.val = n ∧
  t.scope.extra.leases.val = n ∧
  t.scope.level_args.leases.val = n ∧
  t.scope.wide_masks.leases.val = n ∧
  t.scope.nats.leases.val = n ∧
  t.scope.strs.leases.val = n ∧
  t.scope.free_bounds.leases.val = n ∧
  t.scope.hints.heads.leases.val = n ∧
  t.scope.hints.previous.leases.val = n ∧
  t.u.levels.leases.val = n ∧
  t.u.map.leases.val = n

/-- Environment lease state while a single checking `snapshot : env.SnapshotLease` is active
(`env.Environment.snapshot_for_checking`, `Funs.lean:103417-103445`). -/
def EnvSnapshotLeased (ev : env.Environment) (snap : env.SnapshotLease) : Prop :=
  ev.names.leases = 1#usize ∧
  ev.name_keys.leases = 1#usize ∧
  ev.decls_ledger.holders.val = [(snap.decls, 1#usize)] ∧
  ev.names_ledger.holders.val = [(snap.name_map, 1#usize)] ∧
  ev.saved_decls_undo = 0#usize

/-- Mid-batch invariant between `dispatch_batch` and `release_batch` inside `guarded`:
`s₀` is the pre-dispatch unpoisoned input (`Rep s₀ k g ctr`), `s` is the currently leased input
(`s.transaction_failed = true`, `nTermLeases` live worker `TermsLease`s, and `batch.snapshot` live
on `s.env`), and `batch` holds the frozen snapshot of `s₀.jobs` and `s₀.env` (with
`FlushNameKeysOK batch.env`, since `snapshot_for_checking` leaves `batch.env.name_intern` empty). -/
structure BatchActive (s₀ : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat)
    (batch : parse.Batch) (s : parse.Input) (nTermLeases : Nat) : Prop where
  preRep : Rep s₀ k g ctr
  guarded : s.transaction_failed = true
  termsPhys : TermsPhysOK s.t
  termNames : TermNamesIn s.t s.env.names
  termsEq : TermsCellsEq s.t s₀.t
  envRows : EnvRows s.env g.rows
  keys : NameKeysOK s.env
  namesEq : NamesCellsEq s.env s₀.env
  envAgrees : EnvAgrees s.env s₀.env
  envNames : EnvNamesIn g.rows (arenaLen s.env.names)
  envHandles : EnvHandlesIn s.t g.rows
  quotValid : QuotKindValid g.rows
  journaled : EnvJournaled s.env (g.marks.reverse.map (·.e0))
  unpacked : InputUnpacked s
  termLeases : TermsLeasesEq s.t nTermLeases
  envLeased : EnvSnapshotLeased s.env batch.snapshot
  freshBase : s.t.scope.hints.packed = none ∧ s.t.scope.base_len = 0#usize
  freeTailEmpty : s.t.scope.free_tail.val = []
  pool : ∀ st ∈ s.stores.val, StorePoolEntryOK s₀ g.rows st ∧ StorePhysOK st s₀.t.scope s₀.env.names
  baseHolder : HolderOK s₀.t s₀.env s.base_verdicts.1 s.base_verdicts.2
  baseSame : s.base_verdicts = s₀.base_verdicts
  jobsEmpty : s.jobs.val = []
  batchJobs : batch.jobs.val = s₀.jobs.val
  batchEnvRows : EnvRows batch.env g.rows
  batchEnvKeys : FlushNameKeysOK batch.env
  batchEnvSnap : EnvSnapshotOf batch.env s₀.env
  untouched :
    s.count = s₀.count ∧ s.views = s₀.views ∧ s.transaction = s₀.transaction ∧
    s.names = s₀.names ∧ s.levels = s₀.levels ∧ s.exprs = s₀.exprs ∧
    s.context = s₀.context ∧ s.generations = s₀.generations ∧
    s.dependencies = s₀.dependencies ∧ s.dependency_undo = s₀.dependency_undo ∧
    s.level_param_ids = s₀.level_param_ids ∧ s.level_masks = s₀.level_masks ∧
    s.param_mask_table = s₀.param_mask_table ∧ s.param_mask_ids = s₀.param_mask_ids ∧
    s.expr_param_ok = s₀.expr_param_ok ∧
    s.string_package = s₀.string_package ∧ s.fingerprints = s₀.fingerprints ∧
    s.package_verdicts = s₀.package_verdicts ∧ s.clique = s₀.clique ∧
    s.root = s₀.root ∧ s.root_view = s₀.root_view ∧ s.threads = s₀.threads ∧
    s.recording_deps = s₀.recording_deps ∧
    s.env.written = s₀.env.written ∧ s.env.checking_cache = s₀.env.checking_cache ∧
    s.env.name_intern = s₀.env.name_intern ∧ s.env.compact_name_intern = none

/-! ### Verified-job and worker-outcome predicates -/

/-- A single queued `job` has been checked by `parse.check_job` returning `.Ok ()` on a well-formed
term fork `t` (matching `s₀.t`), environment snapshot `ev`, and pooled store `st` satisfying
`StorePhysOK` and `StorePoolEntryOK`. -/
def JobCheckedOK (s₀ : parse.Input) (rows : U32 → Option env.Decl)
    (ev : env.Environment) (job : parse.Job) : Prop :=
  ∃ (t t' : term.Terms) (st st' : nbe.Store),
    TermsPhysOK t ∧ TermNamesIn t ev.names ∧ TermsCellsEq t s₀.t ∧
    StorePhysOK st t.scope ev.names ∧ StorePoolEntryOK s₀ rows st ∧
    parse.check_job t ev st job = .ok (t', st', .Ok ())

/-- Every schedule position covered by `covered` maps under `order` to an in-range job index whose
job satisfies `JobCheckedOK s₀ rows ev job`. -/
def CoveredJobsChecked (s₀ : parse.Input) (rows : U32 → Option env.Decl)
    (ev : env.Environment) (jobs : List parse.Job)
    (order : List Usize) (covered : List (Usize × Usize)) : Prop :=
  ∀ seg ∈ covered, ∀ (pos : Nat), seg.1.val ≤ pos → pos < seg.2.val →
    ∃ (origIdx : Usize) (job : parse.Job),
      order[pos]? = some origIdx ∧
      jobs[origIdx.val]? = some job ∧
      JobCheckedOK s₀ rows ev job

/-- Return payload of a single checking worker (`parse.Work.run` / `parse.checkers.Handle.wait`). -/
abbrev WorkerOutcome :=
  (core.result.Result Unit (Usize × error_ast.Error error.Diagnostic)) ×
    nbe.Store × Bool × Bool × alloc.vec.Vec (Usize × Usize)

/-- Post-`check_job` store invariant at the worker fork's actual (possibly grown) terms `t'` and
environment snapshot `ev`, before `check_one` decides whether to keep, clear, or release `st'`
and rewind `t'`: `st'` is tagged at `ctx.generation`, its positive native verdicts are keyed
receipts at `(t', ev)` naming cells of `ev.names`, and its cached values satisfy `StoreInv` at
`(t', ev, ctx)` with no ambient locals. -/
def CheckedStoreOK (t' : term.Terms) (ev : env.Environment) (ctx : synthetic.Context)
    (st' : nbe.Store) : Prop :=
  st'.generation = some ctx.generation ∧
  HolderOK t' ev st'.verdict_known st'.native ∧
  (∀ n, (n, true) ∈ st'.native.contents.entries → n.val < arenaLen ev.names) ∧
  ∃ G, StoreInv (staticWorld t' ev ctx ctx.known) G st' ev ∧
    (∀ lid, G.locals st'.context.val lid = none)

/-- The physical store, coverage, and error conditions for a worker outcome delivered by
`Handle.wait`. -/
def WorkerOutcomeOK (s₀ : parse.Input) (rows : U32 → Option env.Decl) (batch : parse.Batch)
    (outcome : WorkerOutcome) : Prop :=
  let (r, st, _, _, cov) := outcome
  StorePhysOK st s₀.t.scope batch.env.names ∧
  StorePoolEntryOK s₀ rows st ∧
  CoveredJobsChecked s₀ rows batch.env batch.jobs.val batch.order.val cov.val ∧
  ∀ idx err, r = .Err (idx, err) → ErrorPhysOK err batch.env.names

/-- Source worker-delivery contracts for the module flush paths of `(s₀, k, g)`.
1. Every handle `Checkers::run` produces during `dispatch_batch` for `batch` delivers only
   `WorkerOutcomeOK s₀ g.rows batch` outcomes when `Handle.wait` returns `.Ok`.
2. Every `.Ok res` returned by `catch_worker` on `parse.worker_run` inside `parse.worker_entry`
   comes from an actual `parse.worker_run` execution.
3. Every `.Ok (found, st)` returned by `catch_worker` during `recheck` on `(state, prog)` comes
   from an actual `parse.recheck_run state prog` execution. -/
structure FlushWorkerContracts (s₀ : parse.Input) (k : Model.K) (g : RepGhost) : Prop where
  dispatchedWait : ∀ (work : parse.Work) (h : parse.checkers.Handle WorkerOutcome)
      (outcome : WorkerOutcome),
      parse.checkers.Checkers.run s₀.checkers work = .ok (.Ok h) →
      work.jobs.val = s₀.jobs.val →
      parse.checkers.Handle.wait h = .ok (.Ok outcome) →
      ∃ clean, parse.Work.run work = .ok (outcome, clean)
  workerCatchCursor : ∀ (ws : parse.WorkerState parse.Cursor) (p p' : parse.Progress) res,
      ws.jobs.val = s₀.jobs.val → p.«at» = 0#usize →
      parse.catch_worker
        (parse.worker_run.Insts.CoreOpsFunctionFnOncePairWorkerStateMut1ProgressTupleResultTuplePairUsizeErrorDiagnosticStoreVecPairUsizeUsize
          parse.Cursor.Insts.Leap_kernelParseRanges)
        ws p () = .ok (.Ok res, p') →
      parse.worker_run parse.Cursor.Insts.Leap_kernelParseRanges ws p = .ok (res, p')
  workerCatchShared : ∀ (ws : parse.WorkerState parse.Shared) (p p' : parse.Progress) res,
      ws.jobs.val = s₀.jobs.val → p.«at» = 0#usize →
      parse.catch_worker
        (parse.worker_run.Insts.CoreOpsFunctionFnOncePairWorkerStateMut1ProgressTupleResultTuplePairUsizeErrorDiagnosticStoreVecPairUsizeUsize
          parse.Shared.Insts.Leap_kernelParseRanges)
        ws p () = .ok (.Ok res, p') →
      parse.worker_run parse.Shared.Insts.Leap_kernelParseRanges ws p = .ok (res, p')
  recheckCatch : ∀ (state : parse.RecheckState) (prog prog' : parse.Progress)
      (found : Option (Usize × error_ast.Error error.Diagnostic)) (st : nbe.Store),
      state.batch.jobs.val = s₀.jobs.val → prog.«at» = 0#usize →
      parse.catch_worker
        parse.recheck_run.Insts.CoreOpsFunctionFnOncePairRecheckStateMut1ProgressPairOptionPairUsizeErrorDiagnosticStore
        state prog () = .ok (.Ok (found, st), prog') →
      parse.recheck_run state prog = .ok ((found, st), prog')

private def CoverageFlags (allowed : Nat → Prop) (n : Nat) (flags : Slice Bool) : Prop :=
  flags.val.length = n ∧ ∀ idx, flags.val[idx]? = some true → allowed idx

private theorem coverage_set_opt {α : Type} (xs : List α) (i : Nat) (v : Option α) :
    xs.set_opt i v = v.elim xs (xs.set i) := by
  induction xs generalizing i with
  | nil => cases v <;> rfl
  | cons x xs ih =>
    cases i <;> cases v <;> simp [List.set_opt, ih]

private theorem coverageFlags_mark {allowed : Nat → Prop} {n : Nat} {flags : Slice Bool}
    {u : Usize} (h : CoverageFlags allowed n flags) (hu : allowed u.val) :
    CoverageFlags allowed n (flags.set_opt u (some true)) := by
  refine ⟨by simpa [Slice.set_opt, coverage_set_opt, Option.elim] using h.1, ?_⟩
  intro idx hidx
  by_cases same : u.val = idx
  · exact same ▸ hu
  · apply h.2 idx
    simpa [Slice.set_opt, coverage_set_opt, Option.elim, List.getElem?_set_ne same] using hidx

private theorem covered_indices_segment (allowed : Nat → Prop) (n : Nat)
    (start stop : Usize) (outer : core.slice.iter.Iter (Usize × Usize))
    (start' stop' : Usize) (s : Slice Usize) :
    ∀ (iter : core.slice.iter.Iter Usize) (flags : Slice Bool) (count : Usize)
      (out : Sum (Slice Bool × Usize) (Slice Bool)),
      (∀ u ∈ iter.slice.val, allowed u.val) → CoverageFlags allowed n flags →
      parse.covered_indices_loop0_loop0 iter flags count start stop outer start' stop' s = .ok out →
      CoverageFlags allowed n (out.elim Prod.fst id) := by
  partial_induct parse.covered_indices_loop0_loop0
  intro recur ih iter flags count out hall hflags hrun
  dsimp only at hrun
  unfold core.slice.iter.IteratorSliceIter.next at hrun
  split at hrun
  next hin =>
    simp only [bind_ok] at hrun
    let u := iter.slice[iter.i]
    have hm : u ∈ iter.slice.val := by
      exact List.getElem_mem (l := iter.slice.val) (n := iter.i) (by exact hin)
    have hu : allowed u.val := hall u hm
    have getMut : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Bool)
        flags u = .ok (flags[u]?, flags.set_opt u) := rfl
    change Std.bind (core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice Bool) flags u) _ = _ at hrun
    rw [getMut, bind_ok] at hrun
    change Std.bind (match flags[u]? with
      | none => Result.ok (Sum.inl (flags.set_opt u none))
      | some b => if b then Result.ok (Sum.inl (flags.set_opt u (some true)))
        else Std.bind (lift (Usize.wrapping_add count 1#usize)) (fun next =>
          Result.ok (Sum.inr (flags.set_opt u (some true), next, start, stop, outer, start', stop', s,
            { iter with i := iter.i + 1 })))) _ = _ at hrun
    cases hs : flags[u]? with
    | none =>
      rw [hs] at hrun
      change Std.bind (Result.ok (Sum.inl (flags.set_opt u none))) _ = _ at hrun
      rw [bind_ok] at hrun
      change Result.ok (Sum.inr (flags.set_opt u none)) = _ at hrun
      cases Result.ok_injective hrun
      simpa [Slice.set_opt, coverage_set_opt, Option.elim] using hflags
    | some b =>
      rw [hs] at hrun
      cases b
      · change Std.bind (Std.bind (lift (Usize.wrapping_add count 1#usize)) _) _ = _ at hrun
        obtain ⟨mid, hmid, hrun⟩ := bind_eq_ok hrun
        obtain ⟨next, _, hmid⟩ := bind_eq_ok hmid
        cases Result.ok_injective hmid
        exact ih { iter with i := iter.i + 1 } (flags.set_opt u (some true)) next
          out hall (coverageFlags_mark hflags hu) hrun
      · change Std.bind (Result.ok (Sum.inl (flags.set_opt u (some true)))) _ = _ at hrun
        rw [bind_ok] at hrun
        change Result.ok (Sum.inr (flags.set_opt u (some true))) = _ at hrun
        cases Result.ok_injective hrun
        exact coverageFlags_mark hflags hu
  next =>
    simp only [bind_ok] at hrun
    cases Result.ok_injective hrun
    exact hflags

private theorem covered_indices_segments (order : Slice Usize) (allowed : Nat → Prop) (n : Nat) :
    ∀ (iter : core.slice.iter.Iter (Usize × Usize)) (flags : Slice Bool) (count : Usize)
      (out : Option Usize × Slice Bool),
      (∀ seg ∈ iter.slice.val, ∀ pos u, seg.1.val ≤ pos → pos < seg.2.val →
        order.val[pos]? = some u → allowed u.val) →
      CoverageFlags allowed n flags →
      parse.covered_indices_loop0 order iter flags count = .ok out →
      CoverageFlags allowed n out.2 := by
  partial_induct parse.covered_indices_loop0
  intro recur ih iter flags count out hall hflags hrun
  dsimp only at hrun
  unfold core.slice.iter.IteratorSliceIter.next at hrun
  split at hrun
  next hin =>
    simp only [bind_ok] at hrun
    generalize hseg : iter.slice[iter.i] = seg at hrun
    have hmem : iter.slice[iter.i] ∈ iter.slice.val := by
      exact List.getElem_mem (l := iter.slice.val) (n := iter.i) (by exact hin)
    have mem : seg ∈ iter.slice.val := hseg ▸ hmem
    rcases seg with ⟨start, stop⟩
    change (if start > stop then Result.ok (none, flags)
      else if stop > order.len then Result.ok (none, flags) else _) = _ at hrun
    split at hrun
    · cases Result.ok_injective hrun
      exact hflags
    next hstart =>
      split at hrun
      · cases Result.ok_injective hrun
        exact hflags
      next hstop =>
        obtain ⟨segment, hsegment, hrun⟩ := bind_eq_ok hrun
        have hle : start.val ≤ stop.val := Nat.le_of_not_gt hstart
        have hbound : stop.val ≤ order.val.length := Nat.le_of_not_gt hstop
        have hslice : segment.val = order.val.slice start.val stop.val := by
          simp only [Slice.index_SliceIndexRangeUsizeSliceInst,
            core.slice.index.SliceIndexRangeUsizeSlice.index] at hsegment
          have hvalid : start ≤ stop ∧ stop.val ≤ order.length := ⟨hle, hbound⟩
          rw [ite_eq_left hvalid] at hsegment
          cases Result.ok_injective hsegment
          exact Slice.from_val _ _
        have hallowed : ∀ u ∈ segment.val, allowed u.val := by
          intro u hu
          obtain ⟨i, hi⟩ := List.getElem?_of_mem hu
          have hinSegment := List.getElem?_eq_some_iff.mp hi |>.1
          rw [hslice, List.slice_length] at hinSegment
          have hadd : start.val + i < stop.val := by omega
          rw [hslice, List.getElem?_slice _ _ _ _ ⟨hbound, hadd⟩] at hi
          exact hall (start, stop) mem (start.val + i) u (Nat.le_add_right _ _) hadd hi
        obtain ⟨inner, hinner, hrun⟩ := bind_eq_ok hrun
        have hinnerEq : inner = ⟨segment, 0⟩ := Result.ok_injective hinner |>.symm
        subst inner
        obtain ⟨mid, hmid, hrun⟩ := bind_eq_ok hrun
        have hmidFlags := covered_indices_segment allowed n _ _ _ _ _ _ _ _ _ _
          hallowed hflags hmid
        cases mid with
        | inl pair =>
          rcases pair with ⟨nextFlags, nextCount⟩
          exact ih { iter with i := iter.i + 1 } nextFlags nextCount out hall hmidFlags hrun
        | inr nextFlags =>
          cases Result.ok_injective hrun
          exact hmidFlags
  next =>
    simp only [bind_ok] at hrun
    cases Result.ok_injective hrun
    exact hflags

/-- `parse.covered_indices`: sound accounting of verified original job indices for both `some _`
and `none` returns (since `settle_batch_loop` retains the mutated `seen'` even when
`covered_indices` returns `none`). Every index marked `true` in `seen'` was either already `true`
in `seen` or equals `order[pos]` for some `pos` inside an interval of `covered`. -/
theorem covered_indices_sound {order : Slice Usize}
    {covered : Slice (Usize × Usize)} {seen seen' : Slice Bool} {o : Option Usize}
    (hcall : parse.covered_indices order covered seen = .ok (o, seen')) :
    seen'.val.length = seen.val.length ∧
    ∀ (idx : Nat), seen'.val[idx]? = some true →
      seen.val[idx]? = some true ∨
      ∃ seg ∈ covered.val, ∃ (pos : Nat) (u : Usize),
        seg.1.val ≤ pos ∧ pos < seg.2.val ∧ order.val[pos]? = some u ∧ u.val = idx := by
  unfold parse.covered_indices at hcall
  obtain ⟨iter, hiter, hcall⟩ := bind_eq_ok hcall
  have hiterEq : iter = ⟨covered, 0⟩ := Result.ok_injective hiter |>.symm
  subst iter
  exact covered_indices_segments order _ seen.val.length _ seen _ (o, seen')
    (fun seg hseg pos u hlo hhi hpos => .inr ⟨seg, hseg, pos, u, hlo, hhi, hpos, rfl⟩)
    ⟨rfl, fun _ h => .inl h⟩ hcall

/-- `parse.settle_worker_outcome`: preserves `StorePhysOK`, `StorePoolEntryOK`,
`CoveredJobsChecked`, and `ErrorPhysOK` across both normal worker outcomes (`some _`) and
disconnected-worker outcomes (`none`, which produces a storage-free `"worker panic"` error,
`none` store, and empty `covered`). -/
theorem settle_worker_outcome_sound {s₀ : parse.Input} {rows : U32 → Option env.Decl}
    {batch : parse.Batch}
    {received : Option ((core.result.Result Unit (Usize × error_ast.Error error.Diagnostic)) ×
      nbe.Store × Bool × Bool × alloc.vec.Vec (Usize × Usize))}
    {failure : Option (Usize × error_ast.Error error.Diagnostic)}
    {mstore : Option nbe.Store} {largeRel lost : Bool}
    {covered : alloc.vec.Vec (Usize × Usize)}
    (hrec : ∀ outcome, received = some outcome → WorkerOutcomeOK s₀ rows batch outcome)
    (hcall : parse.settle_worker_outcome received =
      .ok (failure, mstore, largeRel, lost, covered)) :
    (∀ st, mstore = some st → StorePhysOK st s₀.t.scope batch.env.names ∧
      StorePoolEntryOK s₀ rows st) ∧
    CoveredJobsChecked s₀ rows batch.env batch.jobs.val batch.order.val covered.val ∧
    (∀ idx err, failure = some (idx, err) → ErrorPhysOK err batch.env.names) := by
  unfold parse.settle_worker_outcome at hcall
  cases received with
  | none =>
    obtain ⟨err, herr, hcall⟩ := bind_eq_ok hcall
    cases Result.ok_injective hcall
    refine ⟨by simp, by simp [CoveredJobsChecked, alloc.vec.Vec.new], ?_⟩
    intro idx e hf
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hf)
    have hnone : errorStorage err = none := error_str_fact s₀.t herr
    simp [ErrorPhysOK, hnone]
  | some outcome =>
    have hok := hrec outcome rfl
    rcases outcome with ⟨r, st, large, panicked, cov⟩
    rcases hok with ⟨hphys, hpool, hcov, herr⟩
    cases r with
    | Ok value =>
      change Std.bind (Result.ok (none : Option (Usize × error_ast.Error error.Diagnostic)))
        (fun o => Result.ok (o, some st, large, panicked, cov)) = _ at hcall
      simp only [bind_ok] at hcall
      cases Result.ok_injective hcall
      exact ⟨fun _ h => Option.some.inj h ▸ ⟨hphys, hpool⟩, hcov, by simp⟩
    | Err failure =>
      change Std.bind (Result.ok (some failure))
        (fun o => Result.ok (o, some st, large, panicked, cov)) = _ at hcall
      simp only [bind_ok] at hcall
      cases Result.ok_injective hcall
      refine ⟨fun _ h => Option.some.inj h ▸ ⟨hphys, hpool⟩, hcov, ?_⟩
      intro idx err hf
      exact herr idx err (congrArg core.result.Result.Err (Option.some.inj hf))

/-- `parse.Input.pooled_store` (`parse.rs:2641-2646`, works under both `Rep` and `BatchActive`):
pops a pooled store or constructs `Store::with_verdicts` from `base_verdicts`, producing
`StorePhysOK ∧ StorePoolEntryOK` while modifying only `s.stores`. -/
theorem pooled_store_ok {s₀ s s' : parse.Input} {rows : U32 → Option env.Decl}
    {st : nbe.Store}
    (_ht : TermsPhysOK s₀.t) (_htn : TermNamesIn s₀.t s₀.env.names)
    (hpool : ∀ st0 ∈ s.stores.val,
      StorePoolEntryOK s₀ rows st0 ∧ StorePhysOK st0 s₀.t.scope s₀.env.names)
    (hbase : HolderOK s₀.t s₀.env s.base_verdicts.1 s.base_verdicts.2)
    (_hbaseSame : s.base_verdicts = s₀.base_verdicts)
    (hcall : parse.Input.pooled_store s = .ok (st, s')) :
    (∃ stores', s' = { s with stores := stores' } ∧
      ∀ st0 ∈ stores'.val,
        StorePoolEntryOK s₀ rows st0 ∧ StorePhysOK st0 s₀.t.scope s₀.env.names) ∧
    StorePhysOK st s₀.t.scope s₀.env.names ∧ StorePoolEntryOK s₀ rows st := by
  obtain ⟨hrest, hstores, hseed⟩ := pooled_store_frame hcall
  refine ⟨⟨s'.stores, hrest, fun st₀ hmem => hpool st₀ (List.dropLast_subset _ (hstores ▸ hmem))⟩, ?_⟩
  rcases hseed with hmem | ⟨copy, hclone, hwith⟩
  · exact (hpool st hmem).symm
  · exact ⟨storePhysOK_with_verdicts hwith,
      .inl (seed_pool_with_holder hbase hclone hwith)⟩

private theorem arena_retire_last {α : Type} {a a' : verified_arena.Arena α}
    {lease : verified_arena.ArenaLease} (hlease : a.leases = 1#usize)
    (hrun : verified_arena.Arena.retire a lease = .ok a') :
    a' = { a with leases := 0#usize } := by
  unfold verified_arena.Arena.retire at hrun
  obtain ⟨_, _, hrun⟩ := bind_eq_ok hrun
  obtain ⟨leases, hsub, hrun⟩ := bind_eq_ok hrun
  have zero : Usize.wrapping_sub 1#usize 1#usize = 0#usize := by
    apply UScalar.eq_of_val_eq
    exact Leap.Refinement.Models.uscalar_wrapping_sub_val (1#usize) (1#usize) (Nat.le_refl _)
  change Result.ok (Usize.wrapping_sub a.leases 1#usize) = .ok leases at hsub
  rw [hlease, zero] at hsub
  cases Result.ok_injective hsub
  exact (Result.ok_injective hrun).symm

/-- `parse.Input.release_batch` (`parse.rs:2853-2857`): drops `batch.env` and calls
`env.retire_snapshot`, retiring `batch.snapshot`'s leases (`Unleased` restored when term leases are
already `0`) while preserving `s.t`, `NamesCellsEq`, `EnvAgrees`, `EnvRows`, `NameKeysOK`,
`EnvJournaled`, `InputUnpacked`, and every untouched field of `s` and `s.env` needed to
reconstruct `Rep` / `RepPhysFailed`. -/
theorem release_batch_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {batch : parse.Batch}
    (hact : BatchActive s₀ k g ctr batch s 0)
    (hcall : parse.Input.release_batch s batch = .ok s') :
    s'.t = s.t ∧
    NamesCellsEq s'.env s.env ∧
    EnvAgrees s'.env s.env ∧
    EnvRows s'.env g.rows ∧
    NameKeysOK s'.env ∧
    EnvJournaled s'.env (g.marks.reverse.map (·.e0)) ∧
    InputUnpacked s' ∧
    Unleased s' ∧
    s'.env.decls_ledger.holders.val = [] ∧
    s'.env.names_ledger.holders.val = [] ∧
    s'.env.saved_decls_undo = 0#usize ∧
    s'.env.written = s.env.written ∧
    s'.env.checking_cache = s.env.checking_cache ∧
    s'.env.name_intern = s.env.name_intern ∧
    s'.env.compact_name_intern = none ∧
    s'.t.scope.hints.packed = none ∧ s'.t.scope.base_len = 0#usize ∧
    s'.transaction_failed = s.transaction_failed ∧
    s'.stores = s.stores ∧ s'.jobs = s.jobs ∧
    s'.count = s.count ∧ s'.views = s.views ∧ s'.transaction = s.transaction ∧
    s'.names = s.names ∧ s'.levels = s.levels ∧ s'.exprs = s.exprs ∧
    s'.context = s.context ∧ s'.generations = s.generations ∧
    s'.dependencies = s.dependencies ∧ s'.dependency_undo = s.dependency_undo ∧
    s'.level_param_ids = s.level_param_ids ∧ s'.level_masks = s.level_masks ∧
    s'.param_mask_table = s.param_mask_table ∧ s'.param_mask_ids = s.param_mask_ids ∧
    s'.expr_param_ok = s.expr_param_ok ∧
    s'.string_package = s.string_package ∧ s'.fingerprints = s.fingerprints ∧
    s'.package_verdicts = s.package_verdicts ∧ s'.base_verdicts = s.base_verdicts ∧
    s'.clique = s.clique ∧ s'.root = s.root ∧ s'.root_view = s.root_view ∧
    s'.threads = s.threads ∧ s'.recording_deps = s.recording_deps := by
  unfold parse.Input.release_batch at hcall
  obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨ev, hev, hcall⟩ := bind_eq_ok hcall
  cases Result.ok_injective hcall
  unfold env.Environment.retire_snapshot at hev
  obtain ⟨names, hnames, hev⟩ := bind_eq_ok hev
  obtain ⟨keys, hkeys, hev⟩ := bind_eq_ok hev
  obtain ⟨declsLedger, hdecls, hev⟩ := bind_eq_ok hev
  obtain ⟨namesLedger, hnamesMap, hev⟩ := bind_eq_ok hev
  cases Result.ok_injective hev
  obtain ⟨hn, hk, hdl, hnl, hundo⟩ := hact.envLeased
  have hdl' := mapLedger_release_singleton hdl hdecls
  have hnl' := mapLedger_release_singleton hnl hnamesMap
  have hn' := arena_retire_last hn hnames
  have hk' := arena_retire_last hk hkeys
  subst names
  subst keys
  let ev' : env.Environment := { s.env with
    names := { s.env.names with leases := 0#usize }
    name_keys := { s.env.name_keys with leases := 0#usize }
    decls_ledger := declsLedger
    names_ledger := namesLedger }
  have hrows : EnvRows ev' g.rows := by
    cases hact.envRows
    constructor <;> assumption
  have hwf {α : Type} [ArenaRecord α] {a : verified_arena.Arena α}
      (h : ArenaWF a) : ArenaWF { a with leases := 0#usize } :=
    ⟨h.cells, h.past, h.base, h.bounded⟩
  have ht : NameTablesOK ev' := by
    obtain ⟨hnamesWF, hkeysWF, hlen, hroot, hempty, hname, hintern, hkey, hdisplay⟩ :=
      hact.keys.tables
    exact ⟨hwf hnamesWF, hwf hkeysWF, hlen, hroot, hempty, hname, hintern, hkey, hdisplay⟩
  have hkeys' : NameKeysOK ev' :=
    ⟨ht, hact.keys.strParent, hact.keys.numParent, hact.keys.utf8, hact.keys.spelling⟩
  have hjour : EnvJournaled ev' (g.marks.reverse.map (·.e0)) := by
    obtain ⟨hd₁, hd₂, hm₁, hm₂, hi₁, hi₂, hp⟩ := hact.journaled
    exact ⟨hd₁, hd₂, hm₁, hm₂, hi₁, hi₂, pairwise_snoc_replace hp rfl rfl⟩
  have hunleased : Unleased { s with env := ev' } := by
    obtain ⟨p, x, a, w, n, str, f, h, prev, lv, m⟩ := hact.termLeases
    exact ⟨hdl', hnl', rfl, rfl,
      UScalar.eq_of_val_eq p, UScalar.eq_of_val_eq x, UScalar.eq_of_val_eq a,
      UScalar.eq_of_val_eq w, UScalar.eq_of_val_eq n, UScalar.eq_of_val_eq str,
      UScalar.eq_of_val_eq f, UScalar.eq_of_val_eq h, UScalar.eq_of_val_eq prev,
      UScalar.eq_of_val_eq lv, UScalar.eq_of_val_eq m, hundo⟩
  have hcompact : s.env.compact_name_intern = none := by
    rcases hact.untouched with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩
    exact h
  refine ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    hrows, hkeys', hjour, hact.unpacked, hunleased, hdl', hnl', hundo, rfl, rfl,
    rfl, hcompact,
    hact.freshBase.1, hact.freshBase.2, ?_⟩
  repeat' first | exact rfl | apply And.intro

/-- Assembling `Model.K.FlushOK` from per-deferred-entry `Model.Checks`: if every unchecked entry
indexed by `deferredIndices k.entries` satisfies `Model.Checks`, then `k.FlushOK` holds. -/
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
