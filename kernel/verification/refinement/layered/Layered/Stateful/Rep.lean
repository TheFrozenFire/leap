import Layered.Stateful.Phys
import Layered.Stateful.EngineFrame
import Layered.Session.Reach
import Layered.Check.PackageVerdicts
import Layered.Check.StorePool
import Layered.Check.NdjsonDeps
import Layered.Check.EntryPhysCore
import Layered.Check.PackageContext
import Layered.Check.EnvTransaction

/-!
# Simulation relations `Rep` and `RepFailed` (Milestone 2, `stateful-layer-rep.md` §§1–5)

Wires physical Part 1 (`Layered.Stateful.Phys`, `Layered.Stateful.EngineFrame`) directly to the
model-coupling clauses in `Layered.Sim.RepModel` (`SavedMark`, `RepGhost`, `RepRows`,
`RepMarksModel`, `RepJobsModel`) with zero duplicate definitions:
- Part 2 (`MarkOK`, `DepUndoAt`, `IndexIdle`, `RepTokens`, `RepMarks`);
- Part 3 (`RepCaches`, `RepCachesFailed`);
- Part 4 (`JobOK`, `RepJobs`, `RepJobsFailed`);
- Assembled `Rep` and `RepFailed`.

Re-pin notes (`kernel/src` at `c34cd01426`):
- S1 landed: `pending`, `pending_batch`, `defer_submit`, `dep_graph` removed from `parse.Input`.
- S2 landed: `context_source`, `context_reset` removed; `CachedContextOK` simplifies to `ContextOK`
  and `RepCachesFailed.contextShape` drops out.
- S3 landed: `checks : Store` replaced by `package_verdicts : (Known, HashMap Name Bool)`.
- S4 did NOT land: `Store::for_context` still uses `is_some_and`, keeping `StorePoolEntryOK`'s
  `generation = none` value clause.
- S5 did NOT land: `validate_worker_signature` still runs `builtins::validate` on the worker.
- Co-signed Flag 2a-4: `RepPhysFailed` carries `EnvHandlesIn` and `QuotKindValid`, and `RepFailed`
  carries the forward half of `RepRows` (`RepRowsForward`: every row of `allRows k.entries` — or
  `k.effectiveRows` under M6 — is physically present in `s.env` and denotes it).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Session Layered.Sim

namespace Layered.Stateful

/-! ### Part 2: transactions and checkpoint tokens (`stateful-layer-rep.md` §2) -/

/-- What holds of the input a checkpoint returned, with `below` older marks beneath it. -/
structure MarkOK (below : Nat) (m : SavedMark) : Prop where
  phys : RepPhys m.inpC m.rowsC
  views : ViewsIdle m.inpC (below + 1)
  live : EnvOK m.inpC.t m.inpC.env synthetic.Context.LIVE m.rowsC
  idle : m.inpC.jobs.val = [] ∧ m.inpC.pending.val = [] ∧ m.inpC.pending_batch = none ∧
    m.inpC.transaction_failed = false ∧ m.inpC.env.checking_cache = none
  entry : EntryPhys m.inpC ∧ m.inpC.defer_submit = false
  literals : LiteralAdmission m.inpC
  baseHolder : HolderOK m.inpC.t m.inpC.env m.inpC.base_verdicts.1 m.inpC.base_verdicts.2
  owner : m.inpC.transaction = some m.cp.owner
  terms : term.Terms.checkpoint m.inpC.t = .ok m.cp.terms
  names : m.cp.names.val = arenaLen m.inpC.env.names
  memoLen : m.cp.dependencies.val = m.inpC.dependencies.len.val
  count : m.cp.count = m.inpC.count
  stringFlag : m.cp.string_package = m.inpC.string_package
  viewsMark : m.cp.views.current = none
  agrees : EnvAgrees m.inpC.env m.e0

/-- Unmarking the nodes logged since the mark gives the dependency memo the mark saved. -/
def DepUndoAt (s : parse.Input) (m : SavedMark) : Prop :=
  m.cp.dependency_undo.val ≤ s.dependency_undo.val.length ∧
  ∀ j : Nat, memoFlag m.inpC.dependencies j =
    (memoFlag s.dependencies j &&
      !(s.dependency_undo.val.drop m.cp.dependency_undo.val).any (fun e => e.val == j))

/-- A reader index map holding `init` and nothing else, with `k` open checkpoints and empty undo logs. -/
def IndexIdle (m : parse.IndexMap) (init : List U32) (k : Nat) : Prop :=
  m.dense.val = init ∧
  (∀ i, KernelModel.FiniteMap.lookup m.sparse.contents i = none) ∧
  match m.undo with
  | none => k = 0
  | some u =>
      0 < k ∧ u.dense.val = init.length ∧ u.replacements.val = [] ∧ u.sparse.val = [] ∧
      u.checkpoints.val = List.replicate (k - 1) (u.dense, 0#usize, 0#usize)

/-- Host-level tie between open marks and `HostState.tokens`. -/
def RepTokens (σ : HostState) (g : RepGhost) : Prop :=
  ∀ m ∈ g.marks, σ.tokens m.tokenId = some m.cp

/-- Part 2: transactions, journals, arena extension chains, and open checkpoint tokens. -/
structure RepMarks (s : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat) : Prop where
  mark : ∀ i m, g.marks[i]? = some m → MarkOK (g.marks.length - 1 - i) m
  views : ViewsIdle s g.marks.length
  readers : IndexIdle s.names ([0#u32]) g.marks.length ∧
    IndexIdle s.levels ([0#u32]) g.marks.length ∧
    IndexIdle s.exprs ([]) g.marks.length
  transaction : s.transaction = g.marks.head?.map (·.cp.owner)
  parents : ∀ i m, g.marks[i]? = some m → m.cp.parent = g.marks[i + 1]?.map (·.cp.owner)
  owners : (g.marks.map (·.cp.owner)).Nodup ∧ ∀ m ∈ g.marks, m.cp.owner.val ≤ ctr
  journaled : EnvJournaled s.env (g.marks.reverse.map (·.e0))
  chain : (g.marks.reverse.map (·.inpC.t) ++ [s.t]).Pairwise TermsPrefix
  nameChain : (g.marks.reverse.map (·.inpC.env) ++ [s.env]).Pairwise NamesPrefix
  depUndo : ∀ m ∈ g.marks, DepUndoAt s m
  outermost : g.marks = [] → s.dependency_undo.val = []
  constant : ∀ m ∈ g.marks, m.inpC.base_verdicts = s.base_verdicts ∧
    m.inpC.root = s.root ∧ m.inpC.threads = s.threads
  model : RepMarksModel k g

/-! ### Part 3: caches (`stateful-layer-rep.md` §3) -/

/-- Part 3: spelling context, package store/verdicts, worker store pool, dependency marks,
literal admission, and structural fingerprints. -/
structure RepCaches (s : parse.Input) (g : RepGhost) : Prop where
  cached : Layered.Check.CachedContextOK s
  checksShape : ∃ fresh, nbe.Store.Insts.CoreDefaultDefault.default = .ok fresh ∧
    s.checks = { fresh with native := s.checks.native, verdict_known := s.checks.verdict_known }
  checksHolder : HolderOK s.t s.env s.checks.verdict_known s.checks.native
  baseHolder : HolderOK s.t s.env s.base_verdicts.1 s.base_verdicts.2
  pool : ∀ st ∈ s.stores.val, StorePoolEntryOK s g.rows st
  poolPhys : ∀ st ∈ s.stores.val, StorePhysOK st s.t.scope.nodes s.env.names
  entry : EntryPhys s
  literals : LiteralAdmission s
  fingerprints : FingerprintsValidFor s s.fingerprints
  constant : s.defer_submit = false ∧ s.recording_deps = false ∧
    s.dep_graph.owner.val = [] ∧ s.env.written = none

/-! ### Part 4: pending jobs (`stateful-layer-rep.md` §4) -/

/-- Non-journal invariants of a queued `parse.Job` (`Session/Reach.lean` `JobOf` stripped of journal fields). -/
structure JobOK (s : parse.Input) (rows : U32 → Option env.Decl) (job : parse.Job) : Prop where
  row : rows job.decl.«name» = some job.decl
  safe : job.decl.unsafe_ = false ∧ job.decl.«partial» = false
  params : job.decl.params.val.Nodup
  dead : job.context.live = false ∧ job.context.generation.val ≤ s.generations.val
  known : KnownResolutions s.env job.context job.context.known
  env : EnvOK s.t s.env job.context rows
  closed : TermClosed s.t job.decl.ty ∧ ∀ e ∈ job.value.toList, TermClosed s.t e

/-- Part 4: pending jobs and batch quiescence (under S1: no batch in flight between calls). -/
structure RepJobs (s : parse.Input) (k : Model.K) (g : RepGhost) : Prop where
  quiescent : s.pending.val = [] ∧ s.pending_batch = none
  jobs : ∀ job ∈ s.jobs.val, JobOK s g.rows job
  model : RepJobsModel s k g

/-! ### Part 5: failed input caches and jobs (`stateful-layer-rep.md` §5) -/

/-- Failed-input caches (with `contextShape`, which drops out under S2 after re-pin). -/
structure RepCachesFailed (s : parse.Input) : Prop where
  baseHolder : HolderOK s.t s.env s.base_verdicts.1 s.base_verdicts.2
  contextShape : KnownResolutions s.env s.context s.context.known ∧
    s.context.live = false ∧ s.context.generation.val ≤ s.generations.val
  constant : s.defer_submit = false ∧ s.recording_deps = false ∧
    s.dep_graph.owner.val = [] ∧ s.env.written = none

/-- Failed-input jobs (quiescent under S1). -/
structure RepJobsFailed (s : parse.Input) : Prop where
  quiescent : s.pending.val = [] ∧ s.pending_batch = none

/-! ### Assembled `Rep` and `RepFailed` (`stateful-layer-rep.md` §1) -/

/-- Full simulation relation for an unpoisoned input. -/
def Rep (s : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat) : Prop :=
  s.transaction_failed = false ∧ k.failed = false ∧
  RepPhys s g.rows ∧
  RepRows s k g ∧
  RepMarks s k g ctr ∧
  RepCaches s g ∧
  RepJobs s k g

/-- Forward half of `RepRows` carried by `RepFailed` (co-signed Flag 2a-4): every accepted row in
`allRows k.entries` (lifted to `k.effectiveRows` under M6 module views) remains physically present
in `g.rows` and denotes it, while tolerating leftover debris rows from a failed run. -/
def RepRowsForward (s : parse.Input) (k : Model.K) (g : RepGhost) : Prop :=
  ∀ r ∈ Model.allRows k.entries, ∃ h raw, g.rows h = some raw ∧ DenotesRow s raw r

/-- Simulation relation for a failed (poisoned) input, strong enough for `rollback`, builders,
and inspections (`get_decl`). -/
def RepFailed (s : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat) : Prop :=
  s.transaction_failed = true ∧ k.failed = true ∧
  RepPhysFailed s g.rows ∧
  RepRowsForward s k g ∧
  RepMarks s k g ctr ∧
  RepCachesFailed s ∧
  RepJobsFailed s

end Layered.Stateful
