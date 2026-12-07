# Stateful layer: the simulation relation, parts 2 to 4

This file gives the Lean text of the simulation relation `Rep` and of the failed-input relation `RepFailed` of the [stateful layer plan](stateful-layer-plan.md), for the parts that do not depend on the two open decisions: the transactions and checkpoint tokens (part 2), the caches (part 3) and the pending jobs (part 4). Part 1, the term-store and name-table invariants and the denotation of handles, is in [stateful-layer-frame.md](stateful-layer-frame.md). Clauses that name the model's types are placeholders, collected in section 6.

The text has not been compiled. Existing predicates are cited with their file and line on the proof trunk `4a07cef17c`, under `kernel/verification/refinement/layered/Layered/`. Rust references are to `kernel/src` at `f7b82d7bdb`. Each clause names the rows of the [field table](stateful-layer-fields.md) it covers. `[S1]` to `[S5]` mark a clause that changes if that simplification lands, with the text after the arrow.

## 1. Shape

```lean
/-- What the proof remembers of one open checkpoint. -/
structure SavedMark where
  inpC    : parse.Input                    -- the input the checkpoint call returned
  cp      : parse.transaction.Checkpoint   -- the token it returned
  tokenId : Nat                            -- the host's name for that token
  e0      : env.Environment                -- the environment journal's snapshot
  rowsC   : U32 → Option env.Decl          -- the rows of `inpC.env`

/-- Ghost data of the relation: remembered by the proof, stored by neither the Rust nor the model. -/
structure RepGhost where
  rows  : U32 → Option env.Decl            -- the rows of the input's environment
  marks : List SavedMark                   -- the open checkpoints, innermost first

def Rep (s : parse.Input) (k : K) (g : RepGhost) (ctr : Nat) : Prop :=
  s.transaction_failed = false ∧ k.failed = false ∧
  RepPhys s g.rows ∧            -- part 1, physical half (stateful-layer-frame.md)
  RepRows s k g ∧               -- part 1, the rows denote the model's entries (placeholder, section 6)
  RepMarks s k g ctr ∧          -- part 2
  RepCaches s g ∧               -- part 3
  RepJobs s k g                 -- part 4

def RepFailed (s : parse.Input) (k : K) (g : RepGhost) (ctr : Nat) : Prop :=
  s.transaction_failed = true ∧ k.failed = true ∧
  RepPhysFailed s g.rows ∧      -- part 1 (stateful-layer-frame.md)
  RepMarks s k g ctr ∧          -- part 2, unchanged
  RepCachesFailed s ∧           -- section 5
  RepJobsFailed s               -- section 5
```

`ctr` is the value of the process-wide counter `CHECKPOINTS` (`parse/transaction.rs:8-14`). It is the only state shared between inputs.

## 2. Part 2: transactions and checkpoint tokens

Covers the rows `transaction`, `dependency_undo` and the journals of `env`, `names`, `levels`, `exprs`, `views` (field table 1.1, 1.2, 1.5) and the nine fields of the token (field table 7).

```lean
/-- What holds of the input a checkpoint returned, `below` marks older than it. It is what makes
the input a rollback restores satisfy `Rep` again. -/
structure MarkOK (below : Nat) (m : SavedMark) : Prop where
  phys       : RepPhys m.inpC m.rowsC
  views      : ViewsIdle m.inpC (below + 1)                               -- Session/Core.lean:66
  live       : EnvOK m.inpC.t m.inpC.env synthetic.Context.LIVE m.rowsC   -- Check/EnvInvariant.lean
  idle       : m.inpC.jobs.val = [] ∧ m.inpC.pending.val = [] ∧ m.inpC.pending_batch = none ∧
               m.inpC.transaction_failed = false ∧ m.inpC.env.checking_cache = none
  entry      : EntryPhys m.inpC ∧ m.inpC.defer_submit = false             -- Check/EntryPhysCore.lean:24
  literals   : LiteralAdmission m.inpC                                    -- Check/NdjsonDeps.lean:1423
  baseHolder : HolderOK m.inpC.t m.inpC.env m.inpC.base_verdicts.1 m.inpC.base_verdicts.2
  -- the token's fields, one clause each (field table 7)
  owner      : m.inpC.transaction = some m.cp.owner
  terms      : term.Terms.checkpoint m.inpC.t = Result.ok m.cp.terms
  names      : m.cp.names.val = arenaLen m.inpC.env.names
  memoLen    : m.cp.dependencies.val = m.inpC.dependencies.len.val
  count      : m.cp.count = m.inpC.count
  stringFlag : m.cp.string_package = m.inpC.string_package
  viewsMark  : m.cp.views.current = none
  -- the journal's snapshot is the environment at the mark
  agrees     : EnvAgrees m.inpC.env m.e0                                  -- Check/EnvTransaction.lean:133

/-- Unmarking the nodes logged since the mark gives the dependency memo the mark saved. -/
def DepUndoAt (s : parse.Input) (m : SavedMark) : Prop :=
  m.cp.dependency_undo.val ≤ s.dependency_undo.val.length ∧
  ∀ j : Nat, memoFlag m.inpC.dependencies j =
    (memoFlag s.dependencies j &&
      !(s.dependency_undo.val.drop m.cp.dependency_undo.val).any (fun e => e.val == j))

structure RepMarks (s : parse.Input) (k : K) (g : RepGhost) (ctr : Nat) : Prop where
  mark        : ∀ i m, g.marks[i]? = some m → MarkOK (g.marks.length - 1 - i) m
  -- the chain of tokens
  transaction : s.transaction = g.marks.head?.map (·.cp.owner)
  parents     : ∀ i m, g.marks[i]? = some m → m.cp.parent = g.marks[i + 1]?.map (·.cp.owner)
  owners      : (g.marks.map (·.cp.owner)).Nodup ∧ ∀ m ∈ g.marks, m.cp.owner.val ≤ ctr
  -- what rollback reads of the current input
  journaled   : EnvJournaled s.env (g.marks.reverse.map (·.e0))           -- Check/EnvTransaction.lean:145
  chain       : (g.marks.reverse.map (·.inpC.t) ++ [s.t]).Pairwise TermsPrefix      -- Session/Reach.lean:137
  nameChain   : (g.marks.reverse.map (·.inpC.env) ++ [s.env]).Pairwise NamesPrefix  -- Check/EnvTransaction.lean:140
  depUndo     : ∀ m ∈ g.marks, DepUndoAt s m
  outermost   : g.marks = [] → s.dependency_undo.val = []
  -- fields no call in scope writes, equal at every mark
  constant    : ∀ m ∈ g.marks, m.inpC.base_verdicts = s.base_verdicts ∧ m.inpC.root = s.root ∧
                  m.inpC.threads = s.threads
  -- the model's marks (placeholder, section 6): `g.marks.length = k.marks.length`, and the rows of
  -- the i-th mark's input denote the entries of `k` up to its i-th mark
  model       : RepMarksModel k g
```

`MarkOK` is `FrameReach` (`Session/Reach.lean:142-160`) without its two clauses about the journal of the Rust prefix (`event`, `cut`), and with `count` and `viewsMark`, which rollback restores (`parse/transaction.rs:588,590`) and `FrameReach` does not state. `DepUndoAt` is `DepUndoOK` (`Session/Reach.lean:163-166`) on the new record. `chain` and `nameChain` are what [stateful-layer-frame.md](stateful-layer-frame.md) calls `ArenasExtend`; a handle that denotes at a mark denotes the same tree in `s` by its `Denotes.mono`.

**The tokens the host holds.** A `Checkpoint` is a value of the host's state, not of the input. The clause that ties it to the marks is stated on the host's token table, once per session state `σ`:

```lean
def RepTokens (σ : HostState) (iid : InputId) (g : RepGhost) : Prop :=
  ∀ m ∈ g.marks, σ.tokens m.tokenId = some m.cp
```

The simulation theorem of rollback and of commit takes the token from that table. With `transaction` and `owners.1`, `owns_checkpoint` (`parse/transaction.rs:522-528`) returning `Ok` then identifies the token as the innermost mark's.

**The counter.** The simulation theorem of checkpoint has `ctr` before and `ctr + 1` after, and the new token's owner is `ctr + 1` (`next_checkpoint`, `parse/transaction.rs:11-14`). `owners.2` at the entry gives that it differs from every open owner. No other call changes `ctr`.

**`[S1]`** No clause of part 2 changes. The `idle` clause of `MarkOK` already holds at a checkpoint, which flushes first.

## 3. Part 3: caches

Covers field table 1.3 (`stores`, `large_checking_release`) and 1.4, and the constant fields of 1.1 to 1.3.

```lean
structure RepCaches (s : parse.Input) (g : RepGhost) : Prop where
  -- spelling context: `context`, `context_source`, `context_reset`, `generations`
  cached       : CachedContextOK s                                        -- Check/PackageContext.lean:17
  -- package store: `checks`
  checksReset  : s.checks.generation = none
  checksGuard  : ∀ W' ev', NativeOK W' ⟨s.checks, ev'⟩ → StoreInv W' Ghost.init s.checks ev'
  checksHolder : HolderOK s.t s.env s.checks.verdict_known s.checks.native     -- Check/VerdictProvenance.lean:44
  -- the base's verdicts: `base_verdicts`
  baseHolder   : HolderOK s.t s.env s.base_verdicts.1 s.base_verdicts.2
  -- the workers' pool: `stores`
  pool         : ∀ st ∈ s.stores.val, StorePoolEntryOK s g.rows st             -- Check/StorePool.lean:28
  -- dependency marks, reader tables and the open mutual block:
  -- `dependencies`, `names`, `levels`, `exprs`, `recording_deps`, `dep_graph`, `clique`
  entry        : EntryPhys s                                              -- Check/EntryPhysCore.lean:24
  -- the string-package flag and the literals of marked roots: `string_package`
  literals     : LiteralAdmission s                                       -- Check/NdjsonDeps.lean:1423
  -- theorem fingerprints: `fingerprints`
  fingerprints : FingerprintsValidFor s s.fingerprints                    -- Check/Fingerprints.lean:519
  -- fields at their initial value on a session input
  constant     : s.defer_submit = false ∧ s.env.checking_cache = none ∧ s.env.written = none
```

**Fields with no clause, and why.**

- **The seven universe-scope fields** (`level_param_ids`, `level_masks`, `param_mask_table`, `param_mask_ids`, `expr_param_ok`, `param_todo`, `param_marked`). The fast universe-scope test `params_within_fast` (`parse.rs:1263-1348`) is a filter in front of the engine's check of the same declaration, and no proof on the trunk uses its answer: the only fact proved about it and used is that it changes nothing but these fields (`params_within_fast_frame`, `Check/UniverseScopeFrame.lean:119-124`, used at `Check/InstallDecls.lean:462-465` and `Check/InstallFrame.lean:226-238`; *read*). A wrong entry can only make the kernel refuse or panic (`parse.rs:1255`), never accept what the engine would refuse; that last step is *inferred* from the trunk's proofs for constants going through without the answer, and is to be confirmed when the constants' simulation proof is written. So these fields are unconstrained in `Rep` and in `RepFailed`, although three of them survive a rollback. This replaces the injectivity clause the plan's section 3.3 lists for them; the plan is to be corrected.
- **`dep_todo`**: emptied at each use before it is read (`parse.rs:1539-1541`).
- **`large_checking_release`**: a flag for the caller, read by no check.
- **`threads`**: constant; it is in `RepMarks.constant`.

**What each clause is used for at the entry of a call**, from the read marks of the field table:

| Clause | Read by |
|---|---|
| `cached` | a deferred declare, a flagged declare, a mutual block, each stage of an inductive block. Not by a query or a quotient member, which run at the live context. |
| `checksGuard`, `checksHolder` | an inductive block (`package_store`, `parse.rs:1936-1944`). |
| `baseHolder` | an inductive block, a flush (`pooled_store`, `:1893-1898`), a query (`pooled_verdicts`, `:1900-1913`). |
| `pool` | a flush, for the stores handed to workers; a query, for their verdicts only. |
| `entry`, `literals` | every declare that marks dependencies; a block at its final validation. |
| `fingerprints` | a declare of a theorem. |

**Conditional forms.**

- **`[S2]`** `cached` → `ContextOK s`, with `context_source` and `context_reset` gone:

  ```lean
  def ContextOK (s : parse.Input) : Prop :=
    KnownResolutions s.env s.context s.context.known ∧                    -- Check/EnvInvariant.lean:147
    s.context.live = false ∧ s.context.generation.val ≤ s.generations.val ∧
    ∀ text, SpellingText text → ∀ o, parse.views.Input.spelling s text = Result.ok o →
      synthetic.resolve s.env s.context text = Result.ok o
  ```

  It is `CachedContextOK` with its two antecedents removed. `PoolEligible.captured` (`Check/StorePool.lean:18`) loses its premise `inp.context_reset = false`.
- **`[S3]`** `checksReset`, `checksGuard`, `checksHolder` → one clause, `HolderOK s.t s.env s.package_verdicts.1 s.package_verdicts.2`.
- **`[S4]`** In `StorePoolEntryOK`, the first disjunct (a store of no generation) → `s.generation = none ∧ HolderOK inp.t inp.env s.verdict_known s.native`. Its third conjunct, that the store's values hold in every world, is no longer needed: `for_context` then resets a store of no generation before any value is read (`nbe.rs:708-715`).
- **`[S1]`** `pool` is unchanged, but `PoolEligible.batch` (`Check/StorePool.lean:20-21`) has no instance at a call boundary, since no batch is pending there.
- **`[S5]`** No clause of part 3 changes.

## 4. Part 4: pending jobs

Covers `jobs`, `pending`, `pending_batch` (field table 1.3) and the job types (field table 6).

```lean
/-- What holds of one queued job. -/
structure JobOK (s : parse.Input) (rows : U32 → Option env.Decl) (job : parse.Job) : Prop where
  row    : rows job.decl.«name» = some job.decl
  safe   : job.decl.unsafe_ = false ∧ job.decl.«partial» = false
  params : job.decl.params.val.Nodup
  dead   : job.context.live = false ∧ job.context.generation.val ≤ s.generations.val
  known  : KnownResolutions s.env job.context job.context.known
  env    : EnvOK s.t s.env job.context rows
  closed : TermClosed s.t job.decl.ty ∧ ∀ e ∈ job.value.toList, TermClosed s.t e

structure RepJobs (s : parse.Input) (k : K) (g : RepGhost) : Prop where
  job        : ∀ j ∈ s.jobs.val, JobOK s g.rows j
  -- contexts of one generation are one context
  gens       : ∀ j ∈ s.jobs.val, ∀ j' ∈ s.jobs.val,
                 j.context.generation = j'.context.generation → j.context = j'.context
  gensCached : ∀ j ∈ s.jobs.val, j.context.generation = s.context.generation → j.context = s.context
  -- no batch is in flight                                                 [S1]
  quiescent  : s.pending.val = [] ∧ s.pending_batch = none
  -- the queue is the model's unchecked deferred entries, each job with the value and theorem flag
  -- of its declaration, with every constant of its terms among the entries before it, and with a
  -- context that resolves each spelling to the row of that name among the entries before it
  -- (placeholder, section 6)
  model      : RepJobsModel s k g
```

`JobOK` is the part of `JobOf` (`Session/Reach.lean:189-219`) that does not speak of the journal: its fields `row`, `safe`, `params`, `dead`, `known`, `env` and `closed`. The fields of `JobOf` that speak of the journal (`slot`, `isJob`, `body`, `dependencies`, `spell`) are `RepJobsModel`. Its field `tree`, which said that a job's terms lie in the arenas captured before its submission, has no counterpart: the job's terms denote trees by part 1's denotation at the current arenas, and that denotation is kept by growth.

**`[S1]`** Without the simplification, `quiescent` is false after a deferred declare that reaches `BATCH` (`parse.rs:1210-1212`), and the clause is replaced by the three objects that describe a batch in flight between calls: `BatchReach`, `DispatchResults` and `InputReady.returned` (`Session/Reach.lean` on `session-m1`), with `PoolEligible.batch`. They are not restated here. With the simplification, a batch exists only inside a flush, and what a flush needs of it is local to the flush's simulation proof.

**`[S5]`** `JobOK` gains `ConstNameOK`, established at declare. Without it, the reserved-name validation is part of what a flush establishes for each job.

## 5. The failed input

```lean
structure RepCachesFailed (s : parse.Input) : Prop where
  -- the base's verdicts are never written
  baseHolder   : HolderOK s.t s.env s.base_verdicts.1 s.base_verdicts.2
  -- what rollback keeps of the spelling context
  contextShape : KnownResolutions s.env s.context s.context.known ∧
                 s.context.live = false ∧ s.context.generation.val ≤ s.generations.val
  -- fields no call in scope writes and rollback does not restore
  constant     : s.defer_submit = false ∧ s.recording_deps = false ∧ s.dep_graph.owner.val = [] ∧
                 s.env.written = none

structure RepJobsFailed (s : parse.Input) : Prop where
  quiescent : s.pending.val = [] ∧ s.pending_batch = none                 -- [S1]
```

**Why `contextShape` is in the failed relation.** Rollback sets `context_reset` and writes neither `context` nor `generations` (`parse/transaction.rs:599-603`). The input it returns must satisfy `CachedContextOK`, whose fourth conjunct holds because the reset flag is set, and whose first three are these facts about the context the failed input carries. The plan's section 3.3 lists `CachedContextOK` as absent from `RepFailed`; its conditional conjunct is absent, these three are not. `KnownResolutions` at a dead context does not depend on the environment's rows (`resolve_nonlive_env`, `Check/SpellTrack.lean:19`), so the clause survives whatever a refused call left in the environment.

**What is absent, by field**, and what rollback does with it (`parse/transaction.rs:565-603`):

| Field | In `RepCachesFailed` | Rollback |
|---|---|---|
| `checks`, `stores` | nothing | replaced by a default store, an empty pool |
| `context_source`, `context_reset` | nothing | the flag is set, so the next capture recomputes |
| `jobs` | nothing | cleared |
| `dependencies`, `dependency_undo` | nothing beyond `RepMarks.depUndo` | marks undone, memo truncated |
| `fingerprints` | nothing | cleared |
| `string_package`, `count`, `views`, `clique` | nothing | restored from the token, or cleared |
| the reader index maps | nothing beyond `MarkOK.entry` at the mark and the journals | rolled back |
| the seven universe-scope fields | nothing | two cleared, five kept; no clause in either relation (section 3) |

**`[S1]`** Without the simplification, `RepJobsFailed.quiescent` is replaced by `FinishReady s` (`Session/Reach.lean:341` on the trunk): a batch may be in flight when a later call fails, and rollback joins it first (`parse/transaction.rs:567`).

## 6. Placeholders that wait on the model's Lean text

Three clauses name the model's types. Their content is fixed in prose here and becomes Lean text when `K`, `Row` and `Decl` are written.

1. **`RepRows s k g`** (part 1): the rows of `s.env`, in installation order, denote the rows of `k.entries`, checked or not, safe and flagged, with none missing and none extra; `g.rows` is the row function of `s.env`.
2. **`RepMarksModel k g`** (part 2): `g.marks` and `k.marks` have one length, and the rows of the i-th mark's input denote the entries of `k` up to its i-th mark.
3. **`RepJobsModel s k g`** (part 4): `s.jobs`, in order, are the unchecked deferred entries of `k`; each job's value and theorem flag are its declaration's; every constant in a job's type or value is a row of an entry before the job's; and the job's context resolves each kernel spelling to the row of that name among the entries before the job's, or to none.

## 7. Differences from the plan's section 3.3, to be carried back into it

1. The universe-scope tables need no clause, in either relation (section 3).
2. The failed relation keeps three facts about the spelling context (section 5).
3. `RepMarks` needs the token's `count` and the views' mark, and a clause on the host's token table, which is outside the input (section 2).
4. `checks` has no generation at any call boundary (`finish_package`, `parse.rs:991-996`), which is stated as `checksReset` and makes the second branch of the store fact an intra-call matter.
