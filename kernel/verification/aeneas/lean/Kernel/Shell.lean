-- The contract of the kernel's concurrent shell: what proofs may assume about the functions
-- translate.sh leaves opaque because they run threads (`ingest::lines`, `Input::submit`,
-- `Input::finish`). Each is described by a predicate on its sequential behaviour, shown satisfiable
-- by a sequential reference model, and assumed of the opaque function by one axiom.
module
public import Kernel.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.unusedVariables false
set_option linter.style.longLine false
noncomputable section

namespace Kernel.Shell

theorem result_cases {α : Type u} (x : Result α) :
    (∃ v, x = ok v) ∨ (∃ e, x = fail e) ∨ x = div := by
  cases x with
  | ret v => exact .inl ⟨v, rfl⟩
  | vis i k =>
    cases i with
    | fail e =>
      refine .inr (.inl ⟨e, ?_⟩)
      rw [Result.fail_eq_vis]
      congr
      funext p
      exact p.elim
  | div => exact .inr (.inr rfl)

/-! ## `ingest::lines`

The reader thread, its channels and the 4 MiB blocks are not modelled. What `lines` guarantees
is stated relative to the content of the input (the `Read` impl is opaque) and to the consumer
as a function from its state and arguments to its result and next state (the closure is opaque
in the generic signature; `Input::read`'s closure is translated). -/

/-- The byte `\n`. -/
abbrev newline : Std.U8 := 10#u8

/-- The line at the start of `s`: its bytes up to the first newline. -/
def firstLine (s : List Std.U8) : List Std.U8 := s.takeWhile (· ≠ newline)

/-- What the consumer may get for the line at the start of `s`: the input from the start of
the line to the end of its block, that is `s` up to a newline at or after the end of the line,
or all of `s`. -/
def BlockOf (s rest : List Std.U8) : Prop :=
  rest <+: s ∧ (firstLine s).length ≤ rest.length ∧
    (rest.length = s.length ∨ s[rest.length]? = some newline)

/-- `x` reads as the bytes `s` with `R`: every read into a nonempty buffer succeeds, filling a
nonempty prefix of the buffer with the next bytes of `s` while any are left, and reading
nothing once they are exhausted. Inputs whose reads fail are outside the contract. -/
inductive Reads {T : Type u} (R : alloc.io.read.Read T) : T → List Std.U8 → Prop
  | eof {x} :
    (∀ buf : Slice Std.U8, 0 < buf.length → ∃ x' buf', R.read x buf = ok (.Ok 0#usize, x', buf')) →
    Reads R x []
  | data {x s} : s ≠ [] →
    (∀ buf : Slice Std.U8, 0 < buf.length → ∃ n x' buf', R.read x buf = ok (.Ok n, x', buf') ∧
      0 < n.val ∧ n.val ≤ buf.length ∧ buf'.length = buf.length ∧ buf'.val.take n.val = s.take n.val) →
    (∀ (buf : Slice Std.U8) n x' buf', 0 < buf.length → R.read x buf = ok (.Ok n, x', buf') →
      Reads R x' (s.drop n.val)) →
    Reads R x s

section Lines
variable {C : Type u}
  (step : C → Std.U64 × Slice Std.U8 → Result (core.result.Result Std.Usize error_ast.Error × C))

/-- The outcomes of handing the lines of `s`, the first of them numbered `n`, to the consumer
`step` from state `c`: each call gets the line's number and the input from the start of the
line to the end of its block, and returns the line's length. -/
inductive Lines : List Std.U8 → Nat → C → Result (core.result.Result Unit error_ast.Error × C) → Prop
  /-- The input is exhausted. -/
  | done {n c} : Lines [] n c (ok (.Ok (), c))
  /-- The consumer accepts the line; the next line starts after its newline. -/
  | next {s n c len c' out} (ln : Std.U64) (rest : Slice Std.U8) :
    s ≠ [] → ln.val = n → BlockOf s rest.val → step c (ln, rest) = ok (.Ok len, c') →
    len.val = (firstLine s).length → Lines (s.drop (len.val + 1)) (n + 1) c' out → Lines s n c out
  /-- The consumer rejects the line: reading stops with its error. -/
  | stop {s n c e c'} (ln : Std.U64) (rest : Slice Std.U8) :
    s ≠ [] → ln.val = n → BlockOf s rest.val → step c (ln, rest) = ok (.Err e, c') →
    Lines s n c (ok (.Err e, c'))
  /-- The consumer panics. -/
  | panic {s n c e} (ln : Std.U64) (rest : Slice Std.U8) :
    s ≠ [] → ln.val = n → BlockOf s rest.val → step c (ln, rest) = fail e → Lines s n c (fail e)
  /-- The consumer does not terminate. -/
  | hang {s n c} (ln : Std.U64) (rest : Slice Std.U8) :
    s ≠ [] → ln.val = n → BlockOf s rest.val → step c (ln, rest) = div → Lines s n c div
  /-- The consumer returns a length other than its line's: the outcome is unspecified. -/
  | wrong {s n c len c' out} (ln : Std.U64) (rest : Slice Std.U8) :
    s ≠ [] → ln.val = n → BlockOf s rest.val → step c (ln, rest) = ok (.Ok len, c') →
    len.val ≠ (firstLine s).length → Lines s n c out

/-- The reference model: each line is its own block. -/
noncomputable def linesModel (s : List Std.U8) (n : Nat) (c : C) :
    Result (core.result.Result Unit error_ast.Error × C) :=
  if hs : s = [] then ok (.Ok (), c)
  else if hb : (firstLine s).length ≤ Usize.max ∧ n ≤ UScalar.cMax .U64 then do
    let (r, c') ← step c (U64.ofNat n hb.2, Slice.from (firstLine s) hb.1)
    match r with
    | .Err e => ok (.Err e, c')
    | .Ok len =>
      if len.val = (firstLine s).length then linesModel (s.drop (len.val + 1)) (n + 1) c'
      else ok (.Ok (), c')
  else div
termination_by s.length
decreasing_by
  cases s with
  | nil => contradiction
  | cons => simp

theorem firstLine_le (s : List Std.U8) : (firstLine s).length ≤ s.length :=
  (List.takeWhile_prefix _).length_le

theorem blockOf_firstLine (s : List Std.U8) : BlockOf s (firstLine s) := by
  refine ⟨List.takeWhile_prefix _, Nat.le_refl _, ?_⟩
  induction s with
  | nil => simp [firstLine]
  | cons b s ih =>
    simp only [firstLine] at ih ⊢
    by_cases h : b = newline
    · rw [List.takeWhile_cons_of_neg (by simp [h])]; simp [h]
    · rw [List.takeWhile_cons_of_pos (by simpa using h)]; simpa using ih

theorem usize_max_le : Usize.max ≤ UScalar.cMax .U64 := by
  rcases Usize.bounds_eq with h | h <;>
    simp [h, UScalar.cMax, UScalar.rMax, U64.rMax, U32.max_eq, U64.max_eq]

theorem linesModel_lines (s : List Std.U8) (n : Nat) (c : C) (hn : 1 ≤ n)
    (hs : n + s.length ≤ Usize.max + 1) : Lines step s n c (linesModel step s n c) := by
  rw [linesModel]
  by_cases h0 : s = []
  · subst h0; simp only [↓reduceDIte]; exact .done
  have hb : (firstLine s).length ≤ Usize.max ∧ n ≤ UScalar.cMax .U64 := by
    have := firstLine_le s; have := usize_max_le
    have : s.length ≠ 0 := by simpa using h0
    omega
  simp only [h0, hb, and_self, ↓reduceDIte]
  have hln : (U64.ofNat n hb.2).val = n := by simp
  have hrest : BlockOf s (Slice.from (firstLine s) hb.1).val := by simpa using blockOf_firstLine s
  rcases result_cases (step c (U64.ofNat n hb.2, Slice.from (firstLine s) hb.1)) with
    ⟨⟨r, c'⟩, h⟩ | ⟨e, h⟩ | h
  · rw [h, bind_ok]
    cases r with
    | Err e => exact .stop _ _ h0 hln hrest h
    | Ok len =>
      show Lines step s n c (if len.val = (firstLine s).length then
        linesModel step (s.drop (len.val + 1)) (n + 1) c' else ok (.Ok (), c'))
      by_cases hl : len.val = (firstLine s).length
      · simp only [hl, ↓reduceIte]
        refine .next _ _ h0 hln hrest h hl (hl ▸ linesModel_lines _ _ _ (by omega) ?_)
        have : s.length ≠ 0 := by simpa using h0
        simp; omega
      · simp only [hl, ↓reduceIte]
        exact .wrong _ _ h0 hln hrest h hl
  · rw [h, bind_fail]; exact .panic _ _ h0 hln hrest h
  · rw [h, bind_div]; exact .hang _ _ h0 hln hrest h
termination_by s.length
decreasing_by
  cases s with
  | nil => contradiction
  | cons => simp

end Lines

/-- A nonempty buffer. -/
def oneByte : Slice Std.U8 := Slice.from [0#u8] (by scalar_tac)

theorem Reads.unique {T : Type u} {R : alloc.io.read.Read T} {x s s'} (h : Reads R x s)
    (h' : Reads R x s') : s = s' := by
  have pos : 0 < oneByte.length := by simp [oneByte]
  induction h generalizing s' with
  | eof hr =>
    cases h' with
    | eof => rfl
    | data hs' hr' =>
      obtain ⟨x1, b1, e1⟩ := hr oneByte pos
      obtain ⟨n, x2, b2, e2, hn, -⟩ := hr' oneByte pos
      rw [e1] at e2; simp at e2; simp [← e2.1] at hn
  | @data x s hs hr hrec ih =>
    cases h' with
    | eof hr' =>
      obtain ⟨x1, b1, e1⟩ := hr' oneByte pos
      obtain ⟨n, x2, b2, e2, hn, -⟩ := hr oneByte pos
      rw [e1] at e2; simp at e2; simp [← e2.1] at hn
    | data hs' hr' hrec' =>
      obtain ⟨n, x1, b1, e1, -, -, -, ht⟩ := hr oneByte pos
      obtain ⟨n', x1', b1', e1', -, -, -, ht'⟩ := hr' oneByte pos
      rw [e1] at e1'; simp at e1'; obtain ⟨rfl, rfl, rfl⟩ := e1'
      rw [← List.take_append_drop n.val s, ← List.take_append_drop n.val s', ← ht, ← ht',
        ih oneByte n x1 b1 pos e1 (hrec' oneByte n x1 b1 pos e1)]

open Classical in
/-- The reference model of `lines`: the lines of the input as `linesModel` hands them over. -/
def linesRef {T0 : Type u} {T1 : Type v} (R : alloc.io.read.Read T0)
    (F : core.ops.function.FnMut T1 (Std.U64 × Slice Std.U8) (core.result.Result Std.Usize error_ast.Error))
    (x : T0) (c : T1) : Result (core.result.Result Unit error_ast.Error) :=
  if h : ∃ s, Reads R x s then do let (r, _) ← linesModel F.call_mut (Classical.choose h) 1 c; ok r
  else div

/-- `lines` reads the input with `R` and hands its lines, numbered from 1, to the consumer `F`
in order, stopping at the first error (`Lines`), for inputs that read as at most `Usize.max`
bytes. -/
def LinesSpec (lines : ∀ {T0 : Type u} {T1 : Type v}, alloc.io.read.Read T0 →
    core.ops.function.FnMut T1 (Std.U64 × Slice Std.U8) (core.result.Result Std.Usize error_ast.Error) →
    T0 → T1 → Result (core.result.Result Unit error_ast.Error)) : Prop :=
  ∀ {T0 : Type u} {T1 : Type v} (R : alloc.io.read.Read T0) F (x : T0) (c : T1) s,
    Reads R x s → s.length ≤ Usize.max →
    ∃ out, Lines F.call_mut s 1 c out ∧ lines R F x c = (do let (r, _) ← out; ok r)

/-- One call of `Input::read`'s line consumer: its result and next state. -/
def readStep {T0 : Type u} (R : alloc.io.read.Read T0) (c : parse.Input.read_inner.closure T0)
    (a : Std.U64 × Slice Std.U8) :
    Result (core.result.Result Std.Usize error_ast.Error × parse.Input.read_inner.closure T0) := do
  let (r, c', _) ←
    parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutPairU64Shared3SliceU8ResultUsizeError.call_mut R c a
  ok (r, c')

/-- `lines` as `Input::read` calls it, with its consumer: as `LinesSpec`, giving back the final
state of the consumer for each of its captured borrows (the line count, the `Input`, the
decoder). -/
def ReadLinesSpec (lines : ∀ {T0 : Type u}, alloc.io.read.Read T0 → alloc.io.read.Read T0 → T0 →
    parse.Input.read_inner.closure T0 → Result (core.result.Result Unit error_ast.Error ×
      parse.Input.read_inner.closure T0 × parse.Input.read_inner.closure T0 × parse.Input.read_inner.closure T0)) : Prop :=
  ∀ {T0 : Type u} (R : alloc.io.read.Read T0) (x : T0) c s, Reads R x s → s.length ≤ Usize.max →
    ∃ out, Lines (readStep R) s 1 c out ∧
      lines R R x c = (do let (r, c') ← out; ok (r, c', c', c'))

theorem linesRef_spec : LinesSpec.{u, v} @linesRef := by
  intro T0 T1 R F x c s hr hlen
  have h : ∃ s, Reads R x s := ⟨s, hr⟩
  refine ⟨_, linesModel_lines _ s 1 c (Nat.le_refl _) (by omega), ?_⟩
  simp only [linesRef, h, ↓reduceDIte]
  rw [(Classical.choose_spec h).unique hr]

open Classical in
/-- The reference model of `lines` as `Input::read` calls it. -/
def readLinesRef {T0 : Type u} (R _ : alloc.io.read.Read T0) (x : T0)
    (c : parse.Input.read_inner.closure T0) :
    Result (core.result.Result Unit error_ast.Error × parse.Input.read_inner.closure T0 ×
      parse.Input.read_inner.closure T0 × parse.Input.read_inner.closure T0) :=
  if h : ∃ s, Reads R x s then do
    let (r, c') ← linesModel (readStep R) (Classical.choose h) 1 c
    ok (r, c', c', c')
  else div

theorem readLinesRef_spec : ReadLinesSpec.{u} @readLinesRef := by
  intro T0 R x c s hr hlen
  have h : ∃ s, Reads R x s := ⟨s, hr⟩
  refine ⟨_, linesModel_lines _ s 1 c (Nat.le_refl _) (by omega), ?_⟩
  simp only [readLinesRef, h, ↓reduceDIte]
  rw [(Classical.choose_spec h).unique hr]

/-- The trusted contract of `ingest::lines`. -/
axiom lines_spec : LinesSpec.{u, v} @ingest.lines.{u, v}

/-- The trusted contract of `ingest::lines` as `Input::read` calls it. -/
axiom read_lines_spec : ReadLinesSpec.{u} @ingest.linesT0read_innerclosure.{u}

/-! ## `Input::submit` and `Input::finish`

`submit` joins the previous batch, then hands the queued jobs to worker threads and returns;
`finish` joins the workers. Thread handles are opaque: what joining one yields is
`joinResult`, which only these axioms constrain. The specifications take it as a parameter
`joined`; `submit_consistent` shows `SubmitSpec` satisfiable for every `joined` under which
any outcome is that of some handle, as when handles are read as their outcomes.
`finish_first_error` states what the two promise together: the result of a batch is the error
of its first failing job, as one worker checking the jobs in order finds it. -/

/-- What a worker yields: its first error, keyed by the first job of the run it occurred in,
and its value store. -/
abbrev Outcome := core.result.Result Unit (Std.Usize × error_ast.Error) × nbe.Store

abbrev Handle := std.thread.join_handle.JoinHandle Outcome

/-- What joining a worker's handle yields: `some` of the worker's outcome, `none` if the worker
panicked, `div` if it never ends. -/
opaque joinResult : Handle → Result (Option Outcome) := fun _ => div

/-- The result of `x`, with a panic caught as `none`. -/
def caught {α : Type u} (x : Result α) : Result (Option α) :=
  match x.match with
  | .ok v => ok (some v)
  | .vis _ _ => ok none
  | .div => div

/-- The error of a panicked worker. -/
def workerPanic : Result error_ast.Error :=
  core.convert.IntoFrom.into error_ast.Error.Insts.CoreConvertFromShared0Str (toStr "worker panic")

/-- Join the handles in order onto the combined result `acc` and the kept `stores`: each
worker's result is added to `acc` and its store kept; a panicked worker adds an error before
every job's. -/
def joinAll (joined : Handle → Result (Option Outcome)) :
    List Handle → verified_driver.Results error_ast.Error → alloc.vec.Vec nbe.Store →
    Result (verified_driver.Results error_ast.Error × alloc.vec.Vec nbe.Store)
  | [], acc, stores => ok (acc, stores)
  | h :: hs, acc, stores => do
    let o ← joined h
    match o with
    | some (r, store) => do
      let acc ← acc.add r
      let stores ← stores.push store
      joinAll joined hs acc stores
    | none => do
      let e ← workerPanic
      let acc ← acc.add (.Err (0#usize, e))
      joinAll joined hs acc stores

/-- `finish`: join the pending workers in order, combining their results as `Results::add` and
`Results::finish` do, and keep their stores for the next batch. -/
def finishModel (joined : Handle → Result (Option Outcome)) (i : parse.Input) :
    Result (core.result.Result Unit error_ast.Error × parse.Input) := do
  let acc ← verified_driver.Results.Insts.CoreDefaultDefault.default _
  let (acc, stores) ← joinAll joined i.pending.val acc i.stores
  let r ← verified_driver.Results.finish acc
  ok (r, { i with pending := alloc.vec.Vec.new _, stores })

def FinishSpec (joined : Handle → Result (Option Outcome))
    (finish : parse.Input → Result (core.result.Result Unit error_ast.Error × parse.Input)) : Prop :=
  finish = finishModel joined

theorem finishModel_spec (joined : Handle → Result (Option Outcome)) :
    FinishSpec joined (finishModel joined) := rfl

/-- The workers' setup in `submit`, for `k` workers: in order, each gets a fork of the frozen
terms `t` and the last of `stores` (a new store once they run out); the stores left. -/
def forkWorkers (t : term.Terms) : Nat → alloc.vec.Vec nbe.Store →
    Result (List (term.Terms × nbe.Store) × alloc.vec.Vec nbe.Store)
  | 0, stores => ok ([], stores)
  | k + 1, stores => do
    let terms ← term.Terms.fork t
    let (store, stores) ← match stores.val.getLast? with
      | some store =>
        ok (store, alloc.vec.Vec.from stores.val.dropLast (by have := stores.property; simp; omega))
      | none => do
        let store ← nbe.Store.Insts.CoreDefaultDefault.default
        ok (store, stores)
    let (workers, stores) ← forkWorkers t k stores
    ok ((terms, store) :: workers, stores)

/-- A batch handed to workers. -/
structure Batch where
  jobs : alloc.vec.Vec parse.Job
  /-- The environment the workers check against. -/
  env : env.Environment
  /-- Each worker's terms and the value store it starts from. -/
  workers : List (term.Terms × nbe.Store)
  /-- The `Input` once the batch is handed off, but for the workers' handles. -/
  input : parse.Input

/-- The sequential part of `submit` once the previous batch is joined and jobs are queued:
freeze the terms, take the jobs, snapshot the environment and set up the workers. -/
def prepare (i : parse.Input) : Result Batch := do
  let t ← term.Terms.freeze i.t
  let (snapshot, e) ← env.Environment.snapshot_for_checking i.env
  let n ← verified_driver.workers i.threads.inner.val (alloc.vec.Vec.len i.jobs)
  let (workers, stores) ← forkWorkers t n.val i.stores
  ok { jobs := i.jobs, env := snapshot, workers,
       input := { i with t, env := e, jobs := alloc.vec.Vec.new _, stores } }

/-- A worker checking the runs `runs` (each the jobs from `a` to `b`) in order with
`check_run`, stopping at the first error, which it reports keyed by `a`: its result and final
store. A store left by a panic is not kept. -/
def checkRuns (snapshot : env.Environment) (jobs : alloc.vec.Vec parse.Job)
    (base : Std.Usize × Std.Usize) :
    List (Std.Usize × Std.Usize) → term.Terms → nbe.Store → Result Outcome
  | [], _, store => ok (.Ok (), store)
  | (a, b) :: runs, t, store => do
    let run := Slice.from ((jobs.val.drop a.val).take (b.val - a.val))
      (by have := jobs.property; simp; omega)
    let o ← caught (parse.check_run t snapshot store run base)
    match o with
    | some (.Ok (), t, store) => checkRuns snapshot jobs base runs t store
    | some (.Err e, _, store) => ok (.Err (a, e), store)
    | none => do
      let e ← workerPanic
      let store ← nbe.Store.Insts.CoreDefaultDefault.default
      ok (.Err (a, e), store)

/-- A worker from its terms and store; `check_run` rewinds its terms to their checkpoint at
the worker's start. -/
def worker (snapshot : env.Environment) (jobs : alloc.vec.Vec parse.Job)
    (runs : List (Std.Usize × Std.Usize)) (w : term.Terms × nbe.Store) : Result Outcome := do
  let base ← term.Terms.checkpoint w.1
  checkRuns snapshot jobs base runs w.1 w.2

/-- `L` cuts the jobs from `a` to `n` into runs of consecutive jobs, in order. -/
inductive Runs : Nat → Nat → List (Std.Usize × Std.Usize) → Prop
  | nil {n} : Runs n n []
  | cons {a b : Std.Usize} {n L} : a.val < b.val → Runs b.val n L → Runs a.val n ((a, b) :: L)

/-- The runs among the first `owner.length` of `L` that worker `w` claimed: run `k` went to
worker `owner[k]`. -/
def claims (L : List (Std.Usize × Std.Usize)) (owner : List Nat) (w : Nat) :
    List (Std.Usize × Std.Usize) :=
  (L.zip owner).filterMap fun (run, o) => if o = w then some run else none

/-- The handles `hs` are batch `b`'s workers at work on the runs `L`, which cut the jobs into
runs of consecutive jobs (of unspecified lengths): the workers claim runs in order, run `k`
going to worker `owner[k]`, until all are claimed or every worker has stopped at an error; each
worker checks the runs it claimed in order. -/
def SpawnedOn (joined : Handle → Result (Option Outcome)) (b : Batch) (hs : List Handle)
    (L : List (Std.Usize × Std.Usize)) (owner : List Nat) : Prop :=
  hs.length = b.workers.length ∧ Runs 0 b.jobs.length L ∧ owner.length ≤ L.length ∧
    (∀ o ∈ owner, o < hs.length) ∧
    (∀ w h ws, hs[w]? = some h → b.workers[w]? = some ws →
      joined h = caught (worker b.env b.jobs (claims L owner w) ws)) ∧
    (owner.length < L.length → ∀ h ∈ hs, ∀ store, joined h ≠ ok (some (.Ok (), store)))

/-- The handles `hs` are batch `b`'s workers at work on some cut of its jobs. -/
def Spawned (joined : Handle → Result (Option Outcome)) (b : Batch) (hs : List Handle) : Prop :=
  ∃ L owner, SpawnedOn joined b hs L owner

/-- `submit` given the hand-off of a batch to new workers `spawn`. -/
def submitModel (finish : parse.Input → Result (core.result.Result Unit error_ast.Error × parse.Input))
    (spawn : Batch → Result (core.result.Result Unit error_ast.Error × parse.Input)) (i : parse.Input) :
    Result (core.result.Result Unit error_ast.Error × parse.Input) := do
  let (r, i) ← finish i
  match r with
  | .Err e => ok (.Err e, i)
  | .Ok () =>
    if i.jobs.length = 0 then ok (.Ok (), i)
    else do
      let b ← prepare i
      spawn b

/-- `submit` joins the previous batch with `finish`, then hands the queued jobs to workers: the
new state keeps the workers' handles, or, if a worker thread cannot be created, `submit` fails
with an error and leaves the state unspecified. -/
def SubmitSpec (joined : Handle → Result (Option Outcome))
    (finish submit : parse.Input → Result (core.result.Result Unit error_ast.Error × parse.Input)) :
    Prop :=
  ∃ spawn, (∀ b, (∃ hs : alloc.vec.Vec Handle, Spawned joined b hs.val ∧
      spawn b = ok (.Ok (), { b.input with pending := hs })) ∨ ∃ e i, spawn b = ok (.Err e, i)) ∧
    submit = submitModel finish spawn

/-- The reference cut of a batch: one run of all its jobs. -/
def wholeRun (b : Batch) : List (Std.Usize × Std.Usize) :=
  if b.jobs.length = 0 then [] else [(0#usize, alloc.vec.Vec.len b.jobs)]

/-- The reference claims: worker 0 claims the one run. -/
def firstWorker (b : Batch) : List Nat := if b.jobs.length = 0 ∨ b.workers = [] then [] else [0]

open Classical in
/-- The reference hand-off: worker 0 checks the whole batch as one run; `pick` gives a handle
that yields a given outcome. -/
def spawnModel (pick : Result (Option Outcome) → Handle) (b : Batch) :
    Result (core.result.Result Unit error_ast.Error × parse.Input) :=
  let hs := b.workers.zipIdx.map fun p =>
    pick (caught (worker b.env b.jobs (claims (wholeRun b) (firstWorker b) p.2) p.1))
  if h : hs.length ≤ Usize.max then ok (.Ok (), { b.input with pending := alloc.vec.Vec.from hs h })
  else ok (.Err (.Invalid default), b.input)

theorem submit_consistent (joined : Handle → Result (Option Outcome))
    (pick : Result (Option Outcome) → Handle) (hpick : ∀ v, joined (pick v) = v)
    (finish : parse.Input → Result (core.result.Result Unit error_ast.Error × parse.Input)) :
    SubmitSpec joined finish (submitModel finish (spawnModel pick)) := by
  refine ⟨_, fun b => ?_, rfl⟩
  simp only [spawnModel]
  split
  · rename_i hlen
    left
    refine ⟨_, ?_, rfl⟩
    simp only [alloc.vec.Vec.from_val]
    clear hlen
    refine ⟨wholeRun b, firstWorker b, by rw [List.length_map, List.length_zipIdx],
      ?_, ?_, ?_, ?_, ?_⟩
    · unfold wholeRun
      split
      · rename_i h0; rw [h0]; exact .nil
      · rename_i h0
        have hl := alloc.vec.Vec.len_val b.jobs
        have : Runs (0#usize).val b.jobs.length [(0#usize, alloc.vec.Vec.len b.jobs)] :=
          .cons (by rw [hl]; exact Nat.pos_of_ne_zero h0) (by rw [hl]; exact .nil)
        simpa using this
    · unfold wholeRun firstWorker
      split <;> split <;> simp_all
    · intro o ho
      unfold firstWorker at ho
      split at ho
      · simp at ho
      · rename_i hw
        simp only [List.mem_singleton] at ho
        subst ho
        have : b.workers ≠ [] := by simp_all
        rw [List.length_map, List.length_zipIdx]
        exact List.length_pos_iff.mpr this
    · intro w h ws hh hw
      rw [List.getElem?_map, List.getElem?_zipIdx, hw] at hh
      rw [Option.map_some, Option.map_some, Option.some.injEq] at hh
      subst hh
      rw [hpick, Nat.zero_add]
    · intro hlt h hh st
      unfold wholeRun firstWorker at hlt
      by_cases h0 : b.jobs.length = 0
      · simp [h0] at hlt
      by_cases hw : b.workers = []
      · rw [hw] at hh; exact absurd hh List.not_mem_nil
      · simp [h0, hw] at hlt
  · right
    exact ⟨_, _, rfl⟩

/-! ### The first failing job

What `finish` reports for a batch `submit` handed to workers (`finish_first_error`): if the
batch succeeds, every run was claimed and every worker checked all its runs without error; if
it fails with `e`, some worker reported `e` at key `k` (or panicked outside its runs, at key 0),
no worker reported an error before `k`, and every run before `k` was claimed. A worker goes past
a run only if `check_run` accepts it (`checkRuns`), so every job before `k` was checked without
error: `e` is the error of the first failing job, the one a single worker finds. -/

theorem caught_some {α : Type u} {x : Result α} {v : α} (h : caught x = ok (some v)) :
    x = ok v := by
  rcases result_cases x with ⟨w, rfl⟩ | ⟨e, rfl⟩ | rfl
  · simp [caught] at h; rw [h]
  · simp [caught] at h
  · simp [caught] at h

theorem bind_eq_ok {α : Type u} {β : Type v} {x : Result α} {f : α → Result β} {v : β}
    (h : bind x f = ok v) : ∃ a, x = ok a ∧ f a = ok v := by
  rcases result_cases x with ⟨w, rfl⟩ | ⟨e, rfl⟩ | rfl
  · exact ⟨w, rfl, by simpa using h⟩
  · simp at h
  · simp at h

/-- The result `Results::add` keeps of the current `c` and the next `n`: the error with the
lesser key, the current one on a tie. -/
def keep {E : Type} :
    core.result.Result Unit (Std.Usize × E) → core.result.Result Unit (Std.Usize × E) →
    core.result.Result Unit (Std.Usize × E)
  | .Ok (), n => n
  | .Err c, .Ok () => .Err c
  | .Err c, .Err n => if n.1.val < c.1.val then .Err n else .Err c

theorem add_eq {E : Type} (s : verified_driver.Results E) (n) :
    verified_driver.Results.add s n = ok { result := keep s.result n } := by
  rcases s with ⟨_ | ⟨k, e⟩⟩ <;> rcases n with _ | ⟨j, e'⟩ <;>
    simp [verified_driver.Results.add, keep]
  by_cases h : j.val < k.val <;> simp [h]

/-- A key no greater than every error key of the result `r`. -/
def KeyBelow {E : Type} (k : Std.Usize) : core.result.Result Unit (Std.Usize × E) → Prop
  | .Ok () => True
  | .Err (j, _) => k.val ≤ j.val

/-- `k` is no greater than the key of what a joined worker reports: its error, or 0 for a
panic. -/
def ReportBelow (k : Std.Usize) : Option Outcome → Prop
  | some (r, _) => KeyBelow k r
  | none => k.val = 0

/-- The joined worker `o` reports the error `e` at key `k`. -/
def Reports (k : Std.Usize) (e : error_ast.Error) : Option Outcome → Prop
  | some (r, _) => r = .Err (k, e)
  | none => k.val = 0

/-- What `joinAll` adds to the combined result for the joined worker `o`. -/
def Yields : Option Outcome → core.result.Result Unit (Std.Usize × error_ast.Error) → Prop
  | some (r, _), n => n = r
  | none, n => ∃ e, n = .Err (0#usize, e)

theorem keep_ok {E : Type} {c n : core.result.Result Unit (Std.Usize × E)}
    (h : keep c n = .Ok ()) : c = .Ok () ∧ n = .Ok () := by
  rcases c with _ | ⟨k, e⟩ <;> rcases n with _ | ⟨j, e'⟩ <;> simp [keep] at h ⊢
  split at h <;> simp at h

theorem keep_err {E : Type} {c n : core.result.Result Unit (Std.Usize × E)} {k e}
    (h : keep c n = .Err (k, e)) : c = .Err (k, e) ∨ n = .Err (k, e) := by
  rcases c with _ | ⟨k0, e0⟩ <;> rcases n with _ | ⟨j, e'⟩ <;> simp [keep] at h
  · obtain ⟨rfl, rfl⟩ := h; exact .inr rfl
  · obtain ⟨rfl, rfl⟩ := h; exact .inl rfl
  · split at h
    · exact .inr (by rw [← h])
    · exact .inl (by rw [← h])

theorem keep_below {E : Type} {c n : core.result.Result Unit (Std.Usize × E)} {k : Std.Usize}
    (h : KeyBelow k (keep c n)) : KeyBelow k c ∧ KeyBelow k n := by
  rcases c with _ | ⟨k0, e0⟩ <;> rcases n with _ | ⟨j, e'⟩
  · exact ⟨trivial, trivial⟩
  · exact ⟨trivial, h⟩
  · exact ⟨h, trivial⟩
  · simp only [keep] at h
    split at h <;> simp only [KeyBelow] at h ⊢ <;> constructor <;> omega

theorem yields_ok {o n} (hy : Yields o n) (h : n = .Ok ()) : ∃ s, o = some (.Ok (), s) := by
  rcases o with _ | ⟨r, s⟩
  · obtain ⟨e, rfl⟩ := hy; simp at h
  · simp only [Yields] at hy; subst hy h; exact ⟨s, rfl⟩

theorem yields_err {o n k e} (hy : Yields o n) (h : n = .Err (k, e)) : Reports k e o := by
  rcases o with _ | ⟨r, s⟩
  · obtain ⟨e', rfl⟩ := hy; simp at h; simp [Reports, ← h.1]
  · simp only [Yields] at hy; subst hy; exact h

theorem yields_below {o n k} (hy : Yields o n) (h : KeyBelow k n) : ReportBelow k o := by
  rcases o with _ | ⟨r, s⟩
  · obtain ⟨e', rfl⟩ := hy; simp [KeyBelow] at h; simp [ReportBelow]; omega
  · simp only [Yields] at hy; subst hy; exact h

/-- Joining the handles keeps the error with the least key over the start `acc` and every
worker's report. -/
theorem joinAll_first {joined : Handle → Result (Option Outcome)} :
    ∀ {hs acc stores acc' stores'}, joinAll joined hs acc stores = ok (acc', stores') →
    (∀ h ∈ hs, ∃ o, joined h = ok o) ∧
    (acc'.result = .Ok () →
      acc.result = .Ok () ∧ ∀ h ∈ hs, ∃ s, joined h = ok (some (.Ok (), s))) ∧
    (∀ k e, acc'.result = .Err (k, e) →
      (acc.result = .Err (k, e) ∨ ∃ h ∈ hs, ∃ o, joined h = ok o ∧ Reports k e o) ∧
      KeyBelow k acc.result ∧ ∀ h ∈ hs, ∀ o, joined h = ok o → ReportBelow k o)
  | [], acc, stores, acc', stores', h => by
    simp only [joinAll, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by simp, fun h => ⟨h, by simp⟩, fun k e h => ⟨.inl h, ?_, by simp⟩⟩
    rw [h]; simp [KeyBelow]
  | h :: hs, acc, stores, acc', stores', hj => by
    simp only [joinAll] at hj
    obtain ⟨o, ho, hj⟩ := bind_eq_ok hj
    obtain ⟨n, hy, stores1, hrest⟩ : ∃ n, Yields o n ∧ ∃ stores1,
        joinAll joined hs { result := keep acc.result n } stores1 = ok (acc', stores') := by
      rcases o with _ | ⟨r, store⟩
      · obtain ⟨e0, -, hj⟩ := bind_eq_ok hj
        rw [add_eq, bind_ok] at hj
        exact ⟨_, ⟨e0, rfl⟩, _, hj⟩
      · simp only at hj
        rw [add_eq, bind_ok] at hj
        obtain ⟨stores1, -, hj⟩ := bind_eq_ok hj
        exact ⟨r, rfl, stores1, hj⟩
    obtain ⟨ih1, ih2, ih3⟩ := joinAll_first hrest
    refine ⟨?_, fun hok => ?_, fun k e herr => ?_⟩
    · intro h' hh'
      rcases List.mem_cons.mp hh' with rfl | hh'
      · exact ⟨o, ho⟩
      · exact ih1 h' hh'
    · obtain ⟨hacc, hrs⟩ := ih2 hok
      obtain ⟨hc, hn⟩ := keep_ok hacc
      refine ⟨hc, fun h' hh' => ?_⟩
      rcases List.mem_cons.mp hh' with rfl | hh'
      · obtain ⟨s, rfl⟩ := yields_ok hy hn; exact ⟨s, ho⟩
      · exact hrs h' hh'
    · obtain ⟨hwit, hb, hrs⟩ := ih3 k e herr
      obtain ⟨hbc, hbn⟩ := keep_below hb
      refine ⟨?_, hbc, fun h' hh' o' ho' => ?_⟩
      · rcases hwit with hw | ⟨h', hh', o', ho', hr⟩
        · rcases keep_err hw with hc | hn
          · exact .inl hc
          · exact .inr ⟨h, List.mem_cons_self, o, ho, yields_err hy hn⟩
        · exact .inr ⟨h', List.mem_cons_of_mem _ hh', o', ho', hr⟩
      · rcases List.mem_cons.mp hh' with rfl | hh'
        · rw [ho, Result.ok.injEq] at ho'; subst ho'; exact yields_below hy hbn
        · exact hrs h' hh' o' ho'

theorem runs_ge : ∀ {a n L}, Runs a n L → a ≤ n ∧ ∀ x ∈ L, a ≤ x.1.val
  | _, _, _, .nil => ⟨Nat.le_refl _, by simp⟩
  | _, _, _, .cons hab hr => by
    obtain ⟨h1, h2⟩ := runs_ge hr
    refine ⟨by omega, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_refl _
    · have := h2 x hx; omega

theorem runs_sorted : ∀ {a n L}, Runs a n L → ∀ i j (hi : i < L.length) (hj : j < L.length),
    i < j → L[i].1.val < L[j].1.val
  | _, _, _, .nil => by simp
  | _, _, _, .cons hab hr => by
    intro i j hi hj hij
    obtain ⟨-, hge⟩ := runs_ge hr
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have := hge _ (List.getElem_mem (l := _) (by simp at hj; omega))
        omega
      | succ i =>
        simp only [List.getElem_cons_succ]
        exact runs_sorted hr i j _ _ (by omega)

theorem claims_mem {L : List (Std.Usize × Std.Usize)} {owner w x} (h : x ∈ claims L owner w) :
    ∃ i, i < owner.length ∧ ∃ hi : i < L.length, L[i] = x := by
  simp only [claims, List.mem_filterMap] at h
  obtain ⟨⟨run, o⟩, hm, hx⟩ := h
  split at hx
  · simp only [Option.some.injEq] at hx
    subst hx
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
    simp only [List.getElem_zip, Prod.mk.injEq] at he
    simp only [List.length_zip] at hi
    exact ⟨i, by omega, by omega, he.1⟩
  · simp at hx

theorem checkRuns_key {snapshot jobs base} :
    ∀ {runs t store k e s}, checkRuns snapshot jobs base runs t store = ok (.Err (k, e), s) →
    ∃ b, (k, b) ∈ runs
  | [], t, store, k, e, s, h => by simp [checkRuns] at h
  | (a, b) :: runs, t, store, k, e, s, h => by
    simp only [checkRuns] at h
    obtain ⟨o, -, h⟩ := bind_eq_ok h
    rcases o with _ | ⟨_ | e', t', st'⟩
    · obtain ⟨e0, -, h⟩ := bind_eq_ok h
      obtain ⟨s0, -, h⟩ := bind_eq_ok h
      simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Err.injEq] at h
      exact ⟨b, by simp [← h.1.1]⟩
    · obtain ⟨b', hb'⟩ := checkRuns_key h
      exact ⟨b', List.mem_cons_of_mem _ hb'⟩
    · simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Err.injEq] at h
      exact ⟨b, by simp [← h.1.1]⟩

theorem worker_key {snapshot jobs runs ws k e s}
    (h : caught (worker snapshot jobs runs ws) = ok (some (.Err (k, e), s))) :
    ∃ b, (k, b) ∈ runs := by
  have h := caught_some h
  simp only [worker] at h
  obtain ⟨base, -, h⟩ := bind_eq_ok h
  exact checkRuns_key h

theorem runs_nil {a L} (h : Runs a a L) : L = [] := by
  cases h with
  | nil => rfl
  | cons hab hr => have := (runs_ge hr).1; omega

/-- What `finish` reports for the workers `hs` at work on batch `b`, given that a batch with
jobs has workers (`prepare_workers`): success only if every run was claimed and every worker
succeeded; otherwise the error some worker reported at a key `k` no worker's report exceeds,
every run before `k` having been claimed. -/
theorem finish_first_error {joined : Handle → Result (Option Outcome)} {b : Batch}
    {hs : alloc.vec.Vec Handle} {L owner r i'} (hw : b.jobs.length ≠ 0 → b.workers ≠ [])
    (hsp : SpawnedOn joined b hs.val L owner)
    (hf : finishModel joined { b.input with pending := hs } = ok (r, i')) :
    (r = .Ok () → owner.length = L.length ∧ ∀ h ∈ hs.val, ∃ s, joined h = ok (some (.Ok (), s))) ∧
    (∀ e, r = .Err e → ∃ k, (∃ h ∈ hs.val, ∃ o, joined h = ok o ∧ Reports k e o) ∧
      (∀ h ∈ hs.val, ∀ o, joined h = ok o → ReportBelow k o) ∧
      ∀ run ∈ L, run.1.val < k.val → run ∈ L.take owner.length) := by
  obtain ⟨hlen, hruns, hown, -, hjoin, hstop⟩ := hsp
  simp only [finishModel, verified_driver.Results.Insts.CoreDefaultDefault.default, bind_ok] at hf
  obtain ⟨⟨acc, stores⟩, hj, hf⟩ := bind_eq_ok hf
  obtain ⟨r', hr', hf⟩ := bind_eq_ok hf
  simp only [Result.ok.injEq, Prod.mk.injEq] at hf
  obtain ⟨rfl, -⟩ := hf
  obtain ⟨-, J2, J3⟩ := joinAll_first hj
  rcases acc with ⟨_ | ⟨k, e⟩⟩ <;> simp [verified_driver.Results.finish] at hr' <;> subst hr'
  · refine ⟨fun _ => ?_, fun e he => by simp at he⟩
    obtain ⟨-, hok⟩ := J2 rfl
    refine ⟨?_, hok⟩
    apply Classical.byContradiction
    intro hne
    have hlt : owner.length < L.length := Nat.lt_of_le_of_ne hown hne
    have hnil : hs.val = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro h hh
      obtain ⟨s, hs'⟩ := hok h hh
      exact hstop hlt h hh s hs'
    have hwn : b.workers = [] := by
      rw [hnil, List.length_nil] at hlen; exact List.length_eq_zero_iff.mp hlen.symm
    have hj0 : b.jobs.length = 0 := Classical.byContradiction fun h => hw h hwn
    rw [hj0] at hruns
    rw [runs_nil hruns] at hlt
    simp at hlt
  · refine ⟨fun h => by simp at h, fun e' he => ?_⟩
    simp only [core.result.Result.Err.injEq] at he
    subst he
    obtain ⟨hwit, -, hbelow⟩ := J3 k e rfl
    rcases hwit with h0 | hwit
    · simp at h0
    refine ⟨k, hwit, hbelow, fun run hrun hk => ?_⟩
    obtain ⟨h, hh, o, ho, hrep⟩ := hwit
    rcases o with _ | ⟨r0, s0⟩
    · simp only [Reports] at hrep; omega
    simp only [Reports] at hrep
    subst hrep
    obtain ⟨w, hw', hhw⟩ := List.getElem_of_mem hh
    have hww : w < b.workers.length := hlen ▸ hw'
    have hj' := hjoin w h b.workers[w] (by rw [List.getElem?_eq_getElem hw', hhw])
      (List.getElem?_eq_getElem hww)
    rw [ho] at hj'
    obtain ⟨b', hb'⟩ := worker_key hj'.symm
    obtain ⟨i, hio, hil, hi⟩ := claims_mem hb'
    obtain ⟨i', hi'l, hi'⟩ := List.getElem_of_mem hrun
    have : i' < i := by
      rcases Nat.lt_or_ge i' i with h | h
      · exact h
      · rcases Nat.lt_or_eq_of_le h with h | rfl
        · have := runs_sorted hruns i i' hil hi'l h
          rw [hi, hi'] at this; simp at this; omega
        · rw [hi] at hi'; rw [← hi'] at hk; simp at hk
    exact List.mem_take_iff_getElem.mpr ⟨i', by omega, hi'⟩

theorem forkWorkers_length {t} : ∀ {k stores workers stores'},
    forkWorkers t k stores = ok (workers, stores') → workers.length = k
  | 0, stores, workers, stores', h => by
    simp only [forkWorkers, Result.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | k + 1, stores, workers, stores', h => by
    simp only [forkWorkers] at h
    obtain ⟨terms, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨store, stores1⟩, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨ws, stores2⟩, hws, h⟩ := bind_eq_ok h
    simp at h
    rw [← h.1, List.length_cons, forkWorkers_length hws]

/-- A prepared batch with jobs has workers: the thread count is nonzero by type. -/
theorem prepare_workers {i b} (h : prepare i = ok b) (hj : b.jobs.length ≠ 0) : b.workers ≠ [] := by
  simp only [prepare] at h
  obtain ⟨t, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨snapshot, e⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  obtain ⟨⟨ws, stores⟩, hws, h⟩ := bind_eq_ok h
  simp at h
  subst h
  have hpos := i.threads.inner.ne_zero
  have hlen := alloc.vec.Vec.len_val i.jobs
  simp only [verified_driver.workers] at hn
  have hn0 : n.val ≠ 0 := by
    split at hn <;> simp only [Result.ok.injEq] at hn <;> subst hn <;> simp_all
  rw [← List.length_pos_iff, forkWorkers_length hws]
  omega

/-- The trusted contract of `Input::finish`. -/
axiom finish_spec : FinishSpec joinResult parse.Input.finish

/-- The trusted contract of `Input::submit`. -/
axiom submit_spec : SubmitSpec joinResult parse.Input.finish parse.Input.submit

end Kernel.Shell
