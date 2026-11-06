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
def readStep {T0 : Type u} (R : alloc.io.read.Read T0) (c : parse.Input.read.closure_1 T0)
    (a : Std.U64 × Slice Std.U8) :
    Result (core.result.Result Std.Usize error_ast.Error × parse.Input.read.closure_1 T0) := do
  let (r, c', _) ←
    parse.Input.read.closure_1.Insts.CoreOpsFunctionFnMutPairU64Shared4SliceU8ResultUsizeError.call_mut R c a
  ok (r, c')

/-- `lines` as `Input::read` calls it, with its consumer: as `LinesSpec`, giving back the final
state of the consumer for each of its captured borrows (the line count, the `Input`, the
decoder). The function it returns for the decoder's document is unspecified: `read` drops
that document. -/
def ReadLinesSpec (lines : ∀ {T0 : Type u}, alloc.io.read.Read T0 → alloc.io.read.Read T0 → T0 →
    parse.Input.read.closure_1 T0 → Result (core.result.Result Unit error_ast.Error ×
      parse.Input.read.closure_1 T0 × parse.Input.read.closure_1 T0 × parse.Input.read.closure_1 T0 ×
      (parse.Input.read.closure_1 T0 → parse.Input.read.closure_1 T0))) : Prop :=
  ∀ {T0 : Type u} (R : alloc.io.read.Read T0) (x : T0) c s, Reads R x s → s.length ≤ Usize.max →
    ∃ out back, Lines (readStep R) s 1 c out ∧
      lines R R x c = (do let (r, c') ← out; ok (r, c', c', c', back))

theorem linesRef_spec : LinesSpec.{u, v} @linesRef := by
  intro T0 T1 R F x c s hr hlen
  have h : ∃ s, Reads R x s := ⟨s, hr⟩
  refine ⟨_, linesModel_lines _ s 1 c (Nat.le_refl _) (by omega), ?_⟩
  simp only [linesRef, h, ↓reduceDIte]
  rw [(Classical.choose_spec h).unique hr]

open Classical in
/-- The reference model of `lines` as `Input::read` calls it. -/
def readLinesRef {T0 : Type u} (R _ : alloc.io.read.Read T0) (x : T0)
    (c : parse.Input.read.closure_1 T0) :
    Result (core.result.Result Unit error_ast.Error × parse.Input.read.closure_1 T0 ×
      parse.Input.read.closure_1 T0 × parse.Input.read.closure_1 T0 ×
      (parse.Input.read.closure_1 T0 → parse.Input.read.closure_1 T0)) :=
  if h : ∃ s, Reads R x s then do
    let (r, c') ← linesModel (readStep R) (Classical.choose h) 1 c
    ok (r, c', c', c', id)
  else div

theorem readLinesRef_spec : ReadLinesSpec.{u} @readLinesRef := by
  intro T0 R x c s hr hlen
  have h : ∃ s, Reads R x s := ⟨s, hr⟩
  refine ⟨_, id, linesModel_lines _ s 1 c (Nat.le_refl _) (by omega), ?_⟩
  simp only [readLinesRef, h, ↓reduceDIte]
  rw [(Classical.choose_spec h).unique hr]

/-- The trusted contract of `ingest::lines`. -/
axiom lines_spec : LinesSpec.{u, v} @ingest.lines.{u, v}

/-- The trusted contract of `ingest::lines` as `Input::read` calls it. -/
axiom read_lines_spec : ReadLinesSpec.{u} @ingest.linesT0readclosure_1.{u}

/-! ## `Input::submit` and `Input::finish`

`submit` joins the previous batch, then hands the queued jobs to worker threads and returns;
`finish` joins the workers. Thread handles are opaque: what joining one yields is
`joinResult`, which only these axioms constrain. The specifications take it as a parameter
`joined`; `submit_consistent` shows `SubmitSpec` satisfiable for every `joined` under which
any outcome is that of some handle, as when handles are read as their outcomes. -/

/-- What a worker yields: its result and its value store. -/
abbrev Outcome := core.result.Result Unit error_ast.Error × nbe.Store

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

/-- Join the handles in order onto the combined result `acc` and the kept `stores`: each
worker's result is added to `acc` and its store kept; a panicked worker adds an error. -/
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
      let e ← core.convert.IntoFrom.into error_ast.Error.Insts.CoreConvertFromShared0Str
        (toStr "worker panic")
      let acc ← acc.add (.Err e)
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
  let n ← verified_driver.workers i.threads (alloc.vec.Vec.len i.jobs)
  let (workers, stores) ← forkWorkers t n.val i.stores
  ok { jobs := i.jobs, env := snapshot, workers,
       input := { i with t, env := e, jobs := alloc.vec.Vec.new _, stores } }

/-- A worker checking the runs `runs` (each the jobs from `a` to `b`) in order with
`check_run`, stopping at the first error: its result and final store. -/
def checkRuns (snapshot : env.Environment) (jobs : alloc.vec.Vec parse.Job)
    (base : Std.Usize × Std.Usize) :
    List (Nat × Nat) → term.Terms → nbe.Store → Result Outcome
  | [], _, store => ok (.Ok (), store)
  | (a, b) :: runs, t, store => do
    let run := Slice.from ((jobs.val.drop a).take (b - a)) (by have := jobs.property; simp; omega)
    let (r, t, store) ← parse.check_run t snapshot store run base
    match r with
    | .Err e => ok (.Err e, store)
    | .Ok () => checkRuns snapshot jobs base runs t store

/-- A worker from its terms and store; `check_run` rewinds its terms to their checkpoint at
the worker's start. -/
def worker (snapshot : env.Environment) (jobs : alloc.vec.Vec parse.Job) (runs : List (Nat × Nat))
    (w : term.Terms × nbe.Store) : Result Outcome := do
  let base ← term.Terms.checkpoint w.1
  checkRuns snapshot jobs base runs w.1 w.2

/-- `L` cuts the jobs from `a` to `n` into runs of consecutive jobs, in order. -/
inductive Runs : Nat → Nat → List (Nat × Nat) → Prop
  | nil {n} : Runs n n []
  | cons {a b n L} : a < b → Runs b n L → Runs a n ((a, b) :: L)

/-- The runs among the first `owner.length` of `L` that worker `w` claimed: run `k` went to
worker `owner[k]`. -/
def claims (L : List (Nat × Nat)) (owner : List Nat) (w : Nat) : List (Nat × Nat) :=
  (L.zip owner).filterMap fun (run, o) => if o = w then some run else none

/-- The handles `hs` are batch `b`'s workers at work: the jobs are cut into runs of consecutive
jobs (of unspecified lengths); the workers claim runs in order, each run going to one worker
(`owner`), until all are claimed or every worker has stopped at an error; each worker checks the
runs it claimed in order. -/
def Spawned (joined : Handle → Result (Option Outcome)) (b : Batch) (hs : List Handle) : Prop :=
  hs.length = b.workers.length ∧ ∃ L owner, Runs 0 b.jobs.length L ∧ owner.length ≤ L.length ∧
    (∀ o ∈ owner, o < hs.length) ∧
    (∀ w h ws, hs[w]? = some h → b.workers[w]? = some ws →
      joined h = caught (worker b.env b.jobs (claims L owner w) ws)) ∧
    (owner.length < L.length → ∀ h ∈ hs, ∀ store, joined h ≠ ok (some (.Ok (), store)))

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
def wholeRun (b : Batch) : List (Nat × Nat) := if b.jobs.length = 0 then [] else [(0, b.jobs.length)]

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
    refine ⟨by rw [List.length_map, List.length_zipIdx], wholeRun b, firstWorker b,
      ?_, ?_, ?_, ?_, ?_⟩
    · unfold wholeRun
      split
      · rename_i h0; rw [h0]; exact .nil
      · exact .cons (by omega) .nil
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

/-- The trusted contract of `Input::finish`. -/
axiom finish_spec : FinishSpec joinResult parse.Input.finish

/-- The trusted contract of `Input::submit`. -/
axiom submit_spec : SubmitSpec joinResult parse.Input.finish parse.Input.submit

end Kernel.Shell
