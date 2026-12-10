module

public import LeapRefinement.Host.Concurrent

/-!
# Slices of a host run

The replies an activation receives over a stretch of a concurrent run, with the resources the replay
passes through at the stretch's ends. Statements about generated cores of functions whose results
depend on host replies take such a slice: the replay carries the activation-level clauses (the code
each entry runs, the workers' results, the cells' contents), and the slice splits where a core hands
the rest of its cursor on.
-/

@[expose] public section

namespace Leap.EndStatement

open Leap.Host Leap.Host.Generated Leap.Host.Occurrence

/-- `q` is what `owner` receives over the labels `ls` of `σ.log`, which follow `prior`; `s` and `t`
are the resources the replay passes through before and after `ls`. -/
structure RunSlice (σ : ConcurrentRuntime) (owner : Activation σ.p) (q : Cursor signature) where
  prior : List (Label sessionABI σ.p)
  ls : List (Label sessionABI σ.p)
  s : Resources σ.code σ.p
  t : Resources σ.code σ.p
  inLog : prior ++ ls <+: σ.log
  before : BoundaryReplay (sessionPublicOps σ.p) σ.atom [] σ.base prior s
  during : BoundaryReplay (sessionPublicOps σ.p) σ.atom prior s ls t
  cursor : q = cursorFor owner ls

/-- A slice splits after any prefix of its cursor: the labels up to the owner's last reply in `used`
form a slice for `used`, and the remaining labels a slice for `rest`, from the resources between. -/
theorem RunSlice.split {σ : ConcurrentRuntime} {owner : Activation σ.p} {used rest : Cursor signature}
    (sl : RunSlice σ owner (used ++ rest)) :
    ∃ (first : RunSlice σ owner used) (second : RunSlice σ owner rest),
      first.prior = sl.prior ∧ first.s = sl.s ∧ second.prior = sl.prior ++ first.ls ∧
      second.s = first.t ∧ first.ls ++ second.ls = sl.ls ∧ second.t = sl.t := by
  sorry

/-- The labels between a public call's entry and its return form a slice whose cursor is the one
`sessionEntry_replay_bodyEq` runs the call's core on. -/
theorem RunSlice.ofCall {σ : ConcurrentRuntime} {owner : Activation σ.p} {c : Call} {args : SessionArgs c}
    {ret : CallReturn c} {out : SessionWriteback c args ret} {prior inner later : List (Label sessionABI σ.p)}
    (hlog : σ.log = prior ++ ⟨owner, .enterABI c args⟩ ::
      (inner ++ ⟨owner, .leaveABI c args ret out⟩ :: later)) :
    ∃ sl : RunSlice σ owner (cursorFor owner inner),
      sl.prior = prior ++ [⟨owner, .enterABI c args⟩] ∧ sl.ls = inner := by
  sorry

/-- A worker that finished in the log returned its value on the replies its activation received:
the worker's code, run on the cursor of a slice of the worker's activation, returns the value it
reported. -/
theorem RunSlice.ofFinishedWork {σ : ConcurrentRuntime} {cap : Kernel.parse.Work} {worker : Activation σ.p}
    {val : WorkerValue} {keep : Bool} {pre : List (Label sessionABI σ.p)} (hpre : pre <+: σ.log)
    (hfin : FinishedAt σ.code worker (.work cap) (val, keep) pre) :
    ∃ (q : Cursor signature), Nonempty (RunSlice σ worker q) ∧
      (σ.code (.work cap)).body.eval (σ.code (.work cap)).body.entry q =
        .ok ((σ.code (.work cap)).pack (val, keep), []) := by
  sorry

end Leap.EndStatement
