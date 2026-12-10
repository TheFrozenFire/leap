module

public import LeapRefinement.Host.ActivationHistory
public import LeapRefinement.Host.WorkerProgram
public import LeapRefinement.Host.SiteCode
import LeapRefinement.Fixpoint

/-!
# The start of a process

What every process run starts from and runs: no activation, each lane's thread-local state at its
initial value and no other heap entry, the checkpoint counter at its initial value, no worker, no
initialised `OnceLock` or `Mutex`; and the code of every entry fixed by the extraction. Shared by the
session and module runtimes.
-/

@[expose] public section

namespace Leap.Host.Occurrence

/-- A lane's thread-local state when the lane starts: default limits, no scope guard. -/
def ThreadLocal.initial (p : Nat) : ThreadLocal p := ⟨ScopedLimits.initial p, []⟩

/-- A lane's initial limits are the kernel's `Limits::none()` (`limits.rs`): unbounded heartbeats and no
recursion-depth limit (its cancel token is the flag that never fires, `.never`). -/
theorem ScopedLimits.initial_none {p : Nat} {l : Kernel.limits.Limits}
    (h : Kernel.limits.Limits.none = Aeneas.Std.Result.ok l) :
    (ScopedLimits.initial p).heartbeats = l.heartbeats ∧ (ScopedLimits.initial p).depth = l.max_rec_depth := by
  unfold Kernel.limits.Limits.none at h
  obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases Aeneas.Std.Result.ok_injective h
  exact ⟨rfl, rfl⟩

/-- The heap at a process start: each lane present holds its initial thread-local state, and there
is no other entry. -/
def HeapAtStart {p : Nat} (h : WorkerHeap p) : Prop :=
  (∀ (k : IdKind) (id : ResourceId p k), k ≠ .lane → h.entry k id = none) ∧
  ∀ id : ResourceId p .lane,
    h.entry .lane id = none ∨ h.entry .lane id = some ⟨.threadLocal, ThreadLocal.initial p⟩

theorem HeapAtStart.empty {p : Nat} : HeapAtStart (Heap.empty : WorkerHeap p) :=
  ⟨fun _ _ _ => rfl, fun _ => .inl rfl⟩

/-- Starting a lane keeps the heap at its start. -/
theorem HeapAtStart.startLane {p : Nat} {h : WorkerHeap p} (hs : HeapAtStart h) (id : ResourceId p .lane) :
    HeapAtStart (h.setEntry .lane id (some ⟨.threadLocal, ThreadLocal.initial p⟩)) := by
  refine ⟨fun k other hk => ?_, fun other => ?_⟩
  · rw [Heap.setEntry_away _ _ _ _ _ _ (.inl (Ne.symm hk))]
    exact hs.1 k other hk
  · by_cases same : id.serial = other.serial
    · have : id = other := by cases id; cases other; cases same; rfl
      subst this
      exact .inr (Heap.setEntry_here _ _ _ _)
    · rw [Heap.setEntry_away _ _ _ _ _ _ (.inr same)]
      exact hs.2 other

/-- A process at its start, with public state `pub`. The atomic execution's cancel flags and the
ticket counter are left free: a cancel flag only makes a call refuse, and tickets only keep
activations apart. -/
structure ProcessStart {A : ABI} {code : CodeTable A} {p : Nat} (base : Resources code p)
    (pub : A.State) : Prop where
  act : base.activations = Activations.empty code
  «public» : base.public = pub
  heap : HeapAtStart base.cells.heap
  draws : base.cells.draws = DrawState.initial p
  work : base.cells.work = WorkState.empty
  onceLocks : base.cells.onceLocks = OnceLockState.empty
  stdMutexes : base.cells.stdMutexes = StdMutexState.empty
  /-- The files the process finds: any paths and contents, with fresh counters, and no open handle or buffer. -/
  files : base.cells.files.Fresh ∧ (∀ h, base.cells.files.handles h = none) ∧ (∀ b, base.cells.files.buffers b = none)

/-- The code a process runs: `entry` at the ABI, the generated worker entry for each submitted
closure, and the generated code of every site. -/
structure CodePinned {A : ABI} (code : CodeTable A)
    (entry : (c : A.Call) → (args : A.Args c) → EntryCode (Entry.abi c args)) : Prop where
  abi : ∀ c args, code (.abi c args) = entry c args
  work : ∀ cap, code (.work cap) = workerEntryCode cap
  site : ∀ k a, code (.site k a) = siteEntryCode k a

end Leap.Host.Occurrence
