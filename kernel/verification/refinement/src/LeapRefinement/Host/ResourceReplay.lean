module

public import LeapRefinement.Host.BodyPrefix

/-! Replay of the checkpoint, FIFO, mutex, slot, scope, pool, flag, worker-delivery,
`OnceLock`, and `Mutex` components of a common log. Every `Generated.Site` return
carries an explicit contract (no wildcard arm). The synchronization edges for a lock
acquisition, a channel receive, and a worker handle wait come from the actual cell
operation at that position. -/

@[expose] public section

namespace Leap.Host.Occurrence

/-- Lifecycle of one submitted worker handle (`host-interface.md:197-200`). -/
inductive DeliveryStatus where
  | queued
  | running
  | done (val : WorkerValue) (sentAt : Nat)
  | disconnected
  | waited

structure WorkEntry where
  capture : WorkerClosure
  status : DeliveryStatus
  returned : Bool

/-- Worker-pool handle table keyed by the submitted `Handle WorkerValue`. -/
structure WorkState where
  entries : parse.checkers.Handle WorkerValue → Option WorkEntry

def WorkState.empty : WorkState := ⟨fun _ => none⟩

noncomputable def WorkState.set (w : WorkState) (h : parse.checkers.Handle WorkerValue)
    (v : Option WorkEntry) : WorkState := by
  classical
  exact ⟨fun h' => if h' = h then v else w.entries h'⟩

/-- Live cell for a `std::sync::OnceLock<T>`, tracking its value and any active exclusive
`get_mut` borrow (`host-interface.md:239-242`). -/
structure OnceLockCell (p : Nat) (α : Type) where
  value : Option α
  borrow : Option (Activation p × Bool)

/-- Host cell table for `std::sync::OnceLock` instances. -/
structure OnceLockState (p : Nat) where
  nextId : Nat
  entries : (k : Generated.PageRecordKind) → (l : Generated.OnceLockLevel) →
    Nat → Option (OnceLockCell p (l.Value k))

def OnceLockState.empty {p : Nat} : OnceLockState p := ⟨0, fun _ _ _ => none⟩

noncomputable def OnceLockState.set {p : Nat} (s : OnceLockState p)
    (k : Generated.PageRecordKind) (l : Generated.OnceLockLevel) (id : Nat)
    (v : Option (OnceLockCell p (l.Value k))) : OnceLockState p := by
  classical
  exact
    { nextId := s.nextId
      entries := fun k' l' id' =>
        if hk : k' = k then
          if hl : l' = l then
            if id' = id then hk ▸ hl ▸ v else s.entries k' l' id'
          else s.entries k' l' id'
        else s.entries k' l' id' }

noncomputable def OnceLockState.alloc {p : Nat} (s : OnceLockState p)
    (k : Generated.PageRecordKind) (l : Generated.OnceLockLevel) : OnceLockState p :=
  { (s.set k l s.nextId (some ⟨none, none⟩)) with nextId := s.nextId + 1 }

/-- Host cell table for `std::sync::Mutex` instances, reusing `Leap.Host.Mutex`
(`host-interface.md:243-245`). -/
structure StdMutexState (p : Nat) where
  nextId : Nat
  entries : (m : Generated.MutexKind) → Nat → Option (Mutex p m.Value)

def StdMutexState.empty {p : Nat} : StdMutexState p := ⟨0, fun _ _ => none⟩

noncomputable def StdMutexState.set {p : Nat} (s : StdMutexState p)
    (m : Generated.MutexKind) (id : Nat)
    (v : Option (Mutex p m.Value)) : StdMutexState p := by
  classical
  exact
    { nextId := s.nextId
      entries := fun m' id' =>
        if hm : m' = m then
          if id' = id then hm ▸ v else s.entries m' id'
        else s.entries m' id' }

noncomputable def StdMutexState.alloc {p : Nat} (s : StdMutexState p)
    (m : Generated.MutexKind) (init : m.Value) : StdMutexState p :=
  { (s.set m s.nextId (some ⟨init, none, false, none⟩)) with nextId := s.nextId + 1 }

structure CellState (p : Nat) where
  heap : WorkerHeap p
  draws : DrawState p
  work : WorkState
  onceLocks : OnceLockState p
  stdMutexes : StdMutexState p

/-- Only the linearization and its matched return change the checkpoint component. -/
def DrawAt {A p} (s : DrawState p) (l : Label A p) (t : DrawState p) : Prop :=
  match l.drawEvent with
  | none => t = s
  | some e => DrawStep s e t

/-- A fixed label determines the visible atomic action at this position. -/
def Label.action {A p} (l : Label A p) : AtomicAction p :=
  match l.observation with
  | .flagWrite id bit => .write (.allocated id) bit
  | .poll flag _ bit => .read flag bit
  | _ => .other

/-- The queued declaration copies the limits and the flag location of the executing lane. -/
def DeclaringReply {p : Nat} (tls : ThreadLocal p) (reply : Kernel.limits.Limits) : Prop :=
  reply.heartbeats = tls.limits.heartbeats ∧ reply.max_rec_depth = tls.limits.depth ∧
    AtomicExecution.TokenAt tls.limits.cancel reply.cancel

/-- The selected pass token names an existing flag, or the immutable never location. -/
noncomputable def passLocation {p : Nat} (h : WorkerHeap p) : KernelModel.PollToken → Option Unit
  | .never => some ()
  | .atLoc loc _ _ => h.requireFlag (.allocated ⟨loc⟩)

/-- Per-site reply contract for `.exclusive k` (`host-interface.md:211`):
`o = some x → x = a ∧ ∀ y, back (some y) = y`, and `o = none → back none = a`. -/
def ArcReplyOK {T : Type _} (a : Aeneas.Std.alloc.sync.Arc T)
    (reply : Option T × (Option T → Aeneas.Std.alloc.sync.Arc T)) : Prop :=
  (∀ x, reply.1 = some x → x = a ∧ ∀ y, reply.2 (some y) = y) ∧
  (reply.1 = none → reply.2 none = a)

/-- Explicit, wildcard-free replay transition for every `Generated.Site` return
(`host-interface.md:206-245`). `draws` is checked separately by `DrawAt`. -/
def SiteEffect {p : Nat} (owner : Activation p) (tls : ThreadLocal p) (pos : Nat)
    (s : CellState p) (r : ReplyAt Generated.signature)
    (t : CellState p) (preds : List Nat) : Prop :=
  match r with
  | ⟨.declaring_parse_Input_install, _, value, _⟩ =>
      DeclaringReply tls value ∧ t = { s with draws := t.draws } ∧ preds = []
  | ⟨.pass_check_check_declaration_loop, captured, token, _⟩ =>
      captured.StartsAt token ∧ passLocation s.heap token = some () ∧
        t = { s with draws := t.draws } ∧ preds = []
  | ⟨.draw_parse_transaction_Input_checkpoint, _, _, _⟩ =>
      t = { s with draws := t.draws } ∧ preds = []
  | ⟨.exclusive _, arg, reply, _⟩ =>
      ArcReplyOK arg reply ∧ t = { s with draws := t.draws } ∧ preds = []
  | ⟨.tailCapacity _, arg, reply, _⟩ =>
      arg.val.length ≤ reply.val ∧ t = { s with draws := t.draws } ∧ preds = []
  | ⟨.baseCapacity _, arg, reply, _⟩ =>
      arg.val.length ≤ reply.val ∧ t = { s with draws := t.draws } ∧ preds = []
  | ⟨.hintTailCapacity, arg, reply, _⟩ =>
      arg.contents.entries.length ≤ reply.val ∧ t = { s with draws := t.draws } ∧ preds = []
  | ⟨.cacheCapacity, arg, reply, _⟩ =>
      arg.contents.entries.length ≤ reply.val ∧ t = { s with draws := t.draws } ∧ preds = []
  | ⟨.storeSize, _, _, _⟩ =>
      t = { s with draws := t.draws } ∧ preds = []
  | ⟨.decodedBytes _, _, _, _⟩ =>
      t = { s with draws := t.draws } ∧ preds = []
  | ⟨.claim_parse_Shared_Insts_Leap_kernelParseRanges_next_range, _, _, _⟩ =>
      t = { s with draws := t.draws } ∧ preds = []
  | ⟨.run_parse_Input_dispatch_loop_0, cap, reply, _⟩ =>
      match reply with
      | .Ok h =>
          ∃ st, s.work.entries h = some ⟨.cursor cap, st, false⟩ ∧
            t = { s with draws := t.draws, work := s.work.set h (some ⟨.cursor cap, st, true⟩) } ∧
            preds = []
      | .Err _ =>
          t = { s with draws := t.draws } ∧ preds = []
  | ⟨.run_parse_Input_dispatch_loop_1, cap, reply, _⟩ =>
      match reply with
      | .Ok h =>
          ∃ st, s.work.entries h = some ⟨.shared cap, st, false⟩ ∧
            t = { s with draws := t.draws, work := s.work.set h (some ⟨.shared cap, st, true⟩) } ∧
            preds = []
      | .Err _ =>
          t = { s with draws := t.draws } ∧ preds = []
  | ⟨.wait_parse_Input_join_abandoned_loop, h, reply, _⟩ =>
      match reply with
      | .Ok val =>
          ∃ cap sentAt, s.work.entries h = some ⟨cap, .done val sentAt, true⟩ ∧
            t = { s with draws := t.draws, work := s.work.set h (some ⟨cap, .waited, true⟩) } ∧
            preds = [sentAt]
      | .Err _ =>
          ∃ cap, s.work.entries h = some ⟨cap, .disconnected, true⟩ ∧
            t = { s with draws := t.draws, work := s.work.set h (some ⟨cap, .waited, true⟩) } ∧
            preds = []
  | ⟨.wait_parse_Input_settle_batch_loop, h, reply, _⟩ =>
      match reply with
      | .Ok val =>
          ∃ cap sentAt, s.work.entries h = some ⟨cap, .done val sentAt, true⟩ ∧
            t = { s with draws := t.draws, work := s.work.set h (some ⟨cap, .waited, true⟩) } ∧
            preds = [sentAt]
      | .Err _ =>
          ∃ cap, s.work.entries h = some ⟨cap, .disconnected, true⟩ ∧
            t = { s with draws := t.draws, work := s.work.set h (some ⟨cap, .waited, true⟩) } ∧
            preds = []
  | ⟨.catchWorker_parse_worker_entry_0, _, _, _⟩ =>
      t = { s with draws := t.draws } ∧ preds = []
  | ⟨.catchWorker_parse_worker_entry_1, _, _, _⟩ =>
      t = { s with draws := t.draws } ∧ preds = []
  | ⟨.catchWorker_parse_Input_recheck_0, _, _, _⟩ =>
      t = { s with draws := t.draws } ∧ preds = []
  | ⟨.onceLockNew k lv, _, reply, _⟩ =>
      reply = ⟨s.onceLocks.nextId⟩ ∧
        t = { s with draws := t.draws, onceLocks := s.onceLocks.alloc k lv } ∧ preds = []
  | ⟨.onceLockGetOrInit k lv, arg, reply, _⟩ =>
      s.onceLocks.entries k lv arg.1.cell = some ⟨some reply, none⟩ ∧
        t = { s with draws := t.draws } ∧ preds = []
  | ⟨.onceLockGetMut k, arg, reply, _⟩ =>
      s.onceLocks.entries k .super arg.cell = some ⟨reply.1, none⟩ ∧
        reply.2 = (fun _ => arg) ∧
        t = { s with
          draws := t.draws
          onceLocks := s.onceLocks.set k .super arg.cell
            (some ⟨reply.1, some (owner, reply.1.isSome)⟩) } ∧
        preds = []
  | ⟨.onceLockGetMutBack k, arg, reply, _⟩ =>
      let cell := arg.1 arg.2
      reply = cell ∧
        arg.1 = (fun _ => cell) ∧
        (∃ prev,
          s.onceLocks.entries k .super cell.cell = some ⟨prev, some (owner, arg.2.isSome)⟩) ∧
        t = { s with
          draws := t.draws
          onceLocks := s.onceLocks.set k .super cell.cell (some ⟨arg.2, none⟩) } ∧
        preds = []
  | ⟨.onceLockTake k, arg, reply, _⟩ =>
      s.onceLocks.entries k .page arg.cell = some ⟨reply.1, none⟩ ∧
        reply.2 = arg ∧
        t = { s with
          draws := t.draws
          onceLocks := s.onceLocks.set k .page arg.cell (some ⟨none, none⟩) } ∧
        preds = []
  | ⟨.mutexNew m, arg, reply, _⟩ =>
      reply = ⟨s.stdMutexes.nextId, arg⟩ ∧
        t = { s with draws := t.draws, stdMutexes := s.stdMutexes.alloc m arg } ∧ preds = []
  | ⟨.mutexLock m, arg, reply, _⟩ =>
      ∃ cell poisoned val cell',
        s.stdMutexes.entries m arg.cell = some cell ∧
        cell.acquire owner.lane false = some ((poisoned, val), cell') ∧
        reply = (if poisoned then .Err ⟨⟨arg.cell, val⟩⟩ else .Ok ⟨arg.cell, val⟩) ∧
        t = { s with draws := t.draws, stdMutexes := s.stdMutexes.set m arg.cell (some cell') } ∧
        preds = cell.lastRelease.toList
  | ⟨.mutexUnlock k, arg, _, _⟩ =>
      ∃ cell cell',
        s.stdMutexes.entries (.residents k) arg.cell = some cell ∧
        cell.release owner.lane pos false arg.val = some cell' ∧
        t = { s with
          draws := t.draws
          stdMutexes := s.stdMutexes.set (.residents k) arg.cell (some cell') } ∧
        preds = []

/-- Replay the named heap, worker-delivery, `OnceLock`, and `Mutex` cells. Every observation
and every `Generated.Site` return has an explicit clause; `draws` and call stacks are checked
by `DrawAt` and `ActivationStep`. -/
def CellEffect {A p} (s : CellState p) (l : Label A p) (pos : Nat)
    (t : CellState p) (preds : List Nat) : Prop :=
  ∃ tls, s.heap.read ⟨.lane, l.activation.lane, .threadLocal⟩ = some tls ∧
    match l.observation with
    | .worker op answer =>
        ∃ effect, op.step l.activation.lane l.activation.ticket pos s.heap = some effect ∧
          effect.reply = answer ∧
          t = { s with draws := t.draws, heap := effect.heap } ∧
          preds = effect.synchronizedFrom
    | .pushScope heart depth flag guardId =>
        ∃ id updated, s.heap.scopePush l.activation.lane heart depth flag = some (id, updated) ∧
          id = guardId ∧ t = { s with draws := t.draws, heap := updated } ∧ preds = []
    | .popScope guardId =>
        ∃ updated, s.heap.scopePop l.activation.lane guardId = some updated ∧
          t = { s with draws := t.draws, heap := updated } ∧ preds = []
    | .bindPool pool =>
        ∃ updated, s.heap.bindPool l.activation.lane pool = some updated ∧
          t = { s with draws := t.draws, heap := updated } ∧ preds = []
    | .flagWrite id bit =>
        ∃ updated, s.heap.replace ⟨.flag, id, .externalFlag⟩ bit = some updated ∧
          t = { s with draws := t.draws, heap := updated } ∧ preds = []
    | .poll (.allocated id) _ _ =>
        (s.heap.read ⟨.flag, id, .externalFlag⟩).isSome ∧
          t = { s with draws := t.draws } ∧ preds = []
    | .poll .never _ _ =>
        t = { s with draws := t.draws } ∧ preds = []
    | .dropPublic _ =>
        t = { s with draws := t.draws } ∧ preds = []
    | .enterABI _ _ =>
        t = { s with draws := t.draws } ∧ preds = []
    | .leaveABI _ _ _ _ =>
        t = { s with draws := t.draws } ∧ preds = []
    | .beginSite _ _ _ =>
        t = { s with draws := t.draws } ∧ preds = []
    | .draw _ _ _ =>
        t = { s with draws := t.draws } ∧ preds = []
    | .returnSite r =>
        SiteEffect l.activation tls pos s r t preds
    | .registerWork h cap =>
        s.work.entries h = none ∧
          t = { s with draws := t.draws, work := s.work.set h (some ⟨cap, .queued, false⟩) } ∧
          preds = []
    | .enterWork h cap =>
        ∃ ret, s.work.entries h = some ⟨cap, .queued, ret⟩ ∧
          t = { s with draws := t.draws, work := s.work.set h (some ⟨cap, .running, ret⟩) } ∧
          preds = []
    | .leaveWork h cap val _ =>
        ∃ ret, s.work.entries h = some ⟨cap, .running, ret⟩ ∧
          t = { s with draws := t.draws, work := s.work.set h (some ⟨cap, .done val pos, ret⟩) } ∧
          preds = []
    | .disconnectWork h =>
        ∃ cap st ret, s.work.entries h = some ⟨cap, st, ret⟩ ∧
          (st = .queued ∨ st = .running) ∧
          t = { s with draws := t.draws, work := s.work.set h (some ⟨cap, .disconnected, ret⟩) } ∧
          preds = []
    | .onceLockInit _ k lv c val =>
        s.onceLocks.entries k lv c.cell = some ⟨none, none⟩ ∧
          t = { s with
            draws := t.draws
            onceLocks := s.onceLocks.set k lv c.cell (some ⟨some val, none⟩) } ∧
          preds = []
    | .unwindMutex m cellId val =>
        ∃ cell cell',
          s.stdMutexes.entries m cellId = some cell ∧
          cell.release l.activation.lane pos true val = some cell' ∧
          t = { s with
            draws := t.draws
            stdMutexes := s.stdMutexes.set m cellId (some cell') } ∧
          preds = []

structure CellStep {A p} (atom : AtomicExecution p) (pos : Nat)
    (s : CellState p) (l : Label A p) (t : CellState p) : Prop where
  draw : DrawAt s.draws l t.draws
  heapAndAtomic : ∃ predecessors, CellEffect s l pos t predecessors ∧
    atom.event pos = some ⟨l.activation.lane, predecessors, l.action⟩
  readSource : ∀ loc src bit, l.observation = .poll loc src bit → atom.source pos = src

theorem CellStep.declaring_return {A p atom pos s t} {owner : Activation p} {v ticket}
    (h : CellStep (A := A) atom pos s
      ⟨owner, .returnSite ⟨.declaring_parse_Input_install, (), v, ticket⟩⟩ t) :
    ∃ tls, s.heap.read ⟨.lane, owner.lane, .threadLocal⟩ = some tls ∧ DeclaringReply tls v := by
  obtain ⟨_, ⟨tls, present, valid, _, _⟩, _⟩ := h.heapAndAtomic
  exact ⟨tls, present, valid⟩

theorem CellStep.pass_return {A p atom pos s t} {owner : Activation p} {captured token ticket}
    (h : CellStep (A := A) atom pos s
      ⟨owner, .returnSite ⟨.pass_check_check_declaration_loop, captured, token, ticket⟩⟩ t) :
    captured.StartsAt token ∧ passLocation s.heap token = some () := by
  obtain ⟨_, ⟨_, _, start, live, _, _⟩, _⟩ := h.heapAndAtomic
  exact ⟨start, live⟩

theorem CellStep.exclusive_return {A p atom pos s t} {owner : Activation p}
    {k : OpeningArc} {arg reply ticket}
    (h : CellStep (A := A) atom pos s
      ⟨owner, .returnSite ⟨.exclusive k, arg, reply, ticket⟩⟩ t) :
    ArcReplyOK arg reply := by
  obtain ⟨_, ⟨_, _, ok, _, _⟩, _⟩ := h.heapAndAtomic
  exact ok

theorem CellStep.wait_join_ok {A p atom pos s t} {owner : Activation p} {hnd val ticket}
    (h : CellStep (A := A) atom pos s
      ⟨owner, .returnSite ⟨.wait_parse_Input_join_abandoned_loop, hnd, .Ok val, ticket⟩⟩ t) :
    ∃ cap sentAt, s.work.entries hnd = some ⟨cap, .done val sentAt, true⟩ := by
  obtain ⟨_, ⟨_, _, cap, sentAt, entry, _, _⟩, _⟩ := h.heapAndAtomic
  exact ⟨cap, sentAt, entry⟩

theorem CellStep.wait_settle_ok {A p atom pos s t} {owner : Activation p} {hnd val ticket}
    (h : CellStep (A := A) atom pos s
      ⟨owner, .returnSite ⟨.wait_parse_Input_settle_batch_loop, hnd, .Ok val, ticket⟩⟩ t) :
    ∃ cap sentAt, s.work.entries hnd = some ⟨cap, .done val sentAt, true⟩ := by
  obtain ⟨_, ⟨_, _, cap, sentAt, entry, _, _⟩, _⟩ := h.heapAndAtomic
  exact ⟨cap, sentAt, entry⟩

inductive CellReplay {A p} (atom : AtomicExecution p) :
    Nat → CellState p → List (Label A p) → CellState p → Prop where
  | nil (pos s) : CellReplay atom pos s [] s
  | cons {pos s l t ls u} : CellStep atom pos s l t → CellReplay atom (pos+1) t ls u →
      CellReplay atom pos s (l :: ls) u

theorem CellReplay.drawReplay {A p atom pos s t} {ls : List (Label A p)}
    (h : CellReplay atom pos s ls t) : DrawReplay s.draws (ls.map Label.drawEvent) t.draws := by
  induction h with
  | nil => exact .nil _
  | @cons pos s l t ls u step _ tail =>
    have d := step.draw
    cases e : l.drawEvent with
    | none =>
      have same : t.draws = s.draws := by simpa [DrawAt, e] using d
      simpa only [List.map_cons, e, same] using DrawReplay.skip (same ▸ tail)
    | some event =>
      have one : DrawStep s.draws event t.draws := by simpa [DrawAt, e] using d
      simpa only [List.map_cons, e] using DrawReplay.cons one tail


private theorem WorkState.entries_set_eq (w : WorkState) (h : parse.checkers.Handle WorkerValue)
    (v : Option WorkEntry) : (w.set h v).entries h = v := by
  classical
  simp [WorkState.set]

private theorem WorkState.entries_set_ne (w : WorkState) {h h' : parse.checkers.Handle WorkerValue}
    (v : Option WorkEntry) (hne : h' ≠ h) : (w.set h v).entries h' = w.entries h' := by
  classical
  simp [WorkState.set, hne]

private theorem CellStep.work_done_step {A p atom pos s t} {l : Label A p}
    {h : parse.checkers.Handle WorkerValue} {cap val sentAt ret'}
    (step : CellStep (A := A) atom pos s l t)
    (hd : t.work.entries h = some ⟨cap, .done val sentAt, ret'⟩) :
    (∃ ret, s.work.entries h = some ⟨cap, .done val sentAt, ret⟩) ∨
    (∃ keep, l.observation = .leaveWork h cap val keep ∧ pos = sentAt) := by
  obtain ⟨_, ⟨tls, _, eff⟩, _⟩ := step.heapAndAtomic
  cases hobs : l.observation with
  | worker op ans =>
    rw [hobs] at eff; obtain ⟨_, _, _, ht, _⟩ := eff; rw [congrArg CellState.work ht] at hd; exact .inl ⟨ret', hd⟩
  | pushScope _ _ _ _ =>
    rw [hobs] at eff; obtain ⟨_, _, _, _, ht, _⟩ := eff; rw [congrArg CellState.work ht] at hd; exact .inl ⟨ret', hd⟩
  | popScope _ =>
    rw [hobs] at eff; obtain ⟨_, _, ht, _⟩ := eff; rw [congrArg CellState.work ht] at hd; exact .inl ⟨ret', hd⟩
  | bindPool _ =>
    rw [hobs] at eff; obtain ⟨_, _, ht, _⟩ := eff; rw [congrArg CellState.work ht] at hd; exact .inl ⟨ret', hd⟩
  | flagWrite _ _ =>
    rw [hobs] at eff; obtain ⟨_, _, ht, _⟩ := eff; rw [congrArg CellState.work ht] at hd; exact .inl ⟨ret', hd⟩
  | poll loc _ _ =>
    cases loc <;> (rw [hobs] at eff; simp only at eff)
    · obtain ⟨ht, _⟩ := eff; rw [congrArg CellState.work ht] at hd; exact .inl ⟨ret', hd⟩
    · obtain ⟨_, ht, _⟩ := eff; rw [congrArg CellState.work ht] at hd; exact .inl ⟨ret', hd⟩
  | dropPublic _ | enterABI _ _ | leaveABI _ _ _ _ | beginSite _ _ _ | draw _ _ _ =>
    rw [hobs] at eff; obtain ⟨ht, _⟩ := eff; rw [congrArg CellState.work ht] at hd; exact .inl ⟨ret', hd⟩
  | onceLockInit _ _ _ _ _ =>
    rw [hobs] at eff; obtain ⟨_, ht, _⟩ := eff; rw [congrArg CellState.work ht] at hd; exact .inl ⟨ret', hd⟩
  | unwindMutex _ _ _ =>
    rw [hobs] at eff; obtain ⟨_, _, _, _, ht, _⟩ := eff; rw [congrArg CellState.work ht] at hd; exact .inl ⟨ret', hd⟩
  | registerWork h0 cap0 =>
    rw [hobs] at eff; obtain ⟨_, ht, _⟩ := eff; rw [congrArg CellState.work ht] at hd
    by_cases heq : h = h0
    · subst heq; rw [WorkState.entries_set_eq] at hd; cases hd
    · rw [WorkState.entries_set_ne _ _ heq] at hd; exact .inl ⟨ret', hd⟩
  | enterWork h0 cap0 =>
    rw [hobs] at eff; obtain ⟨_, _, ht, _⟩ := eff; rw [congrArg CellState.work ht] at hd
    by_cases heq : h = h0
    · subst heq; rw [WorkState.entries_set_eq] at hd; cases hd
    · rw [WorkState.entries_set_ne _ _ heq] at hd; exact .inl ⟨ret', hd⟩
  | leaveWork h0 cap0 val0 keep0 =>
    rw [hobs] at eff; obtain ⟨_, _, ht, _⟩ := eff; rw [congrArg CellState.work ht] at hd
    by_cases heq : h = h0
    · subst heq; rw [WorkState.entries_set_eq] at hd
      cases hd; exact .inr ⟨keep0, rfl, rfl⟩
    · rw [WorkState.entries_set_ne _ _ heq] at hd; exact .inl ⟨ret', hd⟩
  | disconnectWork h0 =>
    rw [hobs] at eff; obtain ⟨_, _, _, _, _, ht, _⟩ := eff; rw [congrArg CellState.work ht] at hd
    by_cases heq : h = h0
    · subst heq; rw [WorkState.entries_set_eq] at hd; cases hd
    · rw [WorkState.entries_set_ne _ _ heq] at hd; exact .inl ⟨ret', hd⟩
  | returnSite r =>
    rw [hobs] at eff
    rcases r with ⟨site, arg, reply, ticket⟩
    cases site with
    | run_parse_Input_dispatch_loop_0 =>
      cases reply with
      | Err _ =>
        obtain ⟨ht, _⟩ := eff; rw [congrArg CellState.work ht] at hd; exact .inl ⟨ret', hd⟩
      | Ok h0 =>
        obtain ⟨st, hprev, ht, _⟩ := eff; rw [congrArg CellState.work ht] at hd
        by_cases heq : h = h0
        · subst heq; rw [WorkState.entries_set_eq] at hd
          cases hd; exact .inl ⟨false, hprev⟩
        · rw [WorkState.entries_set_ne _ _ heq] at hd; exact .inl ⟨ret', hd⟩
    | run_parse_Input_dispatch_loop_1 =>
      cases reply with
      | Err _ =>
        obtain ⟨ht, _⟩ := eff; rw [congrArg CellState.work ht] at hd; exact .inl ⟨ret', hd⟩
      | Ok h0 =>
        obtain ⟨st, hprev, ht, _⟩ := eff; rw [congrArg CellState.work ht] at hd
        by_cases heq : h = h0
        · subst heq; rw [WorkState.entries_set_eq] at hd
          cases hd; exact .inl ⟨false, hprev⟩
        · rw [WorkState.entries_set_ne _ _ heq] at hd; exact .inl ⟨ret', hd⟩
    | wait_parse_Input_join_abandoned_loop | wait_parse_Input_settle_batch_loop =>
      cases reply with
      | Ok _ =>
        obtain ⟨_, _, _, ht, _⟩ := eff; rw [congrArg CellState.work ht] at hd
        by_cases heq : h = arg
        · subst heq; rw [WorkState.entries_set_eq] at hd; cases hd
        · rw [WorkState.entries_set_ne _ _ heq] at hd; exact .inl ⟨ret', hd⟩
      | Err _ =>
        obtain ⟨_, _, ht, _⟩ := eff; rw [congrArg CellState.work ht] at hd
        by_cases heq : h = arg
        · subst heq; rw [WorkState.entries_set_eq] at hd; cases hd
        · rw [WorkState.entries_set_ne _ _ heq] at hd; exact .inl ⟨ret', hd⟩
    | declaring_parse_Input_install =>
      obtain ⟨_, ht, _⟩ := eff; rw [congrArg CellState.work ht] at hd; exact .inl ⟨ret', hd⟩
    | pass_check_check_declaration_loop =>
      obtain ⟨_, _, ht, _⟩ := eff; rw [congrArg CellState.work ht] at hd; exact .inl ⟨ret', hd⟩
    | draw_parse_transaction_Input_checkpoint | storeSize | decodedBytes _
      | claim_parse_Shared_Insts_Leap_kernelParseRanges_next_range
      | catchWorker_parse_worker_entry_0 | catchWorker_parse_worker_entry_1
      | catchWorker_parse_Input_recheck_0 =>
      obtain ⟨ht, _⟩ := eff; rw [congrArg CellState.work ht] at hd; exact .inl ⟨ret', hd⟩
    | exclusive _ | tailCapacity _ | baseCapacity _ | hintTailCapacity | cacheCapacity
      | onceLockNew _ _ | onceLockGetOrInit _ _ | mutexNew _ =>
      obtain ⟨_, ht, _⟩ := eff; rw [congrArg CellState.work ht] at hd; exact .inl ⟨ret', hd⟩
    | onceLockGetMut _ | onceLockTake _ =>
      obtain ⟨_, _, ht, _⟩ := eff; rw [congrArg CellState.work ht] at hd; exact .inl ⟨ret', hd⟩
    | onceLockGetMutBack _ =>
      obtain ⟨_, _, _, ht, _⟩ := eff; rw [congrArg CellState.work ht] at hd; exact .inl ⟨ret', hd⟩
    | mutexLock _ =>
      obtain ⟨_, _, _, _, _, _, _, ht, _⟩ := eff; rw [congrArg CellState.work ht] at hd; exact .inl ⟨ret', hd⟩
    | mutexUnlock _ =>
      obtain ⟨_, _, _, _, ht, _⟩ := eff; rw [congrArg CellState.work ht] at hd; exact .inl ⟨ret', hd⟩

/-- Starting from `WorkState.empty`, any `.done val sentAt` entry in `t.work` was produced by an
earlier `leaveWork h cap val keep` label in the replayed log at position `sentAt`. -/
theorem CellReplay.work_done_has_leave {A p atom pos s t} {ls : List (Label A p)}
    (run : CellReplay atom pos s ls t) (hinit : s.work = WorkState.empty)
    {h : parse.checkers.Handle WorkerValue} {cap val sentAt ret}
    (hd : t.work.entries h = some ⟨cap, .done val sentAt, ret⟩) :
    ∃ pre post owner keep, ls = pre ++ ⟨owner, .leaveWork h cap val keep⟩ :: post ∧
      pos + pre.length = sentAt := by
  suffices gen : ∀ {pos s t} {ls : List (Label A p)},
      CellReplay atom pos s ls t →
      ∀ {ret}, t.work.entries h = some ⟨cap, .done val sentAt, ret⟩ →
      (∃ ret₀, s.work.entries h = some ⟨cap, .done val sentAt, ret₀⟩) ∨
      (∃ pre post owner keep, ls = pre ++ ⟨owner, .leaveWork h cap val keep⟩ :: post ∧
        pos + pre.length = sentAt) by
    rcases gen run hd with ⟨ret₀, hnone⟩ | hfound
    · rw [hinit] at hnone; cases hnone
    · exact hfound
  intro pos s t ls hrun
  induction hrun with
  | nil _ _ =>
    intro ret hd; exact .inl ⟨ret, hd⟩
  | @cons pos s l mid ls t step tail ih =>
    intro ret hd
    rcases ih hd with ⟨ret₁, hmid⟩ | ⟨pre, post, owner, keep, hls, hpos⟩
    · rcases step.work_done_step hmid with ⟨ret₀, hs⟩ | ⟨keep, hobs, rfl⟩
      · exact .inl ⟨ret₀, hs⟩
      · refine .inr ⟨[], ls, l.activation, keep, ?_, by simp⟩
        cases l; simp only at hobs; subst hobs; rfl
    · refine .inr ⟨l :: pre, post, owner, keep, ?_, by simp only [List.length_cons]; omega⟩
      simp [hls]


private theorem CellStep.work_capture_step {A p atom pos s t} {l : Label A p}
    {h : parse.checkers.Handle WorkerValue} {cap st ret}
    (step : CellStep (A := A) atom pos s l t)
    (hs : s.work.entries h = some ⟨cap, st, ret⟩) :
    ∃ st' ret', t.work.entries h = some ⟨cap, st', ret'⟩ := by
  obtain ⟨_, ⟨tls, _, eff⟩, _⟩ := step.heapAndAtomic
  cases hobs : l.observation with
  | worker _ _ =>
    rw [hobs] at eff; obtain ⟨_, _, _, ht, _⟩ := eff; rw [congrArg CellState.work ht]; exact ⟨st, ret, hs⟩
  | pushScope _ _ _ _ =>
    rw [hobs] at eff; obtain ⟨_, _, _, _, ht, _⟩ := eff; rw [congrArg CellState.work ht]; exact ⟨st, ret, hs⟩
  | popScope _ | bindPool _ | flagWrite _ _ =>
    rw [hobs] at eff; obtain ⟨_, _, ht, _⟩ := eff; rw [congrArg CellState.work ht]; exact ⟨st, ret, hs⟩
  | poll loc _ _ =>
    cases loc <;> (rw [hobs] at eff; simp only at eff)
    · obtain ⟨ht, _⟩ := eff; rw [congrArg CellState.work ht]; exact ⟨st, ret, hs⟩
    · obtain ⟨_, ht, _⟩ := eff; rw [congrArg CellState.work ht]; exact ⟨st, ret, hs⟩
  | dropPublic _ | enterABI _ _ | leaveABI _ _ _ _ | beginSite _ _ _ | draw _ _ _ =>
    rw [hobs] at eff; obtain ⟨ht, _⟩ := eff; rw [congrArg CellState.work ht]; exact ⟨st, ret, hs⟩
  | onceLockInit _ _ _ _ _ =>
    rw [hobs] at eff; obtain ⟨_, ht, _⟩ := eff; rw [congrArg CellState.work ht]; exact ⟨st, ret, hs⟩
  | unwindMutex _ _ _ =>
    rw [hobs] at eff; obtain ⟨_, _, _, _, ht, _⟩ := eff; rw [congrArg CellState.work ht]; exact ⟨st, ret, hs⟩
  | registerWork h0 cap0 =>
    rw [hobs] at eff; obtain ⟨hnone, ht, _⟩ := eff; rw [congrArg CellState.work ht]
    by_cases heq : h = h0
    · subst heq; rw [hs] at hnone; cases hnone
    · rw [WorkState.entries_set_ne _ _ heq]; exact ⟨st, ret, hs⟩
  | enterWork h0 cap0 =>
    rw [hobs] at eff; obtain ⟨ret0, hprev, ht, _⟩ := eff; rw [congrArg CellState.work ht]
    by_cases heq : h = h0
    · subst heq; rw [hs] at hprev; cases hprev
      rw [WorkState.entries_set_eq]; exact ⟨.running, ret, rfl⟩
    · rw [WorkState.entries_set_ne _ _ heq]; exact ⟨st, ret, hs⟩
  | leaveWork h0 cap0 val0 _ =>
    rw [hobs] at eff; obtain ⟨ret0, hprev, ht, _⟩ := eff; rw [congrArg CellState.work ht]
    by_cases heq : h = h0
    · subst heq; rw [hs] at hprev; cases hprev
      rw [WorkState.entries_set_eq]; exact ⟨.done val0 pos, ret, rfl⟩
    · rw [WorkState.entries_set_ne _ _ heq]; exact ⟨st, ret, hs⟩
  | disconnectWork h0 =>
    rw [hobs] at eff; obtain ⟨cap0, st0, ret0, hprev, _, ht, _⟩ := eff; rw [congrArg CellState.work ht]
    by_cases heq : h = h0
    · subst heq; rw [hs] at hprev; cases hprev
      rw [WorkState.entries_set_eq]; exact ⟨.disconnected, ret, rfl⟩
    · rw [WorkState.entries_set_ne _ _ heq]; exact ⟨st, ret, hs⟩
  | returnSite r =>
    rw [hobs] at eff
    rcases r with ⟨site, arg, reply, ticket⟩
    cases site with
    | run_parse_Input_dispatch_loop_0 =>
      cases reply with
      | Err _ =>
        obtain ⟨ht, _⟩ := eff; rw [congrArg CellState.work ht]; exact ⟨st, ret, hs⟩
      | Ok h0 =>
        obtain ⟨st0, hprev, ht, _⟩ := eff; rw [congrArg CellState.work ht]
        by_cases heq : h = h0
        · subst heq; rw [hs] at hprev; cases hprev
          rw [WorkState.entries_set_eq]; exact ⟨st, true, rfl⟩
        · rw [WorkState.entries_set_ne _ _ heq]; exact ⟨st, ret, hs⟩
    | run_parse_Input_dispatch_loop_1 =>
      cases reply with
      | Err _ =>
        obtain ⟨ht, _⟩ := eff; rw [congrArg CellState.work ht]; exact ⟨st, ret, hs⟩
      | Ok h0 =>
        obtain ⟨st0, hprev, ht, _⟩ := eff; rw [congrArg CellState.work ht]
        by_cases heq : h = h0
        · subst heq; rw [hs] at hprev; cases hprev
          rw [WorkState.entries_set_eq]; exact ⟨st, true, rfl⟩
        · rw [WorkState.entries_set_ne _ _ heq]; exact ⟨st, ret, hs⟩
    | wait_parse_Input_join_abandoned_loop | wait_parse_Input_settle_batch_loop =>
      cases reply with
      | Ok _ =>
        obtain ⟨cap0, _, hprev, ht, _⟩ := eff; rw [congrArg CellState.work ht]
        by_cases heq : h = arg
        · subst heq; rw [hs] at hprev; cases hprev
          rw [WorkState.entries_set_eq]; exact ⟨.waited, true, rfl⟩
        · rw [WorkState.entries_set_ne _ _ heq]; exact ⟨st, ret, hs⟩
      | Err _ =>
        obtain ⟨cap0, hprev, ht, _⟩ := eff; rw [congrArg CellState.work ht]
        by_cases heq : h = arg
        · subst heq; rw [hs] at hprev; cases hprev
          rw [WorkState.entries_set_eq]; exact ⟨.waited, true, rfl⟩
        · rw [WorkState.entries_set_ne _ _ heq]; exact ⟨st, ret, hs⟩
    | declaring_parse_Input_install =>
      obtain ⟨_, ht, _⟩ := eff; rw [congrArg CellState.work ht]; exact ⟨st, ret, hs⟩
    | pass_check_check_declaration_loop =>
      obtain ⟨_, _, ht, _⟩ := eff; rw [congrArg CellState.work ht]; exact ⟨st, ret, hs⟩
    | draw_parse_transaction_Input_checkpoint | storeSize | decodedBytes _
      | claim_parse_Shared_Insts_Leap_kernelParseRanges_next_range
      | catchWorker_parse_worker_entry_0 | catchWorker_parse_worker_entry_1
      | catchWorker_parse_Input_recheck_0 =>
      obtain ⟨ht, _⟩ := eff; rw [congrArg CellState.work ht]; exact ⟨st, ret, hs⟩
    | exclusive _ | tailCapacity _ | baseCapacity _ | hintTailCapacity | cacheCapacity
      | onceLockNew _ _ | onceLockGetOrInit _ _ | mutexNew _ =>
      obtain ⟨_, ht, _⟩ := eff; rw [congrArg CellState.work ht]; exact ⟨st, ret, hs⟩
    | onceLockGetMut _ | onceLockTake _ =>
      obtain ⟨_, _, ht, _⟩ := eff; rw [congrArg CellState.work ht]; exact ⟨st, ret, hs⟩
    | onceLockGetMutBack _ =>
      obtain ⟨_, _, _, ht, _⟩ := eff; rw [congrArg CellState.work ht]; exact ⟨st, ret, hs⟩
    | mutexLock _ =>
      obtain ⟨_, _, _, _, _, _, _, ht, _⟩ := eff; rw [congrArg CellState.work ht]; exact ⟨st, ret, hs⟩
    | mutexUnlock _ =>
      obtain ⟨_, _, _, _, ht, _⟩ := eff; rw [congrArg CellState.work ht]; exact ⟨st, ret, hs⟩

/-- Once a handle `h` is registered in `WorkState` with `capture = cap`, every subsequent
state in the `CellReplay` preserves `capture = cap`. -/
theorem CellReplay.work_capture_stable {A p atom pos s t} {ls : List (Label A p)}
    (run : CellReplay atom pos s ls t)
    {h : parse.checkers.Handle WorkerValue} {cap st ret}
    (hs : s.work.entries h = some ⟨cap, st, ret⟩) :
    ∃ st' ret', t.work.entries h = some ⟨cap, st', ret'⟩ := by
  induction run generalizing st ret with
  | nil _ _ => exact ⟨st, ret, hs⟩
  | cons step _ ih =>
    obtain ⟨st₁, ret₁, hmid⟩ := step.work_capture_step hs
    exact ih hmid

end Leap.Host.Occurrence
