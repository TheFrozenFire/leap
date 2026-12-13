module

public import LeapRefinement.Statement.Runs
public import LeapRefinement.Statement.Soundness
public import LeapRefinement.EndStatement.Statement
public import Model.Host
public import LeapRefinement.Host.WorkerProgram

/-!
# Concrete non-vacuity witness decomposition (`NonVacuous (Runs b)`, `kernel-end-statement-leap.md` §1.4 item 0)

Decomposes both concrete witness runs of `NonVacuous (Runs b)` — the 7-call accepting run
(`def D : Type := Prop`, `flush → Ok ()`) and the 5-call rejecting run (`def D : Prop := Prop`,
`flush → Err err`) — directly through `BoundaryReplay` over `Leap.Host.Occurrence` (`BodyEq` +
`RetainedFrame`) via `ExecToSerial` (`Host/Concurrent.lean`), with zero extra premises beyond
`(host : ExtractionAndHostPremises b)`.

Even with `threads = 1` (`workers = 1`), `parse.Input.dispatch_batch` runs a cursor worker through the checking pool
(`Checkers::run`, extracted): the flush creates the task and result channels, starts a checking thread with `spawn` on a
lane the process allocates, sends it the work and receives its outcome. Accordingly, this module builds a serial
runtime on one caller lane (`CallerSerial`) over wildcard-free `QuietCursorOK` (matching `Host/ResourceReplay.lean`'s
`SiteEffect`); the non-flush steps extend it by `callerSerial_snoc_entry`, and the flush steps (`step_flush_good`,
`step_flush_bad`) extend it themselves, with the caller's and the thread's activations replayed together. All
non-flush steps are stated uniformly over `sessionEntryCode` with a `QuietCursorOK` cursor, so they hold identically
whether `str_name`/`level`/`node` use `Body.lift` (`q = []`) or generated cores.
-/

@[expose] public section

namespace Leap.Statement

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Host Leap.Host.Generated Leap.Host.Occurrence
open Leap.Host.Transfer (ArcReplyOK)

/-! ### Serial replay helpers over `ExecToSerial` -/

/-- Whether a site's leaf return consumes a read of its own (`returnInputs` is nonempty). -/
def siteReadsOnReturn : Generated.Site → Bool
  | .localKeyGet => true
  | _ => false

/-- A wildcard-free replayable cursor of immediate sites (`bodySite k = false`) on a lane with
registered `(h, tls)` that leaves all `CellState` tables unchanged (`t = s`), emits `preds = []`,
is not a checkpoint draw, is not a `OnceLock::get_or_init`, is not a `catch_worker` site, reads the lane's limits
at `DECLARING` and polls only `NEVER`, reading `false` (matching `SiteEffect` in `Host/ResourceReplay.lean:132-240` and `siteEntryCode_finished` in
`Host/SiteCode.lean:100`). -/
def QuietCursorOK {p : Nat} (h : WorkerHeap p) (tls : ThreadLocal p)
    (q : Cursor Generated.signature) : Prop :=
  ∀ r ∈ q,
    match r with
    | ⟨.localKeyGet, k, reply, _⟩ => DeclaringReply tls k reply
    | ⟨.atomicBoolLoad, arg, reply, _⟩ => Flag.ofCell (p := p) arg.1.cell = some .never ∧ reply = false
    | ⟨.exclusive _, arg, reply, _⟩ => ArcReplyOK arg reply
    | ⟨.vecCapacity _, arg, reply, _⟩ => arg.val.length ≤ reply.val
    | ⟨.hintTailCapacity, arg, reply, _⟩ => arg.contents.entries.length ≤ reply.val
    | ⟨.cacheCapacity, arg, reply, _⟩ => arg.contents.entries.length ≤ reply.val
    | ⟨.storeSize, _, _, _⟩ => True
    | ⟨.decodedBytes _, _, _, _⟩ => True
    | _ => False

/-- A cursor `q` on a lane with registered `(h, tls)` whose every reply is either an immediate
quiet site (`QuietCursorOK`) or a non-panicking `catch_worker` site whose pinned `siteEntryCode`
evaluates to the exact returned value on an inner immediate `QuietCursorOK` cursor. -/
def QuietCatchCursorOK {p : Nat} (h : WorkerHeap p) (tls : ThreadLocal p)
    (q : Cursor Generated.signature) : Prop :=
  ∀ r ∈ q,
    QuietCursorOK h tls (List.cons r List.nil) ∨
    ∃ (k : Generated.Site) (a : Generated.Arg k) (v : Generated.Reply k) (t : Nat)
      (qIn : Cursor Generated.signature),
      r = ⟨k, a, v, t⟩ ∧
      (k = .catchWorker_parse_worker_entry_0 ∨
       k = .catchWorker_parse_worker_entry_1 ∨
       k = .catchWorker_parse_Input_recheck_0) ∧
      isCatchErr r = false ∧
      (siteEntryCode (A := sessionABI) k a).body.eval
        (siteEntryCode (A := sessionABI) k a).body.entry qIn =
        Result.ok ((siteEntryCode (A := sessionABI) k a).pack v, []) ∧
      QuietCursorOK h tls qIn

/-- Every immediate quiet cursor is also a quiet catch-bearing cursor. -/
theorem QuietCursorOK.toCatch {p : Nat} {h : WorkerHeap p} {tls : ThreadLocal p}
    {q : Cursor Generated.signature} (hq : QuietCursorOK h tls q) :
    QuietCatchCursorOK h tls q :=
  fun r hr => .inl fun r' hr' => by
    simp only [List.mem_singleton] at hr'
    subst hr'
    exact hq r' hr

/-- Any implication preserving `QuietCursorOK` preserves `QuietCatchCursorOK`. -/
theorem QuietCatchCursorOK.mono {p p' : Nat} {h : WorkerHeap p} {tls : ThreadLocal p}
    {h' : WorkerHeap p'} {tls' : ThreadLocal p'} {q : Cursor Generated.signature}
    (f : ∀ q', QuietCursorOK h tls q' → QuietCursorOK h' tls' q')
    (hq : QuietCatchCursorOK h tls q) : QuietCatchCursorOK h' tls' q := by
  intro r hr
  rcases hq r hr with h1 | ⟨k, a, v, t, qIn, hrEq, hk, hne, heval, hqIn⟩
  · exact .inl (f (List.cons r List.nil) h1)
  · exact .inr ⟨k, a, v, t, qIn, hrEq, hk, hne, heval, f qIn hqIn⟩

/-- A serial `ConcurrentRuntime` on a caller lane `lane₀` (registered in `heap`) wires
`code (.thread start) = threadEntryCode start` and `code (.site k a) = siteEntryCode k a`, keeps
`OpenPublic σ.log = []`, `now.public = endState pref`, every logged ticket below `now.nextTicket`, and the caller lane
idle. Because `atom` is not pinned beyond `σ.log.length`, appending a call updates `atom` only at positions
`≥ σ.log.length`. -/
structure CallerSerial (b : BuildIdentity) (pref : RustPrefix) (σ : ConcurrentRuntime) where
  serial : ExecToSerial b pref σ
  lane₀ : ResourceId σ.p .lane
  tls₀ : ThreadLocal σ.p
  tls₀Init : tls₀.limits = ScopedLimits.initial σ.p
  cellsEq : σ.now.cells = σ.base.cells
  lane₀Reg : σ.now.cells.heap.read ⟨.lane, lane₀, .threadLocal⟩ = some tls₀
  openEmpty : OpenPublic σ.log = []
  openCallsEmpty : Leap.Statement.OpenCalls σ.log = []
  pubEq : σ.now.public = endState pref
  ticketsBelow : ∀ l ∈ σ.log, l.activation.ticket.serial < σ.now.nextTicket
  liveInputs : ∀ i, (endState pref).inputs i ≠ none → Leap.Statement.Live sessionDiscipline σ.log (.input i)
  liveTokens : ∀ t, (endState pref).tokens t ≠ none → Leap.Statement.Live sessionDiscipline σ.log (.token t)
  noUnwind : ∀ l ∈ σ.log, ∀ c args, l.observation ≠ .leaveUnwoundABI c args
  siteCode : ∀ k a, σ.code (.site k a) = siteEntryCode k a
  threadCode : ∀ start, σ.code (.thread start) = threadEntryCode start
  lane₀Idle : σ.now.stack lane₀ = []

/-- The heap of the base runtime: the caller's lane, allocated, so the lanes `spawn` starts come after it. -/
def callerHeap : WorkerHeap 0 := (WorkerHeap.createLane Heap.empty).2

/-- The caller's lane in the base runtime. -/
def callerLane : ResourceId 0 .lane := (WorkerHeap.createLane Heap.empty).1

-- The first lane `spawn` starts from the base runtime is not the caller's.
example : (WorkerHeap.createLane callerHeap).1 ≠ callerLane := by
  simp [callerHeap, callerLane, WorkerHeap.createLane, Heap.allocate, Heap.empty]

-- A lane started from a process start with lanes already present is none of them.
example {h : WorkerHeap 0} (start : HeapAtStart h) {id : ResourceId 0 .lane} (present : h.entry .lane id ≠ none) :
    h.createLane.1 ≠ id :=
  start.createLane_new present

/-- Base caller serial runtime for the empty prefix `[]` (from `b.kernel = extractedImage`), with the caller lane
allocated in the heap and `threadEntryCode` for thread activations. -/
theorem callerSerial_nil {b : BuildIdentity} (hb : b.kernel = extractedImage) :
    ∃ σ : ConcurrentRuntime, Nonempty (CallerSerial b List.nil σ) := by
  let code : CodeTable sessionABI := fun e =>
    match e with
    | .abi c args => sessionEntryCode c args
    | .site k a => siteEntryCode k a
    | .thread start => threadEntryCode start
    | .stagedDrop path => stagedDropEntryCode path
  let tls₀ : ThreadLocal 0 := ThreadLocal.initial 0
  let atom : AtomicExecution 0 :=
    { event := fun _ => none, initial := fun _ => none,
      source := fun _ => .initial, modificationBefore := fun _ _ _ => False }
  let r : Resources code 0 :=
    { «public» := HostState.empty
      cells := { CellState.empty 0 with heap := callerHeap }
      stack := fun _ => []
      nextTicket := 0 }
  have hnil : ∀ {α : Type} (pre : List α) (l : α), ¬ (pre ++ [l] <+: []) := by
    intro α pre l h
    have := h.length_le
    simp at this
  let σ : ConcurrentRuntime :=
    { p := 0, code := code, atom := atom, base := r, now := r, log := [],
      replay := .nil _ _,
      start := ⟨rfl, rfl, (HeapAtStart.empty.createLane : HeapAtStart callerHeap), rfl, rfl, rfl, rfl, FileState.empty_fresh⟩,
      pinned := ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩,
      caller := ⟨⟨fun pre l h => absurd h (hnil pre l), fun pre l h => absurd h (hnil pre l)⟩,
        ⟨fun pre l h => absurd h (hnil pre l), fun pre l h => absurd h (hnil pre l),
          fun pre l h => absurd h (hnil pre l)⟩,
        fun pre l post h => by simp at h⟩ }
  refine ⟨σ, ⟨⟨⟨hb, rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩,
      fun pre l h => absurd h (hnil pre l)⟩,
      callerLane, tls₀, rfl, rfl, ?_, rfl, rfl, rfl,
      fun _ h => (nomatch h),
      fun _ h => absurd rfl h,
      fun _ h => absurd rfl h,
      fun _ h => (nomatch h),
      fun _ _ => rfl, fun _ => rfl, rfl⟩⟩
  show callerHeap.read ⟨.lane, callerLane, .threadLocal⟩ = some (ThreadLocal.initial 0)
  exact Heap.read_allocated _ _ _ _

/-! #### Serial replay infrastructure -/

/-- Renumber the tickets of bind events so that the `j`-th enter/leave pair carries `T j`. -/
def retickEvents (T : Nat → Nat) : Nat → List BindEvent → List BindEvent
  | _, [] => []
  | j, .enter _ k a :: xs => .enter (T j) k a :: retickEvents T j xs
  | j, .leave r :: xs => .leave { r with ticket := T j } :: retickEvents T (j + 1) xs

/-- The number of returns in a list of bind events. -/
def leaveCount : List BindEvent → Nat
  | [] => 0
  | .enter .. :: xs => leaveCount xs
  | .leave _ :: xs => leaveCount xs + 1

/-- A cursor state with its outstanding ticket renumbered to `T j`. -/
def retickState {F : Type} (T : Nat → Nat) (j : Nat) : CursorState F → CursorState F
  | .running f => .running f
  | .waiting f _ => .waiting f (T j)

/-- Bodies read replies by site, argument and value only, so a prefix run survives renumbering its
tickets. -/
theorem BodyPrefix.retick {α : Type} {b : Body Generated.signature α} {s s' : CursorState b.Frame}
    {xs : List BindEvent} (h : BodyPrefix b s xs s') (T : Nat → Nat) (j : Nat) :
    BodyPrefix b (retickState T j s) (retickEvents T j xs)
      (retickState T (j + leaveCount xs) s') := by
  induction h generalizing j with
  | stop => simpa only [retickEvents, leaveCount, Nat.add_zero] using BodyPrefix.stop _
  | reduce atBind _ ih => exact .reduce atBind (ih j)
  | enter atBind _ ih => exact .enter atBind (ih j)
  | @leave f k a resume t v xs final atBind tail ih =>
    have h := ih (j + 1)
    rw [show j + 1 + leaveCount xs = j + (leaveCount xs + 1) by omega] at h
    exact .leave atBind h

theorem retickEvents_cursorEvents (T : Nat → Nat) (q : Cursor Generated.signature) (j : Nat) :
    retickEvents T j (cursorEvents q) = cursorEvents (reticket T j q) := by
  induction q generalizing j with
  | nil => rfl
  | cons r rs ih =>
    simp only [cursorEvents, List.flatMap_cons, List.cons_append, List.nil_append, reticket,
      retickEvents] at ih ⊢
    rw [ih (j + 1)]

/-- Split a prefix run at its first instruction entry. -/
theorem BodyPrefix.split_enter {α : Type} {b : Body Generated.signature α} {s s'' : CursorState b.Frame} {t : Nat}
    {k : Generated.Site} {a : Generated.Arg k} {xs : List BindEvent}
    (h : BodyPrefix b s (.enter t k a :: xs) s'') :
    ∃ g, BodyPrefix b s ([.enter t k a]) (.waiting g t) ∧ BodyPrefix b (.waiting g t) xs s'' := by
  generalize hx : BindEvent.enter t k a :: xs = ys at h
  induction h with
  | stop => cases hx
  | reduce atBind _ ih =>
    obtain ⟨g, h1, h2⟩ := ih hx
    exact ⟨g, .reduce atBind h1, h2⟩
  | enter atBind tail _ =>
    simp only [List.cons.injEq, BindEvent.enter.injEq] at hx
    obtain ⟨⟨rfl, rfl, ha⟩, rfl⟩ := hx
    obtain rfl := eq_of_heq ha
    exact ⟨_, .enter atBind (.stop _), tail⟩
  | leave => cases hx

/-- Split a prefix run waiting on an instruction at its return. -/
theorem BodyPrefix.split_leave {α : Type} {b : Body Generated.signature α} {g : b.Frame} {t : Nat}
    {r : ReplyAt Generated.signature} {xs : List BindEvent} {s'' : CursorState b.Frame}
    (h : BodyPrefix b (.waiting g t) (.leave r :: xs) s'') :
    ∃ s', BodyPrefix b (.waiting g t) ([.leave r]) s' ∧ BodyPrefix b s' xs s'' := by
  cases h with
  | leave atBind tail => exact ⟨_, .leave atBind (.stop _), tail⟩

/-- Equal entry codes evaluate alike. -/
theorem entryEval_congr {e : Entry sessionABI} {E E' : EntryCode e} (h : E = E')
    {q : Cursor Generated.signature} {r : e.Return}
    (run : E'.body.eval E'.body.entry q = .ok (E'.pack r, List.nil)) :
    E.body.eval E.body.entry q = .ok (E.pack r, List.nil) := by
  subst h; exact run

/-- `BoundaryReplay` over `ls` starting at `history` only inspects `atom.event` and `atom.source`
at positions `pos ∈ [history.length, history.length + ls.length)`. Updating `atom` outside that
range preserves the replay verbatim. -/
theorem boundaryReplay_atom_congr {A : ABI} {p : Nat} {code : CodeTable A} {ops : PublicOps A p}
    {atom₁ atom₂ : AtomicExecution p} {history ls : List (Label A p)} {s t : Resources code p}
    (heq : ∀ pos, history.length ≤ pos → pos < history.length + ls.length →
      atom₁.event pos = atom₂.event pos ∧ atom₁.source pos = atom₂.source pos)
    (run : BoundaryReplay ops atom₁ history s ls t) :
    BoundaryReplay ops atom₂ history s ls t := by
  induction run with
  | nil _ _ => exact .nil _ _
  | @cons hist st lab mid rest fin head tail ih =>
    have h0 := heq hist.length (Nat.le_refl _) (by simp)
    have hcells : CellStep atom₂ hist.length st.cells lab mid.cells := by
      refine ⟨head.cells.draw, ?_, ?_⟩
      · obtain ⟨preds, heff, hev⟩ := head.cells.heapAndAtomic
        exact ⟨preds, heff, h0.1 ▸ hev⟩
      · intro loc src bit hobs
        exact h0.2 ▸ head.cells.readSource loc src bit hobs
    refine .cons ⟨head.publicEffect, hcells, head.stack⟩ (ih ?_)
    intro pos h1 h2
    simp only [List.length_append, List.length_singleton] at h1 h2
    exact heq pos (by omega) (by simp; omega)

/-- Every site admitted by `QuietCursorOK` is an immediate (non-body) site. -/
private theorem quietCursorOK_bodySite_false {p : Nat} {h : WorkerHeap p} {tls : ThreadLocal p}
    {k : Generated.Site} {a : Generated.Arg k} {v : Generated.Reply k} {t : Nat}
    (hok : QuietCursorOK h tls (List.cons ⟨k, a, v, t⟩ List.nil)) :
    bodySite k = false := by
  have hr := hok _ List.mem_cons_self
  cases k <;> simp [bodySite] at hr ⊢

/-- Every site admitted by `QuietCursorOK` leaves the pending destructor token list unchanged. -/
private theorem quietCursorOK_updateDrops {p : Nat} {h : WorkerHeap p} {tls : ThreadLocal p}
    {k : Generated.Site} {a : Generated.Arg k} {v : Generated.Reply k} {t t' : Nat}
    (hok : QuietCursorOK h tls (List.cons ⟨k, a, v, t⟩ List.nil)) (drops : List DropItem) :
    UpdateDrops drops ⟨k, a, v, t'⟩ drops := by
  have hr := hok _ List.mem_cons_self
  cases k <;> simp [UpdateDrops] at hr ⊢

/-- `siteAction` ignores the reply ticket. -/
private theorem siteAction_ticket_irrel {p : Nat} {k : Generated.Site} {a : Generated.Arg k}
    {v : Generated.Reply k} (t₁ t₂ : Nat) :
    siteAction (p := p) ⟨k, a, v, t₁⟩ = siteAction (p := p) ⟨k, a, v, t₂⟩ := by
  cases k <;> rfl

/-- Transport `FinishedFrom` across an `EntryCode` equality. -/
private theorem finishedFrom_entry_congr {A : ABI} {e : Entry A} {E₁ E₂ : EntryCode e}
    (h : E₁ = E₂) {evs : List BindEvent} {r : e.Return}
    (hfin : FinishedFrom E₂.body (.running E₂.body.entry) evs (E₂.pack r)) :
    FinishedFrom E₁.body (.running E₁.body.entry) evs (E₁.pack r) := by
  subst h; exact hfin

/-- A single reply in `QuietCursorOK` satisfies `CellEffect` leaving the entire 5-field `CellState`
unchanged, with `preds = []`, `drawEvent = none`, `isOnceLockGetOrInit = false`, and
`isCatchErr = false`. -/
theorem quietCursorOK_cellEffect {p : Nat} {cells : CellState p} {tls : ThreadLocal p}
    {owner : Activation p} (hreg : cells.heap.read ⟨.lane, owner.lane, .threadLocal⟩ = some tls)
    {k : Generated.Site} {a : Generated.Arg k} {v : Generated.Reply k} {t t' : Nat}
    (hok : QuietCursorOK cells.heap tls (List.cons ⟨k, a, v, t⟩ List.nil)) (pos : Nat) :
    CellEffect (A := sessionABI) cells ⟨owner, .returnSite ⟨k, a, v, t'⟩⟩ pos cells List.nil ∧
    (⟨owner, .returnSite ⟨k, a, v, t'⟩⟩ : Label sessionABI p).drawEvent = none ∧
    isOnceLockGetOrInit k = false ∧
    isCatchErr ⟨k, a, v, t'⟩ = false := by
  have hr := hok _ List.mem_cons_self
  cases k with
  | localKeyGet => exact ⟨⟨tls, hreg, hr, rfl, rfl⟩, rfl, rfl, rfl⟩
  | atomicBoolLoad =>
    exact ⟨⟨tls, hreg, by simp [SiteEffect, CellState.FlagLive, hr.1]⟩, rfl, rfl, rfl⟩
  | exclusive _ => exact ⟨⟨tls, hreg, hr, rfl, rfl⟩, rfl, rfl, rfl⟩
  | vecCapacity _ => exact ⟨⟨tls, hreg, hr, rfl, rfl⟩, rfl, rfl, rfl⟩
  | hintTailCapacity => exact ⟨⟨tls, hreg, hr, rfl, rfl⟩, rfl, rfl, rfl⟩
  | cacheCapacity => exact ⟨⟨tls, hreg, hr, rfl, rfl⟩, rfl, rfl, rfl⟩
  | storeSize => exact ⟨⟨tls, hreg, rfl, rfl⟩, rfl, rfl, rfl⟩
  | decodedBytes _ => exact ⟨⟨tls, hreg, rfl, rfl⟩, rfl, rfl, rfl⟩
  | _ => exact hr.elim

/-- Replays a `QuietCursorOK` cursor `q` as consecutive `beginSite`/`returnSite` pairs on any
registered lane, leaving `cells` and `public` unchanged and advancing `nextTicket` by `q.length`.
Used by `callerSerial_snoc_quiet`. -/
theorem quiet_pairs_replay {p : Nat} {code : CodeTable sessionABI}
    {atom : AtomicExecution p} {lane : ResourceId p .lane} {tls : ThreadLocal p}
    {owner : Activation p} (howner : owner.lane = lane)
    {e : Entry sessionABI} (hleaf : e.resourceLeaf = false)
    (hsite : ∀ k a, code (.site k a) = siteEntryCode k a)
    {R : Resources code p}
    (hreg : R.cells.heap.read ⟨.lane, lane, .threadLocal⟩ = some tls)
    {parent : Option (Activation p)} {restStack : List (Saved code p)}
    {q : Cursor Generated.signature} {j : Nat}
    {s s_end : CursorState (code e).body.Frame} {hist : List (Label sessionABI p)}
    (hatom : ∀ i (hi : i < q.length), atom.event (hist.length + 2 * i) = some ⟨lane, [], .other⟩ ∧
      atom.event (hist.length + 2 * i + 1) = some ⟨lane, [], siteAction q[i]⟩)
    (hcur : QuietCursorOK R.cells.heap tls q)
    (hpref : BodyPrefix (code e).body s (cursorEvents (reticket id j q)) s_end) :
    ∃ (labels : List (Label sessionABI p)) (s' : CursorState (code e).body.Frame),
      labels.length = 2 * q.length ∧
      (∀ l ∈ labels, l.activation = owner ∧ l.isABI = false ∧
        ∀ d, l.observation ≠ .dropPublic d) ∧
      BodyPrefix (code e).body s' List.nil s_end ∧
      BoundaryReplay (sessionPublicOps p) atom hist
        { R with
          stack := Function.update R.stack lane (⟨owner, parent, e, s, false, []⟩ :: restStack)
          nextTicket := j }
        labels
        { R with
          stack := Function.update R.stack lane (⟨owner, parent, e, s', false, []⟩ :: restStack)
          nextTicket := j + q.length } := by
  subst howner
  induction q generalizing j s hist with
  | nil =>
    exact ⟨[], s, rfl, (fun _ h => nomatch h), hpref, by simpa using BoundaryReplay.nil _ _⟩
  | cons r rs ih =>
    rcases r with ⟨k, a, v, t⟩
    simp only [reticket, cursorEvents, List.flatMap_cons, List.cons_append, List.nil_append, id_eq] at hpref
    obtain ⟨g, hEnter, hAfterEnter⟩ := BodyPrefix.split_enter hpref
    obtain ⟨s₁, hLeave, hTail⟩ := BodyPrefix.split_leave hAfterEnter
    have hcurHead : QuietCursorOK R.cells.heap tls (List.cons ⟨k, a, v, t⟩ List.nil) := by
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact hcur _ List.mem_cons_self
    have hcurTail : QuietCursorOK R.cells.heap tls rs :=
      fun x hx => hcur x (List.mem_cons_of_mem _ hx)
    have hat0 := hatom 0 (Nat.zero_lt_succ _)
    simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at hat0
    let l₁ : Label sessionABI p := ⟨owner, .beginSite ⟨j⟩ k a⟩
    let l₂ : Label sessionABI p := ⟨owner, .returnSite ⟨k, a, v, j⟩⟩
    let R₀ : Resources code p :=
      { R with
        stack := Function.update R.stack owner.lane (⟨owner, parent, e, s, false, []⟩ :: restStack)
        nextTicket := j }
    let R₁ : Resources code p :=
      { R with
        stack := Function.update R.stack owner.lane
          (Saved.start code ⟨owner.lane, ⟨j⟩⟩ (some owner) (.site k a) ::
            ⟨owner, parent, e, .waiting g j, false, []⟩ :: restStack)
        nextTicket := j + 1 }
    let R₂ : Resources code p :=
      { R with
        stack := Function.update R.stack owner.lane (⟨owner, parent, e, s₁, false, []⟩ :: restStack)
        nextTicket := j + 1 }
    have hstep1 : BoundaryStep (sessionPublicOps p) atom hist R₀ l₁ R₁ := by
      refine ⟨rfl, ?_, ?_⟩
      · refine ⟨rfl, ⟨[], ⟨tls, hreg, rfl, rfl⟩, ?_⟩, ?_⟩
        · simpa [l₁, Label.action] using hat0.1
        · intro _ _ _ h; cases h
      · refine ⟨?_, ?_⟩
        · change BracketStep code owner j (Function.update R.stack owner.lane _ owner.lane)
            (some (.beginSite ⟨j⟩ k a)) (j + 1) (Function.update R.stack owner.lane _ owner.lane)
          rw [Function.update_self, Function.update_self]
          exact .beginSite hleaf rfl hEnter
        · intro l hl
          change Function.update R.stack owner.lane _ l = Function.update R.stack owner.lane _ l
          rw [Function.update_of_ne hl, Function.update_of_ne hl]
    have hce := quietCursorOK_cellEffect (owner := owner) (t' := j) (hreg) hcurHead (hist.length + 1)
    have hstep2 : BoundaryStep (sessionPublicOps p) atom (hist ++ [l₁]) R₁ l₂ R₂ := by
      refine ⟨rfl, ?_, ?_⟩
      · refine ⟨?_, ⟨[], by simpa [List.length_append] using hce.1, ?_⟩, ?_⟩
        · change DrawAt R.cells.draws l₂ R.cells.draws
          unfold DrawAt; rw [hce.2.1]
        · have hact : l₂.action = siteAction ⟨k, a, v, t⟩ := siteAction_ticket_irrel j t
          simpa [l₂, hact, List.length_append] using hat0.2
        · intro _ _ _ h; cases h
      · refine ⟨?_, ?_⟩
        · change BracketStep code owner (j + 1) (Function.update R.stack owner.lane _ owner.lane)
            (some (.returnSite ⟨k, a, v, j⟩)) (j + 1) (Function.update R.stack owner.lane _ owner.lane)
          rw [Function.update_self, Function.update_self]
          have hfin : FinishedFrom (code (.site k a)).body (.running (code (.site k a)).body.entry)
              (returnInputs ⟨k, a, v, j⟩) ((code (.site k a)).pack v) :=
            finishedFrom_entry_congr (hsite k a)
              (siteEntryCode_finished k a v j (quietCursorOK_bodySite_false hcurHead))
          exact .returnSite hce.2.2.1 hce.2.2.2 hfin hLeave (quietCursorOK_updateDrops hcurHead List.nil)
        · intro l hl
          change Function.update R.stack owner.lane _ l = Function.update R.stack owner.lane _ l
          rw [Function.update_of_ne hl, Function.update_of_ne hl]
    have hatTail : ∀ i (hi : i < rs.length),
        atom.event ((hist ++ [l₁, l₂]).length + 2 * i) = some ⟨owner.lane, [], .other⟩ ∧
        atom.event ((hist ++ [l₁, l₂]).length + 2 * i + 1) = some ⟨owner.lane, [], siteAction rs[i]⟩ := by
      intro i hi
      have hi' : i + 1 < (⟨k, a, v, t⟩ :: rs).length := Nat.succ_lt_succ hi
      have h := hatom (i + 1) hi'
      simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢
      simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    obtain ⟨tailLabels, s', hlen, hmem, hpref', hrep⟩ := ih hcurTail hTail hatTail
    refine ⟨l₁ :: l₂ :: tailLabels, s', by simp [hlen]; omega, ?_, hpref', ?_⟩
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact ⟨rfl, rfl, fun _ h => by cases h⟩
      · rcases List.mem_cons.mp hl with rfl | hl
        · exact ⟨rfl, rfl, fun _ h => by cases h⟩
        · exact hmem l hl
    · have hrep' : BoundaryReplay (sessionPublicOps p) atom ((hist ++ [l₁]) ++ [l₂]) R₂ tailLabels
          { R with
            stack := Function.update R.stack owner.lane (⟨owner, parent, e, s', false, []⟩ :: restStack)
            nextTicket := j + (rs.length + 1) } := by
        simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrep
      exact .cons hstep1 (.cons hstep2 hrep')

private theorem openCalls_append_nonABI {A : ABI} {p : Nat} (xs ls : List (Label A p))
    (h : ∀ l ∈ ls, l.isABI = false) :
    Leap.Statement.OpenCalls (xs ++ ls) = Leap.Statement.OpenCalls xs := by
  induction ls using List.reverseRecOn with
  | nil => simp
  | append_singleton ys l ih =>
    have hno := h l (by simp)
    rw [← List.append_assoc]
    unfold Leap.Statement.OpenCalls
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hstep : (match l.observation with
      | .enterABI c _ => (l.activation, c) :: Leap.Statement.OpenCalls (xs ++ ys)
      | .leaveABI .. | .leaveUnwoundABI .. =>
          (Leap.Statement.OpenCalls (xs ++ ys)).filter fun x => decide (x.1 ≠ l.activation)
      | _ => Leap.Statement.OpenCalls (xs ++ ys)) = Leap.Statement.OpenCalls (xs ++ ys) := by
      cases ho : l.observation <;> simp [Label.isABI, ho] at hno ⊢
    change (match l.observation with
      | .enterABI c _ => (l.activation, c) :: Leap.Statement.OpenCalls (xs ++ ys)
      | .leaveABI .. | .leaveUnwoundABI .. =>
          (Leap.Statement.OpenCalls (xs ++ ys)).filter fun x => decide (x.1 ≠ l.activation)
      | _ => Leap.Statement.OpenCalls (xs ++ ys)) = _
    rw [hstep]
    exact ih (fun x hx => h x (List.mem_append_left _ hx))

private theorem openPublic_nonABI_fold {p : Nat} (acc : List (Activation p × ReceiverAccess))
    {ls : List (Label sessionABI p)} (h : ∀ l ∈ ls, l.isABI = false) :
    ls.foldl openPublicStep acc = acc := by
  induction ls generalizing acc with
  | nil => rfl
  | cons l ls ih =>
    have hno := h l List.mem_cons_self
    have hstep : openPublicStep acc l = acc := by
      unfold openPublicStep
      cases ho : l.observation <;> simp [Label.isABI, ho] at hno ⊢
    simp only [List.foldl_cons, hstep]
    exact ih acc (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem projectLeaveReturns_nonABI {p : Nat} {ls : List (Label sessionABI p)}
    (h : ∀ l ∈ ls, l.isABI = false) : projectLeaveReturns ls = [] := by
  unfold projectLeaveReturns
  rw [List.filterMap_eq_nil_iff]
  intro l hl
  have hno := h l hl
  cases ho : l.observation <;> simp [Label.isABI, ho] at hno ⊢

private theorem sessionArgsAt_uses_present {st : HostState} {c : Call} {args : SessionArgs c}
    (hargs : sessionArgsAt st c = some args) {h : SessionDrop} {u : Leap.Statement.Use}
    (hmem : (h, u) ∈ sessionUses c) :
    match h with
    | .input i => st.inputs i ≠ none
    | .token t => st.tokens t ≠ none := by
  cases c with
  | newInput _ => simp [sessionUses] at hmem
  | commitCp iid tid =>
    simp only [sessionUses, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · intro hnone; simp [sessionArgsAt, hnone] at hargs
    · intro hnone; simp [sessionArgsAt, hnone] at hargs
  | rollbackCp iid tid =>
    simp only [sessionUses, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · intro hnone; simp [sessionArgsAt, hnone] at hargs
    · intro hnone; simp [sessionArgsAt, hnone] at hargs
  | _ =>
    simp only [sessionUses, List.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨rfl, _⟩ := hmem
    intro hnone
    simp [sessionArgsAt, hnone] at hargs

private theorem live_append_call {p : Nat} {log labels : List (Label sessionABI p)}
    {owner : Activation p} {c : Call} {args : SessionArgs c} {ret : CallReturn c}
    {out : SessionWriteback c args ret} {h : SessionDrop}
    (hlive : Leap.Statement.Live sessionDiscipline log h)
    (hlabels : ∀ l ∈ labels, l.isABI = false ∧ ∀ d, l.observation ≠ .dropPublic d)
    (hnotMoved : (h, Leap.Statement.Use.moved) ∉ sessionUses c) :
    Leap.Statement.Live sessionDiscipline
      (log ++ ⟨owner, .enterABI c args⟩ :: (labels ++ [⟨owner, .leaveABI c args ret out⟩])) h := by
  obtain ⟨pre, l, post, rfl, hret, hpost⟩ := hlive
  refine ⟨pre, l, post ++ ⟨owner, .enterABI c args⟩ :: (labels ++ [⟨owner, .leaveABI c args ret out⟩]),
    by simp [List.append_assoc], hret, ?_⟩
  intro l' hl'
  rcases List.mem_append.mp hl' with hl' | hl'
  · exact hpost l' hl'
  · rcases List.mem_cons.mp hl' with rfl | hl'
    · refine ⟨by simp, fun c' args' hobs => ?_⟩
      cases hobs
      exact hnotMoved
    · rcases List.mem_append.mp hl' with hl' | hl'
      · have ⟨hnoAbi, hnoDrop⟩ := hlabels l' hl'
        refine ⟨hnoDrop h, fun c' args' hobs => ?_⟩
        simp [Label.isABI, hobs] at hnoAbi
      · simp only [List.mem_singleton] at hl'
        subst hl'
        exact ⟨by simp, fun _ _ hobs => by cases hobs⟩

private theorem sessionLeaveState_live {p : Nat} {st post : HostState}
    {log labels : List (Label sessionABI p)}
    {owner : Activation p} {c : Call} {args : SessionArgs c} {ret : CallReturn c}
    {out : SessionWriteback c args ret}
    (hargs : sessionArgsAt st c = some args)
    (hleave : sessionLeaveState st c args ret out = some post)
    (hlabels : ∀ l ∈ labels, l.isABI = false ∧ ∀ d, l.observation ≠ .dropPublic d)
    (hIn : ∀ i, st.inputs i ≠ none → Leap.Statement.Live sessionDiscipline log (.input i))
    (hTk : ∀ t, st.tokens t ≠ none → Leap.Statement.Live sessionDiscipline log (.token t)) :
    (∀ i, post.inputs i ≠ none →
      Leap.Statement.Live sessionDiscipline
        (log ++ ⟨owner, .enterABI c args⟩ :: (labels ++ [⟨owner, .leaveABI c args ret out⟩])) (.input i)) ∧
    (∀ t, post.tokens t ≠ none →
      Leap.Statement.Live sessionDiscipline
        (log ++ ⟨owner, .enterABI c args⟩ :: (labels ++ [⟨owner, .leaveABI c args ret out⟩])) (.token t)) := by
  have hretLive : ∀ h ∈ sessionReturned c ret,
      Leap.Statement.Live sessionDiscipline
        (log ++ ⟨owner, .enterABI c args⟩ :: (labels ++ [⟨owner, .leaveABI c args ret out⟩])) h := by
    intro h hh
    refine ⟨log ++ ⟨owner, .enterABI c args⟩ :: labels, ⟨owner, .leaveABI c args ret out⟩, [],
      by simp [List.append_assoc], ⟨c, args, ret, out, rfl, hh⟩, fun _ h => nomatch h⟩
  have hnoMoveInput : ∀ i, (SessionDrop.input i, Leap.Statement.Use.moved) ∉ sessionUses c := by
    intro i; cases c <;> simp [sessionUses]
  have hkeepIn : ∀ i iid inp', post.inputs = setKey st.inputs iid (some inp') →
      (SessionDrop.input iid, Leap.Statement.Use.exclusive) ∈ sessionUses c →
      post.inputs i ≠ none →
      Leap.Statement.Live sessionDiscipline
        (log ++ ⟨owner, .enterABI c args⟩ :: (labels ++ [⟨owner, .leaveABI c args ret out⟩])) (.input i) := by
    intro i iid inp' hpi huse hi
    apply live_append_call (hIn i _) hlabels (hnoMoveInput i)
    by_cases hEq : i = iid
    · subst hEq
      exact sessionArgsAt_uses_present hargs huse
    · rw [hpi] at hi; simpa [setKey, hEq] using hi
  constructor
  · intro i hi
    cases c with
    | newInput _ =>
      simp only [sessionLeaveState] at hleave
      split at hleave
      · rename_i hretEq
        cases hleave
        by_cases hEq : i = st.nextInputId
        · subst hEq; subst hretEq
          exact hretLive (.input _) (by simp [sessionReturned])
        · exact live_append_call (hIn i (by simpa [setKey, hEq] using hi)) hlabels (hnoMoveInput i)
      · cases hleave
    | inspect _ _ =>
      cases hleave
      exact live_append_call (hIn i hi) hlabels (hnoMoveInput i)
    | checkpoint iid =>
      rcases out with ⟨inp', rawRet⟩
      cases ret <;> cases rawRet <;> simp only [sessionLeaveState] at hleave
      · split at hleave
        · cases hleave; exact hkeepIn i iid inp' rfl (by simp [sessionUses]) hi
        · cases hleave
      · cases hleave
      · cases hleave
      · split at hleave
        · cases hleave; exact hkeepIn i iid inp' rfl (by simp [sessionUses]) hi
        · cases hleave
    | commitCp iid tid =>
      cases ret with
      | Ok u =>
        cases u; simp only [sessionLeaveState] at hleave
        split at hleave
        · split at hleave
          · cases hleave; exact hkeepIn i iid out rfl (by simp [sessionUses]) hi
          · cases hleave
        · cases hleave
      | Err _ =>
        cases hleave; exact hkeepIn i iid out rfl (by simp [sessionUses]) hi
    | rollbackCp iid tid =>
      cases ret with
      | Ok u =>
        cases u; simp only [sessionLeaveState] at hleave
        split at hleave
        · split at hleave
          · cases hleave; exact hkeepIn i iid out rfl (by simp [sessionUses]) hi
          · cases hleave
        · cases hleave
      | Err _ =>
        cases hleave; exact hkeepIn i iid out rfl (by simp [sessionUses]) hi
    | _ =>
      cases hleave; exact hkeepIn i _ out rfl (by simp [sessionUses]) hi
  · intro t ht
    cases c with
    | newInput _ =>
      simp only [sessionLeaveState] at hleave
      split at hleave
      · cases hleave; exact live_append_call (hTk t ht) hlabels (by simp [sessionUses])
      · cases hleave
    | inspect _ _ =>
      cases hleave; exact live_append_call (hTk t ht) hlabels (by simp [sessionUses])
    | checkpoint iid =>
      rcases out with ⟨inp', rawRet⟩
      cases ret <;> cases rawRet <;> simp only [sessionLeaveState] at hleave
      · split at hleave
        · rename_i hretEq
          cases hleave
          by_cases hEq : t = (st.nextTokenEvent, 0)
          · subst hEq; subst hretEq
            exact hretLive (.token _) (by simp [sessionReturned])
          · exact live_append_call (hTk t (by simp [setKey, hretEq, hEq] at ht; exact ht)) hlabels (by simp [sessionUses])
        · cases hleave
      · cases hleave
      · cases hleave
      · split at hleave
        · cases hleave; exact live_append_call (hTk t ht) hlabels (by simp [sessionUses])
        · cases hleave
    | commitCp iid tid =>
      cases ret with
      | Ok u =>
        cases u; simp only [sessionLeaveState] at hleave
        split at hleave
        · split at hleave
          · cases hleave; exact live_append_call (hTk t ht) hlabels (by simp [sessionUses])
          · cases hleave
        · cases hleave
      | Err _ =>
        cases hleave; exact live_append_call (hTk t ht) hlabels (by simp [sessionUses])
    | rollbackCp iid tid =>
      have hrb : post.tokens = setKey st.tokens tid none := by
        cases ret with
        | Ok u =>
          cases u; simp only [sessionLeaveState] at hleave
          split at hleave
          · split at hleave
            · cases hleave; rfl
            · cases hleave
          · cases hleave
        | Err _ => cases hleave; rfl
      have hne : t ≠ tid := by
        intro hEq; subst hEq; rw [hrb] at ht; simp [setKey] at ht
      have hst : st.tokens t ≠ none := by rw [hrb] at ht; simpa [setKey, hne] using ht
      exact live_append_call (hTk t hst) hlabels (by simp [sessionUses, hne])
    | _ =>
      cases hleave; exact live_append_call (hTk t ht) hlabels (by simp [sessionUses])

private theorem prefix_append_cases {α : Type} {xs ys pre : List α} {l : α}
    (h : pre ++ [l] <+: xs ++ ys) :
    (pre ++ [l] <+: xs) ∨ ∃ mid, pre = xs ++ mid ∧ mid ++ [l] <+: ys := by
  obtain ⟨rest, hEq⟩ := h
  by_cases hlt : pre.length < xs.length
  · left
    have hlen : (pre ++ [l]).length ≤ xs.length := by simp; omega
    have h2 : pre ++ [l] = xs.take (pre ++ [l]).length := by
      have hEq1 : (pre ++ [l]) ++ rest = xs ++ ys := by simpa [List.append_assoc] using hEq
      have := congrArg (List.take (pre ++ [l]).length) hEq1
      rw [List.take_left, List.take_append_of_le_length hlen] at this
      exact this
    refine ⟨xs.drop (pre ++ [l]).length, ?_⟩
    have h3 : (pre ++ [l]) ++ xs.drop (pre ++ [l]).length = xs.take (pre ++ [l]).length ++ xs.drop (pre ++ [l]).length := by
      rw [← h2]
    exact h3.trans (List.take_append_drop _ xs)
  · right
    have hle : xs.length ≤ pre.length := Nat.le_of_not_lt hlt
    have hxs : pre.take xs.length = xs := by
      have := congrArg (List.take xs.length) hEq
      rw [List.append_assoc, List.take_append_of_le_length hle, List.take_left] at this
      exact this
    have hpre : pre = xs ++ pre.drop xs.length := by
      conv_lhs => rw [← List.take_append_drop xs.length pre]
      rw [hxs]
    refine ⟨pre.drop xs.length, hpre, rest, ?_⟩
    have hEq' : xs ++ (pre.drop xs.length ++ [l] ++ rest) = xs ++ ys := by
      rw [hpre] at hEq
      simpa [List.append_assoc] using hEq
    exact List.append_cancel_left hEq'

/-- The event of a serial call from state `st`: no caller drops between calls, limits are `st`'s,
and `installedDelta` carries the declarations installed by the call (empty for non-declare calls). -/
def serialEvent (st : HostState) (c : Call) (ret : CallReturn c) (post : HostState)
    (installedDelta : List (U32 × Kernel.env.Decl) := []) : CallEvent :=
  ⟨c, st, ret, post, ⟨[], [], st.limits, installedDelta, []⟩⟩

private theorem hostFrameBetween_serialEvent (st : HostState) (c : Call)
    (delta : List (U32 × Kernel.env.Decl)) :
    @HostFrameBetween c st (@HostObs.mk c List.nil List.nil st.limits delta List.nil) st :=
  ⟨fun _ => rfl, rfl, fun _ => rfl, rfl, fun _ => rfl, fun _ => rfl, rfl⟩

/-- Appends one quiet serial call event `ev = serialEvent (endState pref) c ret post delta`
(no worker dispatch, cursor `q` satisfying `QuietCursorOK`) to a `CallerSerial` runtime,
updating `atom` only at positions `≥ σ.log.length` and keeping `cells` unchanged and the caller
lane idle. -/
theorem callerSerial_snoc_quiet {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    (hs : CallerSerial b pref σ) {c : Call} {args : SessionArgs c} {ret : CallReturn c}
    {out : SessionWriteback c args ret} {post : HostState}
    {delta : List (U32 × Kernel.env.Decl)}
    {q : Cursor Generated.signature}
    (hret : RetainedFrame (serialEvent (endState pref) c ret post delta)
      (sessionArmWitness c args ret out))
    (hargs : sessionArgsAt (endState pref) c = some args)
    (hleave : sessionLeaveState (endState pref) c args ret out = some post)
    (hbody : BodyEq (serialEvent (endState pref) c ret post delta)
      (sessionArmWitness c args ret out) q)
    (hcur : QuietCursorOK σ.now.cells.heap hs.tls₀ q) :
    ∃ (σ' : ConcurrentRuntime) (hs' : CallerSerial b (pref ++ [serialEvent (endState pref) c ret post delta]) σ'),
      ∀ q, QuietCursorOK σ.now.cells.heap hs.tls₀ q → QuietCursorOK σ'.now.cells.heap hs'.tls₀ q := by
  let ev := serialEvent (endState pref) c ret post delta
  let n0 := σ.log.length
  let j0 := σ.now.nextTicket
  let owner : Activation σ.p := ⟨hs.lane₀, ⟨j0⟩⟩
  let l_enter : Label sessionABI σ.p := ⟨owner, .enterABI c args⟩
  let l_leave : Label sessionABI σ.p := ⟨owner, .leaveABI c args ret out⟩
  -- 1. Extract the reticketed BodyPrefix from BodyEq
  have hEvalSess : (sessionEntryCode c args).body.eval (sessionEntryCode c args).body.entry q =
      .ok ((sessionEntryCode c args).pack ⟨ret, out⟩, List.nil) :=
    (sessionEntry_eval_iff ev args out q List.nil).mpr hbody
  have hEvalCode : (σ.code (.abi c args)).body.eval (σ.code (.abi c args)).body.entry q =
      .ok ((σ.code (.abi c args)).pack ⟨ret, out⟩, List.nil) :=
    entryEval_congr (σ.pinned.abi c args) hEvalSess
  obtain ⟨last, hpref0, hdone⟩ := Body.finished_of_eval hEvalCode
  have hpref : BodyPrefix (σ.code (.abi c args)).body (.running (σ.code (.abi c args)).body.entry)
      (cursorEvents (reticket id (j0 + 1) q)) (.running last) := by
    have hrt := BodyPrefix.retick hpref0 id (j0 + 1)
    rw [retickEvents_cursorEvents] at hrt
    simpa [retickState] using hrt
  -- 2. Extend atom at positions ≥ n0
  let atom' : AtomicExecution σ.p :=
    { event := fun pos =>
        if pos < n0 then σ.atom.event pos
        else if pos = n0 then some ⟨hs.lane₀, [], .other⟩
        else if pos < n0 + 1 + 2 * q.length then
          let d := pos - (n0 + 1)
          if d % 2 = 0 then some ⟨hs.lane₀, [], .other⟩
          else if hi : d / 2 < q.length then some ⟨hs.lane₀, [], siteAction q[d / 2]⟩
          else none
        else if pos = n0 + 1 + 2 * q.length then some ⟨hs.lane₀, [], .other⟩
        else none
      initial := σ.atom.initial
      source := σ.atom.source
      modificationBefore := σ.atom.modificationBefore }
  have hrepOld : BoundaryReplay (sessionPublicOps σ.p) atom' List.nil σ.base σ.log σ.now := by
    refine boundaryReplay_atom_congr (fun pos _ h2 => ?_) σ.replay
    simp only [List.length_nil, Nat.zero_add] at h2
    exact ⟨by simp [atom', n0, h2], rfl⟩
  -- 3. Replay enterABI
  let R_mid : Resources σ.code σ.p :=
    { σ.now with
      stack := Function.update σ.now.stack hs.lane₀ ([Saved.start σ.code owner none (.abi c args)])
      nextTicket := j0 + 1 }
  have hstepEnter : BoundaryStep (sessionPublicOps σ.p) atom' σ.log σ.now l_enter R_mid := by
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨hs.tls₀.limits, ?_, ?_⟩
      · simp [WorkerHeap.declaring, l_enter, owner, hs.lane₀Reg]
      · dsimp only [sessionPublicOps, R_mid]
        rw [hs.pubEq, hargs]
        split
        · rfl
        · contradiction
    · refine ⟨rfl, ⟨[], ⟨hs.tls₀, hs.lane₀Reg, rfl, rfl⟩, ?_⟩, fun _ _ _ h => by cases h⟩
      simp [atom', n0, l_enter, owner, Label.action]
    · refine ⟨?_, ?_⟩
      · change BracketStep σ.code owner j0 (σ.now.stack hs.lane₀)
          (some (.enter c args)) (j0 + 1) (Function.update σ.now.stack hs.lane₀ _ hs.lane₀)
        rw [hs.lane₀Idle, Function.update_self]
        exact .enter rfl
      · intro l hl
        change Function.update σ.now.stack hs.lane₀ _ l = σ.now.stack l
        exact Function.update_of_ne hl _ _
  -- 4. Replay the quiet site pairs via quiet_pairs_replay
  have hatPairs : ∀ i (hi : i < q.length),
      atom'.event ((σ.log ++ [l_enter]).length + 2 * i) = some ⟨hs.lane₀, [], .other⟩ ∧
      atom'.event ((σ.log ++ [l_enter]).length + 2 * i + 1) = some ⟨hs.lane₀, [], siteAction q[i]⟩ := by
    intro i hi
    have hlen1 : (σ.log ++ [l_enter]).length = n0 + 1 := by simp [n0]
    rw [hlen1]
    constructor
    · have h1 : ¬ (n0 + 1 + 2 * i < n0) := by omega
      have h2 : ¬ (n0 + 1 + 2 * i = n0) := by omega
      have h3 : n0 + 1 + 2 * i < n0 + 1 + 2 * q.length := by omega
      have h4 : (n0 + 1 + 2 * i - (n0 + 1)) % 2 = 0 := by omega
      dsimp only [atom']
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_left h4]
    · have h1 : ¬ (n0 + 1 + 2 * i + 1 < n0) := by omega
      have h2 : ¬ (n0 + 1 + 2 * i + 1 = n0) := by omega
      have h3 : n0 + 1 + 2 * i + 1 < n0 + 1 + 2 * q.length := by omega
      have h4 : ¬ ((n0 + 1 + 2 * i + 1 - (n0 + 1)) % 2 = 0) := by omega
      have h5 : (n0 + 1 + 2 * i + 1 - (n0 + 1)) / 2 = i := by omega
      dsimp only [atom']
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_right h4]
      rw [dite_eq_left (by omega)]
      have hget : q[(n0 + 1 + 2 * i + 1 - (n0 + 1)) / 2]'(by omega) = q[i]'hi := by
        congr 1
      rw [hget]
  obtain ⟨labels, s', hlabelsLen, hlabelsProp, hprefEnd, hrepPairs⟩ :=
    quiet_pairs_replay (atom := atom') (lane := hs.lane₀) (tls := hs.tls₀) (owner := owner) rfl
      (e := .abi c args) rfl hs.siteCode (R := σ.now) hs.lane₀Reg (parent := none) (restStack := [])
      (q := q) (j := j0 + 1) (hist := σ.log ++ [l_enter]) hatPairs hcur hpref
  -- 5. Replay leaveABI
  let R_beforeLeave : Resources σ.code σ.p :=
    { σ.now with
      stack := Function.update σ.now.stack hs.lane₀ ([⟨owner, none, .abi c args, s', false, []⟩])
      nextTicket := j0 + 1 + q.length }
  let R_final : Resources σ.code σ.p :=
    { σ.now with
      «public» := post
      nextTicket := j0 + 1 + q.length }
  have hstepLeave : BoundaryStep (sessionPublicOps σ.p) atom' ((σ.log ++ [l_enter]) ++ labels)
      R_beforeLeave l_leave R_final := by
    refine ⟨?_, ?_, ?_⟩
    · change sessionLeaveState σ.now.public c args ret out = some post
      rw [hs.pubEq, hleave]
    · refine ⟨rfl, ⟨[], ⟨hs.tls₀, hs.lane₀Reg, rfl, rfl⟩, ?_⟩, fun _ _ _ h => by dsimp only [l_leave] at h; cases h⟩
      have hlenL : ((σ.log ++ [l_enter]) ++ labels).length = n0 + 1 + 2 * q.length := by
        simp [n0, hlabelsLen]; omega
      rw [hlenL]
      have h1 : ¬ (n0 + 1 + 2 * q.length < n0) := by omega
      have h2 : ¬ (n0 + 1 + 2 * q.length = n0) := by omega
      have h3 : ¬ (n0 + 1 + 2 * q.length < n0 + 1 + 2 * q.length) := by omega
      dsimp only [atom', l_leave, owner, Label.action]
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left rfl]
    · refine ⟨?_, ?_⟩
      · change BracketStep σ.code owner (j0 + 1 + q.length)
          (Function.update σ.now.stack hs.lane₀ _ hs.lane₀)
          (some (.leave c args ret out)) (j0 + 1 + q.length) (σ.now.stack hs.lane₀)
        rw [Function.update_self, hs.lane₀Idle]
        exact .leave ⟨last, hprefEnd, hdone⟩
      · intro l hl
        change σ.now.stack l = Function.update σ.now.stack hs.lane₀ _ l
        exact (Function.update_of_ne hl _ _).symm
  -- 6. Combine the full replay
  let suffix : List (Label sessionABI σ.p) := l_enter :: (labels ++ [l_leave])
  have hrepSuffix : BoundaryReplay (sessionPublicOps σ.p) atom' σ.log σ.now suffix R_final := by
    refine .cons hstepEnter ?_
    exact hrepPairs.append (.cons hstepLeave (.nil _ _))
  have hrepAll : BoundaryReplay (sessionPublicOps σ.p) atom' List.nil σ.base (σ.log ++ suffix) R_final := by
    have := hrepOld.append (by simpa using hrepSuffix)
    exact this
  -- 7. Helper properties on labels and OpenCalls / OpenPublic
  have hlabelsNoAbi : ∀ l ∈ labels, l.isABI = false := fun l hl => (hlabelsProp l hl).2.1
  have hlabelsNoDrop : ∀ l ∈ labels, ∀ d, l.observation ≠ .dropPublic d := fun l hl => (hlabelsProp l hl).2.2
  have hlabelsAct : ∀ l ∈ labels, l.activation = owner := fun l hl => (hlabelsProp l hl).1
  have hOpenCallsMid : Leap.Statement.OpenCalls (σ.log ++ l_enter :: labels) = [(owner, c)] := by
    have hsplit : σ.log ++ l_enter :: labels = (σ.log ++ [l_enter]) ++ labels := by
      simp [List.append_assoc]
    rw [hsplit, openCalls_append_nonABI _ _ hlabelsNoAbi]
    have hstep : Leap.Statement.OpenCalls (σ.log ++ [l_enter]) = (owner, c) :: Leap.Statement.OpenCalls σ.log := by
      unfold Leap.Statement.OpenCalls
      rw [List.foldl_append]
      rfl
    rw [hstep, hs.openCallsEmpty]; rfl
  have hOpenCallsFinal : Leap.Statement.OpenCalls (σ.log ++ suffix) = [] := by
    have hsplit : σ.log ++ suffix = (σ.log ++ l_enter :: labels) ++ [l_leave] := by
      simp [suffix, List.append_assoc]
    rw [hsplit]
    have hstep : Leap.Statement.OpenCalls ((σ.log ++ l_enter :: labels) ++ [l_leave]) =
        (Leap.Statement.OpenCalls (σ.log ++ l_enter :: labels)).filter (fun x => decide (x.1 ≠ owner)) := by
      unfold Leap.Statement.OpenCalls
      rw [List.foldl_append]
      rfl
    rw [hstep, hOpenCallsMid]
    change List.filter (fun x : Activation σ.p × Call => decide (x.1 ≠ owner)) ([(owner, c)]) = []
    simp
  have hOpenPubMid : OpenPublic (σ.log ++ l_enter :: labels) = [(owner, receiverAccess c)] := by
    rw [OpenPublic_append]
    simp only [hs.openEmpty, List.foldl_cons, openPublicStep, l_enter]
    exact openPublic_nonABI_fold [(owner, receiverAccess c)] hlabelsNoAbi
  have hOpenPubFinal : OpenPublic (σ.log ++ suffix) = [] := by
    have hsplit : σ.log ++ suffix = (σ.log ++ l_enter :: labels) ++ [l_leave] := by
      simp [suffix, List.append_assoc]
    rw [hsplit, OpenPublic_append, hOpenPubMid]
    simp [openPublicStep, l_leave]
  -- Helper: classify any prefix `pre ++ [l] <+: σ.log ++ suffix`
  have hSplitPref : ∀ (pre : List (Label sessionABI σ.p)) (l : Label sessionABI σ.p),
      pre ++ [l] <+: σ.log ++ suffix →
      (pre ++ [l] <+: σ.log) ∨
      (pre = σ.log ∧ l = l_enter) ∨
      (l ∈ labels ∧ ∃ m, pre = σ.log ++ l_enter :: m) ∨
      (pre = σ.log ++ l_enter :: labels ∧ l = l_leave) := by
    intro pre l hpref
    rcases prefix_append_cases hpref with h1 | ⟨mid, rfl, h2⟩
    · exact .inl h1
    · cases mid with
      | nil =>
        obtain ⟨rest, hEq⟩ := h2
        simp only [List.nil_append, List.cons_append, suffix, List.cons.injEq] at hEq
        exact .inr (.inl ⟨by simp, hEq.1⟩)
      | cons x xs =>
        obtain ⟨rest, hEq⟩ := h2
        simp only [List.cons_append, suffix, List.cons.injEq] at hEq
        obtain ⟨rfl, htail⟩ := hEq
        rcases prefix_append_cases (xs := labels) (ys := [l_leave]) ⟨rest, htail⟩ with h3 | ⟨m', rfl, h4⟩
        · obtain ⟨r3, hr3⟩ := h3
          have hlmem : l ∈ labels := by rw [← hr3]; simp
          exact .inr (.inr (.inl ⟨hlmem, xs, rfl⟩))
        · cases m' with
          | nil =>
            obtain ⟨r4, hr4⟩ := h4
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at hr4
            exact .inr (.inr (.inr ⟨by simp, hr4.1⟩))
          | cons y ys =>
            obtain ⟨r4, hr4⟩ := h4
            simp at hr4
  -- 8. Prove WellBehavedCaller sessionDiscipline (σ.log ++ suffix)
  have hBorrow : Leap.Statement.Borrowing sessionDiscipline (σ.log ++ suffix) := by
    constructor
    · intro pre l hpref c' args' hobs
      rcases hSplitPref pre l hpref with h1 | ⟨rfl, rfl⟩ | ⟨hlmem, _, _⟩ | ⟨_, rfl⟩
      · exact σ.caller.1.1 pre l h1 c' args' hobs
      · cases hobs
        refine ⟨(fun act c0 hmem => by rw [hs.openCallsEmpty] at hmem; cases hmem), fun h u hu => ?_⟩
        refine ⟨?_, fun act c0 hmem => by rw [hs.openCallsEmpty] at hmem; cases hmem⟩
        have hpres := sessionArgsAt_uses_present hargs hu
        cases h with
        | input i => exact hs.liveInputs i hpres
        | token t => exact hs.liveTokens t hpres
      · have := hlabelsNoAbi l hlmem
        simp [Label.isABI, hobs] at this
      · cases hobs
    · intro pre l hpref h hobs
      rcases hSplitPref pre l hpref with h1 | ⟨_, rfl⟩ | ⟨hlmem, _, _⟩ | ⟨_, rfl⟩
      · exact σ.caller.1.2 pre l h1 h hobs
      · cases hobs
      · exact absurd hobs (hlabelsNoDrop l hlmem h)
      · cases hobs
  have hPairing : Leap.Statement.ReturnPairing (σ.log ++ suffix) := by
    refine ⟨?_, ?_, ?_⟩
    · intro pre l hpref c' args' ret' out' hobs
      rcases hSplitPref pre l hpref with h1 | ⟨_, rfl⟩ | ⟨hlmem, _, _⟩ | ⟨rfl, rfl⟩
      · exact σ.caller.2.1.1 pre l h1 c' args' ret' out' hobs
      · cases hobs
      · have := hlabelsNoAbi l hlmem; simp [Label.isABI, hobs] at this
      · cases hobs
        refine ⟨by rw [hOpenCallsMid]; exact List.mem_cons_self,
          σ.log, labels, rfl, fun l' hl' _ => hlabelsNoAbi l' hl'⟩
    · intro pre l hpref habi pre' l' hpref' htk
      rcases hSplitPref pre l hpref with h1 | ⟨rfl, rfl⟩ | ⟨hlmem, _, _⟩ | ⟨rfl, rfl⟩
      · exact σ.caller.2.1.2.1 pre l h1 habi pre' l' hpref' htk
      · obtain ⟨r', hr'⟩ := hpref'
        have hl'mem : l' ∈ σ.log := by rw [← hr']; simp
        have hlt := hs.ticketsBelow l' hl'mem
        have : l'.activation.ticket.serial = j0 := congrArg ResourceId.serial htk
        omega
      · rw [hlabelsNoAbi l hlmem] at habi; cases habi
      · obtain ⟨r', hr'⟩ := hpref'
        have hl'mem : l' ∈ σ.log ++ l_enter :: labels := by rw [← hr']; simp
        rcases List.mem_append.mp hl'mem with hlog | hrest
        · have hlt := hs.ticketsBelow l' hlog
          have : l'.activation.ticket.serial = j0 := congrArg ResourceId.serial htk
          omega
        · rcases List.mem_cons.mp hrest with rfl | hlab
          · rfl
          · rw [hlabelsAct l' hlab]
    · intro pre l hpref c' args' hobs
      rcases hSplitPref pre l hpref with h1 | ⟨_, rfl⟩ | ⟨hlmem, _, _⟩ | ⟨_, rfl⟩
      · exact σ.caller.2.1.2.2 pre l h1 c' args' hobs
      · cases hobs
      · have := hlabelsNoAbi l hlmem; simp [Label.isABI, hobs] at this
      · cases hobs
  have hNoUnw : ∀ l ∈ σ.log ++ suffix, ∀ c' args', l.observation ≠ .leaveUnwoundABI c' args' := by
    intro l hl c' args' hobs
    rcases List.mem_append.mp hl with hlog | hsuf
    · exact hs.noUnwind l hlog c' args' hobs
    · rcases List.mem_cons.mp hsuf with rfl | hsuf
      · cases hobs
      · rcases List.mem_append.mp hsuf with hlab | hlv
        · have := hlabelsNoAbi l hlab; simp [Label.isABI, hobs] at this
        · simp only [List.mem_singleton] at hlv; subst hlv; cases hobs
  have hNoReuse : Leap.Statement.NoReuseAfterUnwind sessionDiscipline (σ.log ++ suffix) := by
    intro pre l post' hEq c' args' hobs
    have hlmem : l ∈ σ.log ++ suffix := by rw [hEq]; simp
    exact absurd hobs (hNoUnw l hlmem c' args')
  -- 9. Assemble σ'
  let σ' : ConcurrentRuntime :=
    { p := σ.p, code := σ.code, atom := atom', base := σ.base, now := R_final,
      log := σ.log ++ suffix, replay := hrepAll, start := σ.start, pinned := σ.pinned,
      caller := ⟨hBorrow, hPairing, hNoReuse⟩ }
  -- 10. Prove ExecToSerial b (pref ++ [ev]) σ'
  have hprojSuffix : projectLeaveReturns suffix = [⟨c, ret⟩] := by
    have h1 : projectLeaveReturns labels = [] := projectLeaveReturns_nonABI hlabelsNoAbi
    unfold projectLeaveReturns at h1 ⊢
    simp [suffix, List.filterMap_append, h1, l_enter, l_leave]
  have hprojAll : (pref ++ [ev]).map (fun e => (⟨e.call, e.ret⟩ : (c : Call) × CallReturn c)) =
      projectLeaveReturns σ'.log := by
    rw [List.map_append, List.map_singleton, hs.serial.1.2.1]
    change projectLeaveReturns σ.log ++ [⟨c, ret⟩] = projectLeaveReturns (σ.log ++ suffix)
    unfold projectLeaveReturns at hprojSuffix ⊢
    rw [List.filterMap_append, hprojSuffix]
  have hExecConc : ExecToConcurrent b (pref ++ [ev]) σ' := by
    refine ⟨hs.serial.1.1, hprojAll, fun k hk => ?_⟩
    simp only [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
    · have hgetk : (pref ++ [ev])[k]'(by simp; omega) = pref[k]'hlt := List.getElem_append_left hlt
      have htakek : (pref ++ [ev]).take k = pref.take k := List.take_append_of_le_length (Nat.le_of_lt hlt)
      obtain ⟨hfb, ownk, priork, innerk, laterk, argsk, outk, hlogk, hlenk, hretk⟩ := hs.serial.1.2.2 k hlt
      dsimp only
      generalize hEvk : (pref ++ [ev])[k]'(by simp; omega) = evk
      rw [hgetk] at hEvk; subst hEvk; rw [htakek]
      refine ⟨hfb, ownk, priork, innerk, laterk ++ suffix, argsk, outk, ?_, hlenk, hretk⟩
      change σ.log ++ suffix = _
      rw [hlogk]
      simp [List.append_assoc]
    · have hgetn : (pref ++ [ev])[pref.length]'(by simp) = ev := by simp
      have htaken : (pref ++ [ev]).take pref.length = pref := List.take_left
      dsimp only
      generalize hEvn : (pref ++ [ev])[pref.length]'(by simp) = evn
      rw [hgetn] at hEvn; subst hEvn; rw [htaken]
      refine ⟨hostFrameBetween_serialEvent (endState pref) c delta,
        owner, σ.log, labels, [], args, out, rfl, ?_, hret⟩
      have h1 : projectLeaveReturns labels = [] := projectLeaveReturns_nonABI hlabelsNoAbi
      have h2 : projectLeaveReturns (σ.log ++ l_enter :: labels) = projectLeaveReturns σ.log := by
        unfold projectLeaveReturns at h1 ⊢
        rw [List.filterMap_append, List.filterMap_cons]
        change (σ.log.filterMap _) ++ (labels.filterMap _) = _
        rw [h1, List.append_nil]
      change (projectLeaveReturns (σ.log ++ l_enter :: labels)).length = pref.length
      rw [h2, ← hs.serial.1.2.1, List.length_map]
  have hSerialLog : SerialLog σ'.log := by
    intro pre l hpref c' args' hobs
    rcases hSplitPref pre l hpref with h1 | ⟨rfl, rfl⟩ | ⟨hlmem, _, _⟩ | ⟨_, rfl⟩
    · exact hs.serial.2 pre l h1 c' args' hobs
    · exact hs.openEmpty
    · have := hlabelsNoAbi l hlmem; simp [Label.isABI, hobs] at this
    · cases hobs
  -- 11. Assemble CallerSerial
  have hEndPost : endState (pref ++ [ev]) = post := by
    simp [endState, ev, serialEvent]
  have hLivePost := sessionLeaveState_live (owner := owner) hargs hleave
    (fun l hl => ⟨hlabelsNoAbi l hl, hlabelsNoDrop l hl⟩) hs.liveInputs hs.liveTokens
  have hTickets : ∀ l ∈ σ'.log, l.activation.ticket.serial < σ'.now.nextTicket := by
    intro l hl
    rcases List.mem_append.mp hl with hlog | hsuf
    · have hlt := hs.ticketsBelow l hlog
      change l.activation.ticket.serial < j0 + 1 + q.length
      omega
    · rcases List.mem_cons.mp hsuf with rfl | hsuf
      · change j0 < j0 + 1 + q.length; omega
      · rcases List.mem_append.mp hsuf with hlab | hlv
        · rw [hlabelsAct l hlab]; change j0 < j0 + 1 + q.length; omega
        · simp only [List.mem_singleton] at hlv; subst hlv
          change j0 < j0 + 1 + q.length; omega
  refine ⟨σ', ⟨⟨hExecConc, hSerialLog⟩, hs.lane₀, hs.tls₀, hs.tls₀Init, hs.cellsEq, hs.lane₀Reg,
    hOpenPubFinal, hOpenCallsFinal, hEndPost.symm, hTickets,
    fun i hi => hLivePost.1 i (hEndPost ▸ hi),
    fun t ht => hLivePost.2 t (hEndPost ▸ ht),
    hNoUnw, hs.siteCode, hs.threadCode, hs.lane₀Idle⟩, fun _ h => h⟩

/-! ### Concrete step evaluations for the two `NonVacuous` witness runs -/

/-- Predicate asserting `threads : NonZeroUsize` has numeric value `1`. -/
def IsOneThread (threads : NonZeroUsize) : Prop :=
  core.num.nonzero.NonZero.get
    Usize.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroUsizeInner threads = Result.ok 1#usize

/-- Extracted `Str` for `"D"`. -/
theorem strD_fits : ("D" : String).toUTF8.size ≤ Usize.max := by
  have : ("D" : String).toUTF8.size = 1 := by decide
  rw [this]; scalar_tac

def strD : Str :=
  stringToStr "D" strD_fits

/-- Convenience abbreviation: `sessionEntryCode c args` evaluates on `q` to `(ret, out)` with
`QuietCursorOK h tls q`. Uniform across both `Body.lift` (`q = []`) and generated cores. -/
def QuietEntryEval {p : Nat} (h : WorkerHeap p) (tls : ThreadLocal p) (c : Call)
    (args : SessionArgs c) (ret : CallReturn c) (out : SessionWriteback c args ret) : Prop :=
  ∃ q : Cursor Generated.signature,
    let entry := sessionEntryCode c args
    entry.body.eval entry.body.entry q = Result.ok (entry.pack ⟨ret, out⟩, []) ∧
    QuietCursorOK h tls q

/-- `strName` resolves its receiver and its text's length bound. -/
theorem sessionArgsAt_strName {st : HostState} {i : InputId} {pfx : U32} {str : String} {x : parse.Input}
    (h : st.inputs i = some x) (hs : str.toUTF8.size ≤ Usize.max) :
    sessionArgsAt st (.strName i pfx str) = some ⟨x, hs⟩ := by
  dsimp only [sessionArgsAt]
  rw [h]
  exact dif_pos hs

/-- An evaluation whose cursor is quiet stays quiet under any implication between quiet-cursor conditions. -/
theorem QuietEntryEval.mono {p p' : Nat} {h : WorkerHeap p} {tls : ThreadLocal p} {h' : WorkerHeap p'}
    {tls' : ThreadLocal p'} {c : Call} {args : SessionArgs c} {ret : CallReturn c} {out : SessionWriteback c args ret}
    (f : ∀ q, QuietCursorOK h tls q → QuietCursorOK h' tls' q) (e : QuietEntryEval h tls c args ret out) :
    QuietEntryEval h' tls' c args ret out := by
  obtain ⟨q, he, hq⟩ := e
  exact ⟨q, he, f q hq⟩

/-- Shared concrete state invariants carried across every step of the two `NonVacuous` witness
runs (unpacked single-thread unpoisoned input with idle views and no open clique), eliminating
re-inversion of prior steps for the prover. -/
def WitnessCore (inp : parse.Input) : Prop :=
  inp.transaction_failed = false ∧
  inp.root = false ∧
  inp.clique = none ∧
  inp.views.current = none ∧
  inp.t.u.levels.base.flat = none ∧
  inp.t.scope.packed.base.flat = none ∧
  inp.env.names.base.flat = none ∧
  inp.env.name_keys.base.flat = none ∧
  inp.env.decls.flat = none ∧
  IsOneThread inp.threads

/-- Step 1 (`newInput 1`): evaluates `sessionEntryCode (.newInput threads)` on a `QuietCursorOK`
cursor, establishing `WitnessCore inp₀`, empty `jobs`, empty `decls`, root name `0`, and level `0`. -/
theorem step_newInput {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    {p : Nat} {tls₀ : ThreadLocal p} {h : WorkerHeap p} :
    ∃ (threads : NonZeroUsize) (inp₀ : parse.Input),
      IsOneThread threads ∧
      QuietEntryEval h tls₀ (.newInput threads) () 0 inp₀ ∧
      WitnessCore inp₀ ∧
      inp₀.jobs.val = [] ∧
      parse.Input.name_key inp₀ 0#u32 = Result.ok .Root ∧
      parse.Input.get_level inp₀ 0#u32 = Result.ok .Zero ∧
      (∀ n, ∃ err, parse.Input.get_decl inp₀ n = Result.ok (.Err err)) := by
  sorry

/-- Reachability after `newInput(1)`. -/
def ReachedNewInput {p : Nat} (h : WorkerHeap p) (tls₀ : ThreadLocal p) (inp₀ : parse.Input) : Prop :=
  ∃ threads, IsOneThread threads ∧ QuietEntryEval h tls₀ (.newInput threads) () 0 inp₀

/-- Reachability after `newInput(1) → strName "D"`. -/
def ReachedStrNameD {p : Nat} (h : WorkerHeap p) (tls₀ : ThreadLocal p)
    (inp₁ : parse.Input) (nD : U32) : Prop :=
  ∃ threads inp₀,
    IsOneThread threads ∧
    QuietEntryEval h tls₀ (.newInput threads) () 0 inp₀ ∧
    QuietEntryEval h tls₀ (.strName 0 0#u32 "D") ⟨inp₀, strD_fits⟩ nD inp₁

/-- Reachability before `node (Sort 0)`: either directly after `strName "D"` (bad run) or after
`level (Succ 0)` (good run). -/
def ReachedPreNodeProp {p : Nat} (h : WorkerHeap p) (tls₀ : ThreadLocal p) (inp : parse.Input) : Prop :=
  (∃ nD, ReachedStrNameD h tls₀ inp nD) ∨
  (∃ nD inp₁ l1, ReachedStrNameD h tls₀ inp₁ nD ∧
    QuietEntryEval h tls₀ (.level 0 (.Succ 0#u32)) inp₁ l1 inp)

/-- Reachability after `newInput(1) → strName "D" → level (Succ 0) → node (Sort 0)`. -/
def ReachedPreNodeType {p : Nat} (h : WorkerHeap p) (tls₀ : ThreadLocal p)
    (inp₃ : parse.Input) (nD l1 eProp : U32) : Prop :=
  ∃ inp₁ inp₂,
    ReachedStrNameD h tls₀ inp₁ nD ∧
    QuietEntryEval h tls₀ (.level 0 (.Succ 0#u32)) inp₁ l1 inp₂ ∧
    QuietEntryEval h tls₀ (.node 0 (.«Sort» 0#u32)) inp₂ eProp inp₃

/-- Step 2 (`strName 0 "D"`): evaluates `sessionEntryCode (.strName 0 0#u32 "D")` on a
`QuietCursorOK` cursor from a `newInput(1)`-reached `WitnessCore inp₀`, returning fresh `nD`
(`name_key nD = .Str 0 "D"`). -/
theorem step_strName_D {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    {p : Nat} {tls₀ : ThreadLocal p} {h : WorkerHeap p}
    {inp₀ : parse.Input}
    (hreach : ReachedNewInput h tls₀ inp₀)
    (hcore : WitnessCore inp₀) (hjobs : inp₀.jobs.val = [])
    (hroot : parse.Input.name_key inp₀ 0#u32 = Result.ok .Root)
    (hzero : parse.Input.get_level inp₀ 0#u32 = Result.ok .Zero)
    (hdecls : ∀ n, ∃ err, parse.Input.get_decl inp₀ n = Result.ok (.Err err)) :
    ∃ (nD : U32) (inp₁ : parse.Input),
      QuietEntryEval h tls₀ (.strName 0 0#u32 "D")
        ⟨inp₀, strD_fits⟩
        nD inp₁ ∧
      WitnessCore inp₁ ∧
      inp₁.jobs.val = [] ∧
      nD ≠ 0#u32 ∧
      parse.Input.name_key inp₁ nD = Result.ok (.Str 0#u32 strD) ∧
      parse.Input.get_level inp₁ 0#u32 = Result.ok .Zero ∧
      (∀ n, ∃ err, parse.Input.get_decl inp₁ n = Result.ok (.Err err)) := by
  sorry

/-- Step 3 (`level (.Succ 0#u32)`): interns `l1 = Succ 0` on a `strName "D"`-reached `inp₁` via
`sessionEntryCode` with a `QuietCursorOK` cursor, preserving `env`, `jobs`, `nD`, level `0`, and
every name key and declaration read. -/
theorem step_level_one {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    {p : Nat} {tls₀ : ThreadLocal p} {h : WorkerHeap p}
    {inp₁ : parse.Input} {nD : U32}
    (hreach : ReachedStrNameD h tls₀ inp₁ nD)
    (hcore : WitnessCore inp₁) (hjobs : inp₁.jobs.val = [])
    (hname : parse.Input.name_key inp₁ nD = Result.ok (.Str 0#u32 strD))
    (hzero : parse.Input.get_level inp₁ 0#u32 = Result.ok .Zero)
    (hdecls : ∀ n, ∃ err, parse.Input.get_decl inp₁ n = Result.ok (.Err err)) :
    ∃ (l1 : U32) (inp₂ : parse.Input),
      QuietEntryEval h tls₀ (.level 0 (.Succ 0#u32)) inp₁ l1 inp₂ ∧
      WitnessCore inp₂ ∧
      inp₂.env = inp₁.env ∧
      inp₂.jobs.val = [] ∧
      parse.Input.get_level inp₂ 0#u32 = Result.ok .Zero ∧
      parse.Input.get_level inp₂ l1 = Result.ok (.Succ 0#u32) ∧
      (∀ n, parse.Input.name_key inp₂ n = parse.Input.name_key inp₁ n) ∧
      (∀ n, parse.Input.get_decl inp₂ n = parse.Input.get_decl inp₁ n) := by
  sorry

/-- Step 4 (`node (.Sort 0#u32)`): constructs `eProp = Sort 0` on a `QuietCursorOK` cursor
from a reached pre-node state (shared by both the good run after `step_level_one` and the bad run
after `step_strName_D`), preserving `env`, `jobs`, and all existing levels. -/
theorem step_node_prop {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    {p : Nat} {tls₀ : ThreadLocal p} {h : WorkerHeap p} {inp : parse.Input}
    (hreach : ReachedPreNodeProp h tls₀ inp)
    (hcore : WitnessCore inp) (hjobs : inp.jobs.val = [])
    (hzero : parse.Input.get_level inp 0#u32 = Result.ok .Zero) :
    ∃ (eProp : U32) (inp' : parse.Input),
      QuietEntryEval h tls₀ (.node 0 (.«Sort» 0#u32)) inp eProp inp' ∧
      WitnessCore inp' ∧
      inp'.env = inp.env ∧
      inp'.t.u = inp.t.u ∧
      inp'.jobs.val = [] ∧
      parse.Input.get_node inp' eProp = Result.ok (.«Sort» 0#u32) ∧
      (∀ n, parse.Input.name_key inp' n = parse.Input.name_key inp n) ∧
      (∀ n, parse.Input.get_decl inp' n = parse.Input.get_decl inp n) ∧
      (∀ l, parse.Input.get_level inp' l = parse.Input.get_level inp l) := by
  sorry

/-- Step 5 (`node (.Sort l1)`): constructs `eType = Sort l1` on a `QuietCursorOK` cursor from a
reached pre-`Sort l1` state (for the good run), preserving `env`, `t.u`, `jobs`, and `eProp`. -/
theorem step_node_type {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    {p : Nat} {tls₀ : ThreadLocal p} {h : WorkerHeap p}
    {inp₃ : parse.Input} {nD l1 eProp : U32}
    (hreach : ReachedPreNodeType h tls₀ inp₃ nD l1 eProp)
    (hcore : WitnessCore inp₃) (hjobs : inp₃.jobs.val = [])
    (hl1 : parse.Input.get_level inp₃ l1 = Result.ok (.Succ 0#u32))
    (hprop : parse.Input.get_node inp₃ eProp = Result.ok (.«Sort» 0#u32)) :
    ∃ (eType : U32) (inp₄ : parse.Input),
      QuietEntryEval h tls₀ (.node 0 (.«Sort» l1)) inp₃ eType inp₄ ∧
      WitnessCore inp₄ ∧
      inp₄.env = inp₃.env ∧
      inp₄.t.u = inp₃.t.u ∧
      inp₄.jobs.val = [] ∧
      parse.Input.get_node inp₄ eProp = Result.ok (.«Sort» 0#u32) ∧
      parse.Input.get_node inp₄ eType = Result.ok (.«Sort» l1) ∧
      (∀ n, parse.Input.name_key inp₄ n = parse.Input.name_key inp₃ n) ∧
      (∀ n, parse.Input.get_decl inp₄ n = parse.Input.get_decl inp₃ n) ∧
      (∀ l, parse.Input.get_level inp₄ l = parse.Input.get_level inp₃ l) := by
  sorry

/-- Concrete reachability chain for the good run up to `declare` (`newInput(1) → strName "D" →
level (Succ 0) → node (Sort 0) → node (Sort l1)`), pinning all internal memos, stores, verdicts,
and spelling state to the actual fresh `Input::new(1)` trajectory. -/
def ReachedGoodPreDeclare {p : Nat} (h : WorkerHeap p) (tls₀ : ThreadLocal p)
    (inp : parse.Input) (nD l1 eProp eType : U32) : Prop :=
  ∃ threads inp₀ inp₁ inp₂ inp₃,
    IsOneThread threads ∧
    QuietEntryEval h tls₀ (.newInput threads) () 0 inp₀ ∧
    QuietEntryEval h tls₀ (.strName 0 0#u32 "D")
      ⟨inp₀, strD_fits⟩
      nD inp₁ ∧
    QuietEntryEval h tls₀ (.level 0 (.Succ 0#u32)) inp₁ l1 inp₂ ∧
    QuietEntryEval h tls₀ (.node 0 (.«Sort» 0#u32)) inp₂ eProp inp₃ ∧
    QuietEntryEval h tls₀ (.node 0 (.«Sort» l1)) inp₃ eType inp

/-- Concrete reachability chain for the bad run up to `declare` (`newInput(1) → strName "D" →
node (Sort 0)`), pinning all internal memos, stores, verdicts, and spelling state to the actual
fresh `Input::new(1)` trajectory. -/
def ReachedBadPreDeclare {p : Nat} (h : WorkerHeap p) (tls₀ : ThreadLocal p)
    (inp : parse.Input) (nD eProp : U32) : Prop :=
  ∃ threads inp₀ inp₁,
    IsOneThread threads ∧
    QuietEntryEval h tls₀ (.newInput threads) () 0 inp₀ ∧
    QuietEntryEval h tls₀ (.strName 0 0#u32 "D")
      ⟨inp₀, strD_fits⟩
      nD inp₁ ∧
    QuietEntryEval h tls₀ (.node 0 (.«Sort» 0#u32)) inp₁ eProp inp

/-- Step 6 (`declare` of `def D : ty := Prop`): accepts the deferred definition onto `inp'.jobs`
with `.Ok ()` on a `QuietCursorOK` cursor (with initial unlimited `tls₀.limits`), starting from a
state reached by either the good or bad witness chain and recording the concrete single `parse.Job`
(including `kind = .Definition eProp .Abbrev`, `unsafe_ = false`, `partial = false`, non-live
context, and initial unlimited limits). -/
theorem step_declare_def {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    {p : Nat} {tls₀ : ThreadLocal p} {h : WorkerHeap p}
    {inp : parse.Input} {nD ty eProp u : U32}
    (htls : tls₀.limits = ScopedLimits.initial p)
    (hreach : (u ≠ 0#u32 ∧ ReachedGoodPreDeclare h tls₀ inp nD u eProp ty) ∨
      (u = 0#u32 ∧ ty = eProp ∧ ReachedBadPreDeclare h tls₀ inp nD eProp))
    (hcore : WitnessCore inp) (hjobs : inp.jobs.val = [])
    (hne : nD ≠ 0#u32)
    (hname : parse.Input.name_key inp nD = Result.ok (.Str 0#u32 strD))
    (hdecls : ∀ n, ∃ err, parse.Input.get_decl inp n = Result.ok (.Err err))
    (hzero : parse.Input.get_level inp 0#u32 = Result.ok .Zero)
    (hu : u = 0#u32 ∨ parse.Input.get_level inp u = Result.ok (.Succ 0#u32))
    (hprop : parse.Input.get_node inp eProp = Result.ok (.«Sort» 0#u32))
    (hty : parse.Input.get_node inp ty = Result.ok (.«Sort» u)) :
    let sig : declaration.Signature := ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), ty⟩
    let d : declaration.Declaration := .Definition sig eProp .Abbrev .Safe
    ∃ (inp' : parse.Input) (job : parse.Job),
      QuietEntryEval h tls₀ (.declare 0 d) inp (.Ok ()) inp' ∧
      WitnessCore inp' ∧
      inp'.jobs.val = [job] ∧
      job.decl.«name» = nD ∧
      job.decl.params.val = [] ∧
      job.decl.ty = ty ∧
      job.decl.kind = .Definition eProp .Abbrev ∧
      job.decl.unsafe_ = false ∧
      job.decl.«partial» = false ∧
      job.value = some eProp ∧
      job.theorem = false ∧
      job.context ≠ synthetic.Context.LIVE ∧
      (job.limits.heartbeats = core.num.U64.MAX ∧ job.limits.max_rec_depth = 0#u32) ∧
      parse.Input.get_level inp' 0#u32 = Result.ok .Zero ∧
      (u = 0#u32 ∨ parse.Input.get_level inp' u = Result.ok (.Succ 0#u32)) ∧
      parse.Input.get_node inp' eProp = Result.ok (.«Sort» 0#u32) ∧
      parse.Input.get_node inp' ty = Result.ok (.«Sort» u) ∧
      MapDeltaMatches inp.env.decls inp'.env.decls (List.cons (nD, job.decl) List.nil) List.nil ∧
      CanonicalDeltaOrder (arenaCell inp.env.name_keys) (arenaCell inp'.env.name_keys) d
        (List.cons (nD, job.decl) List.nil) := by
  sorry

/-- A quiet call evaluated by its entry code on the caller lane extends a caller serial runtime by its serial event,
keeping every quiet cursor quiet. -/
theorem callerSerial_snoc_entry {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    (hs : CallerSerial b pref σ) {c : Call} {args : SessionArgs c} {ret : CallReturn c}
    {out : SessionWriteback c args ret} {post : HostState}
    {delta : List (U32 × Kernel.env.Decl)}
    (hargs : sessionArgsAt (endState pref) c = some args)
    (hleave : sessionLeaveState (endState pref) c args ret out = some post)
    (hret : RetainedFrame (serialEvent (endState pref) c ret post delta)
      (sessionArmWitness c args ret out))
    (heval : QuietEntryEval σ.now.cells.heap hs.tls₀ c args ret out) :
    ∃ (σ' : ConcurrentRuntime) (hs' : CallerSerial b (pref ++ [serialEvent (endState pref) c ret post delta]) σ'),
      ∀ q, QuietCursorOK σ.now.cells.heap hs.tls₀ q → QuietCursorOK σ'.now.cells.heap hs'.tls₀ q := by
  obtain ⟨q, hqEval, hqCur⟩ := heval
  have hbody : BodyEq (serialEvent (endState pref) c ret post delta)
      (sessionArmWitness c args ret out) q :=
    (sessionEntry_eval_iff (serialEvent (endState pref) c ret post delta) args out q List.nil).mp hqEval
  exact callerSerial_snoc_quiet hs hret hargs hleave hbody hqCur

/-- Step 7a (`flush` on `def D : Type := Prop`): from the good run's reached state the flush returns `.Ok ()`, its
worker checking `Prop : Type` cleanly, and extends the caller serial runtime by its event. Its replay runs the caller's `sessionEntryCode (.flush 0)` and one checking thread together. The flush creates the task
and result channels; `spawn` starts the thread on the next lane the process allocates, which is not the caller's
(`HeapAtStart` keeps every present lane below the lane counter), and records `start`; the thread enters exactly that
closure (`enterThread start`, running `threadEntryCode start`), receives the task the flush sent on the task channel,
runs `Work::run` on it, its `catch_worker` call evaluating quietly, and sends the outcome on the result channel, which
the flush's `recv` returns with the send's position as its predecessor. The thread then waits for another task and
stays open at the end of the prefix. -/
theorem step_flush_good {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    {pref : RustPrefix} {σ : ConcurrentRuntime} (hs : CallerSerial b pref σ)
    {p : Nat} {tls₀ : ThreadLocal p} {h : WorkerHeap p}
    {inp₄ inp₅ : parse.Input} {job : parse.Job} {nD l1 eProp eType : U32}
    (hargs : sessionArgsAt (endState pref) (.flush 0) = some inp₅)
    (htls : tls₀.limits = ScopedLimits.initial p)
    (hreach : ReachedGoodPreDeclare h tls₀ inp₄ nD l1 eProp eType)
    (hdecl : QuietEntryEval h tls₀
      (.declare 0 (.Definition ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), eType⟩ eProp .Abbrev .Safe))
      inp₄ (.Ok ()) inp₅)
    (hcore : WitnessCore inp₅)
    (hjobs : inp₅.jobs.val = [job])
    (hjob : job.decl.«name» = nD ∧ job.decl.params.val = [] ∧
      job.decl.ty = eType ∧ job.decl.kind = .Definition eProp .Abbrev ∧
      job.decl.unsafe_ = false ∧ job.decl.«partial» = false ∧
      job.value = some eProp ∧ job.theorem = false ∧
      job.context ≠ synthetic.Context.LIVE ∧
      (job.limits.heartbeats = core.num.U64.MAX ∧ job.limits.max_rec_depth = 0#u32))
    (hzero : parse.Input.get_level inp₅ 0#u32 = Result.ok .Zero)
    (hl1 : parse.Input.get_level inp₅ l1 = Result.ok (.Succ 0#u32))
    (hprop : parse.Input.get_node inp₅ eProp = Result.ok (.«Sort» 0#u32))
    (htype : parse.Input.get_node inp₅ eType = Result.ok (.«Sort» l1)) :
    ∃ (inp₆ : parse.Input) (post : HostState),
      sessionLeaveState (endState pref) (.flush 0) inp₅ (.Ok ()) inp₆ = some post ∧
      ExecPinnedConcurrent b (pref ++ [serialEvent (endState pref) (.flush 0) (.Ok ()) post]) := by
  sorry

/-- Step 7b (`flush` on `def D : Prop := Prop`): from the bad run's reached state the flush returns `.Err err`, its
worker rejecting `Prop : Prop` with a normal failure outcome, and extends the caller serial runtime by its event.
Its replay runs the caller's `sessionEntryCode (.flush 0)` and one checking thread together. The flush creates the task
and result channels; `spawn` starts the thread on the next lane the process allocates, which is not the caller's
(`HeapAtStart` keeps every present lane below the lane counter), and records `start`; the thread enters exactly that
closure (`enterThread start`, running `threadEntryCode start`), receives the task the flush sent on the task channel,
runs `Work::run` on it, its `catch_worker` call evaluating quietly, and sends the outcome on the result channel, which
the flush's `recv` returns with the send's position as its predecessor. The thread then waits for another task and
stays open at the end of the prefix. -/
theorem step_flush_bad {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    {pref : RustPrefix} {σ : ConcurrentRuntime} (hs : CallerSerial b pref σ)
    {p : Nat} {tls₀ : ThreadLocal p} {h : WorkerHeap p}
    {inp₂ inp₃ : parse.Input} {job : parse.Job} {nD eProp : U32}
    (hargs : sessionArgsAt (endState pref) (.flush 0) = some inp₃)
    (htls : tls₀.limits = ScopedLimits.initial p)
    (hreach : ReachedBadPreDeclare h tls₀ inp₂ nD eProp)
    (hdecl : QuietEntryEval h tls₀
      (.declare 0 (.Definition ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), eProp⟩ eProp .Abbrev .Safe))
      inp₂ (.Ok ()) inp₃)
    (hcore : WitnessCore inp₃)
    (hjobs : inp₃.jobs.val = [job])
    (hjob : job.decl.«name» = nD ∧ job.decl.params.val = [] ∧
      job.decl.ty = eProp ∧ job.decl.kind = .Definition eProp .Abbrev ∧
      job.decl.unsafe_ = false ∧ job.decl.«partial» = false ∧
      job.value = some eProp ∧ job.theorem = false ∧
      job.context ≠ synthetic.Context.LIVE ∧
      (job.limits.heartbeats = core.num.U64.MAX ∧ job.limits.max_rec_depth = 0#u32))
    (hzero : parse.Input.get_level inp₃ 0#u32 = Result.ok .Zero)
    (hprop : parse.Input.get_node inp₃ eProp = Result.ok (.«Sort» 0#u32)) :
    ∃ (err : KernelError) (inp₄ : parse.Input) (post : HostState),
      sessionLeaveState (endState pref) (.flush 0) inp₃ (.Err err) inp₄ = some post ∧
      ExecPinnedConcurrent b (pref ++ [serialEvent (endState pref) (.flush 0) (.Err err) post]) := by
  sorry

private theorem frameUpdateInput_setKey (st : HostState) (iid : InputId) (inp' : parse.Input) :
    FrameUpdateInput st { st with inputs := setKey st.inputs iid (some inp') } iid inp' :=
  ⟨fun j => by simp [setKey], rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Assembling `NonVacuous (Runs b)` -/

/-- Left conjunct of `NonVacuous (Runs b)` (7-call accepting run `D : Type := Prop`), assembled via
`callerSerial_nil`, six `callerSerial_snoc_entry` steps, and the flush step `step_flush_good`. -/
theorem non_vacuous_good {b : BuildIdentity} (host : ExtractionAndHostPremises b) :
    ∃ (threads : NonZeroUsize) (iid : InputId) (nD l1 eProp eType : U32),
      let sig : Kernel.declaration.Signature :=
        ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), eType⟩
      let d : Kernel.declaration.Declaration := .Definition sig eProp .Abbrev .Safe
      Runs b ([
        ⟨.newInput threads, iid⟩,
        ⟨.strName iid 0#u32 "D", nD⟩,
        ⟨.level iid (.Succ 0#u32), l1⟩,
        ⟨.node iid (.«Sort» 0#u32), eProp⟩,
        ⟨.node iid (.«Sort» l1), eType⟩,
        ⟨.declare iid d, .Ok ()⟩,
        ⟨.flush iid, .Ok ()⟩
      ]) := by
  obtain ⟨σ₀, ⟨hs₀⟩⟩ := callerSerial_nil host.kernelImage
  obtain ⟨threads, inp₀, hthr, e₀, c₀, j₀, r₀, z₀, d₀⟩ :=
    step_newInput host (h := σ₀.now.cells.heap) (tls₀ := hs₀.tls₀)
  have hr₀ : ReachedNewInput σ₀.now.cells.heap hs₀.tls₀ inp₀ := ⟨threads, hthr, e₀⟩
  obtain ⟨nD, inp₁, e₁, c₁, j₁, hnD, n₁, z₁, d₁⟩ :=
    step_strName_D host (h := σ₀.now.cells.heap) (tls₀ := hs₀.tls₀) hr₀ c₀ j₀ r₀ z₀ d₀
  have hr₁ : ReachedStrNameD σ₀.now.cells.heap hs₀.tls₀ inp₁ nD := ⟨threads, inp₀, hthr, e₀, e₁⟩
  obtain ⟨l1, inp₂, e₂, c₂, -, j₂, z₂, l₂, nk₂, gd₂⟩ :=
    step_level_one host (h := σ₀.now.cells.heap) (tls₀ := hs₀.tls₀) hr₁ c₁ j₁ n₁ z₁ d₁
  have hr₂ : ReachedPreNodeProp σ₀.now.cells.heap hs₀.tls₀ inp₂ := .inr ⟨nD, inp₁, l1, hr₁, e₂⟩
  obtain ⟨eProp, inp₃, e₃, c₃, -, -, j₃, p₃, nk₃, gd₃, gl₃⟩ :=
    step_node_prop host (h := σ₀.now.cells.heap) (tls₀ := hs₀.tls₀) hr₂ c₂ j₂ z₂
  have hr₃ : ReachedPreNodeType σ₀.now.cells.heap hs₀.tls₀ inp₃ nD l1 eProp := ⟨inp₁, inp₂, hr₁, e₂, e₃⟩
  obtain ⟨eType, inp₄, e₄, c₄, -, -, j₄, p₄, t₄, nk₄, gd₄, gl₄⟩ :=
    step_node_type host (h := σ₀.now.cells.heap) (tls₀ := hs₀.tls₀) hr₃ c₃ j₃ (by rw [gl₃]; exact l₂) p₃
  have hl1 : l1 ≠ 0#u32 := by
    rintro rfl
    have := Result.ok_injective (z₂.symm.trans l₂)
    cases this
  have reach : ReachedGoodPreDeclare σ₀.now.cells.heap hs₀.tls₀ inp₄ nD l1 eProp eType :=
    ⟨threads, inp₀, inp₁, inp₂, inp₃, hthr, e₀, e₁, e₂, e₃, e₄⟩
  obtain ⟨inp₅, job, e₅, c₅, j₅, jn, jp, jt, jk, ju, jpa, jv, jth, jc, jl, z₅, u₅, p₅, t₅, hdelta, hcanon⟩ :=
    step_declare_def host hs₀.tls₀Init (.inl ⟨hl1, reach⟩) c₄ j₄ hnD
      (by rw [nk₄, nk₃, nk₂]; exact n₁) (fun n => by rw [gd₄, gd₃, gd₂]; exact d₁ n)
      (by rw [gl₄, gl₃]; exact z₂) (.inr (by rw [gl₄, gl₃]; exact l₂)) p₄ t₄
  obtain ⟨σ₁, hs₁, f₁⟩ := callerSerial_snoc_entry hs₀ (c := .newInput threads) (args := ()) (ret := 0)
    (out := inp₀) (delta := []) rfl rfl
    ⟨rfl, fun j => by by_cases hj : j = 0 <;> (simp [endState, HostState.empty, setKey, sessionArmWitness, hj]; try rfl), rfl, rfl, rfl, rfl, rfl, rfl⟩ e₀
  obtain ⟨σ₂, hs₂, f₂⟩ := callerSerial_snoc_entry hs₁ (c := .strName 0 0#u32 "D") (args := ⟨inp₀, strD_fits⟩)
    (ret := nD) (out := inp₁) (delta := []) (sessionArgsAt_strName rfl strD_fits) rfl
    ⟨rfl, frameUpdateInput_setKey _ 0 inp₁⟩ (e₁.mono f₁)
  obtain ⟨σ₃, hs₃, f₃⟩ := callerSerial_snoc_entry hs₂ (c := .level 0 (.Succ 0#u32)) (args := inp₁) (ret := l1)
    (out := inp₂) (delta := []) rfl rfl ⟨rfl, frameUpdateInput_setKey _ 0 inp₂⟩
    (e₂.mono fun q h => f₂ q (f₁ q h))
  obtain ⟨σ₄, hs₄, f₄⟩ := callerSerial_snoc_entry hs₃ (c := .node 0 (.«Sort» 0#u32)) (args := inp₂)
    (ret := eProp) (out := inp₃) (delta := []) rfl rfl ⟨rfl, frameUpdateInput_setKey _ 0 inp₃⟩
    (e₃.mono fun q h => f₃ q (f₂ q (f₁ q h)))
  obtain ⟨σ₅, hs₅, f₅⟩ := callerSerial_snoc_entry hs₄ (c := .node 0 (.«Sort» l1)) (args := inp₃)
    (ret := eType) (out := inp₄) (delta := []) rfl rfl ⟨rfl, frameUpdateInput_setKey _ 0 inp₄⟩
    (e₄.mono fun q h => f₄ q (f₃ q (f₂ q (f₁ q h))))
  obtain ⟨σ₆, hs₆, f₆⟩ := callerSerial_snoc_entry hs₅
    (c := .declare 0 (.Definition ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), eType⟩ eProp .Abbrev .Safe))
    (args := inp₄) (ret := .Ok ()) (out := inp₅) (delta := [(nD, job.decl)]) rfl rfl
    ⟨rfl, hdelta, hcanon, frameUpdateInput_setKey _ 0 inp₅⟩
    (e₅.mono fun q h => f₅ q (f₄ q (f₃ q (f₂ q (f₁ q h)))))
  obtain ⟨inp₆, post, -, hexec⟩ := step_flush_good host hs₆ rfl hs₀.tls₀Init reach e₅ c₅ j₅
    ⟨jn, jp, jt, jk, ju, jpa, jv, jth, jc, jl⟩ z₅ (u₅.resolve_left hl1) p₅ t₅
  exact ⟨threads, 0, nD, l1, eProp, eType, _, hexec, by simp [serialEvent]⟩

/-- Right conjunct of `NonVacuous (Runs b)` (5-call rejecting run `D : Prop := Prop`), assembled via
`callerSerial_nil`, four `callerSerial_snoc_entry` steps, and the flush step `step_flush_bad`. -/
theorem non_vacuous_bad {b : BuildIdentity} (host : ExtractionAndHostPremises b) :
    ∃ (threads : NonZeroUsize) (iid : InputId) (nD eProp : U32) (err : KernelError),
      let sig : Kernel.declaration.Signature :=
        ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), eProp⟩
      let d : Kernel.declaration.Declaration := .Definition sig eProp .Abbrev .Safe
      Runs b ([
        ⟨.newInput threads, iid⟩,
        ⟨.strName iid 0#u32 "D", nD⟩,
        ⟨.node iid (.«Sort» 0#u32), eProp⟩,
        ⟨.declare iid d, .Ok ()⟩,
        ⟨.flush iid, .Err err⟩
      ]) := by
  obtain ⟨σ₀, ⟨hs₀⟩⟩ := callerSerial_nil host.kernelImage
  obtain ⟨threads, inp₀, hthr, e₀, c₀, j₀, r₀, z₀, d₀⟩ :=
    step_newInput host (h := σ₀.now.cells.heap) (tls₀ := hs₀.tls₀)
  have hr₀ : ReachedNewInput σ₀.now.cells.heap hs₀.tls₀ inp₀ := ⟨threads, hthr, e₀⟩
  obtain ⟨nD, inp₁, e₁, c₁, j₁, hnD, n₁, z₁, d₁⟩ :=
    step_strName_D host (h := σ₀.now.cells.heap) (tls₀ := hs₀.tls₀) hr₀ c₀ j₀ r₀ z₀ d₀
  have hr₁ : ReachedPreNodeProp σ₀.now.cells.heap hs₀.tls₀ inp₁ := .inl ⟨nD, threads, inp₀, hthr, e₀, e₁⟩
  obtain ⟨eProp, inp₂, e₂, c₂, -, -, j₂, p₂, nk₂, gd₂, gl₂⟩ :=
    step_node_prop host (h := σ₀.now.cells.heap) (tls₀ := hs₀.tls₀) hr₁ c₁ j₁ z₁
  have reach : ReachedBadPreDeclare σ₀.now.cells.heap hs₀.tls₀ inp₂ nD eProp :=
    ⟨threads, inp₀, inp₁, hthr, e₀, e₁, e₂⟩
  obtain ⟨inp₃, job, e₃, c₃, j₃, jn, jp, jt, jk, ju, jpa, jv, jth, jc, jl, z₃, -, p₃, -, hdelta, hcanon⟩ :=
    step_declare_def host hs₀.tls₀Init (.inr ⟨rfl, rfl, reach⟩) c₂ j₂ hnD
      (by rw [nk₂]; exact n₁) (fun n => by rw [gd₂]; exact d₁ n)
      (by rw [gl₂]; exact z₁) (.inl rfl) p₂ p₂
  obtain ⟨σ₁, hs₁, f₁⟩ := callerSerial_snoc_entry hs₀ (c := .newInput threads) (args := ()) (ret := 0)
    (out := inp₀) (delta := []) rfl rfl
    ⟨rfl, fun j => by by_cases hj : j = 0 <;> (simp [endState, HostState.empty, setKey, sessionArmWitness, hj]; try rfl), rfl, rfl, rfl, rfl, rfl, rfl⟩ e₀
  obtain ⟨σ₂, hs₂, f₂⟩ := callerSerial_snoc_entry hs₁ (c := .strName 0 0#u32 "D") (args := ⟨inp₀, strD_fits⟩)
    (ret := nD) (out := inp₁) (delta := []) (sessionArgsAt_strName rfl strD_fits) rfl
    ⟨rfl, frameUpdateInput_setKey _ 0 inp₁⟩ (e₁.mono f₁)
  obtain ⟨σ₃, hs₃, f₃⟩ := callerSerial_snoc_entry hs₂ (c := .node 0 (.«Sort» 0#u32)) (args := inp₁)
    (ret := eProp) (out := inp₂) (delta := []) rfl rfl ⟨rfl, frameUpdateInput_setKey _ 0 inp₂⟩
    (e₂.mono fun q h => f₂ q (f₁ q h))
  obtain ⟨σ₄, hs₄, f₄⟩ := callerSerial_snoc_entry hs₃
    (c := .declare 0 (.Definition ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), eProp⟩ eProp .Abbrev .Safe))
    (args := inp₂) (ret := .Ok ()) (out := inp₃) (delta := [(nD, job.decl)]) rfl rfl
    ⟨rfl, hdelta, hcanon, frameUpdateInput_setKey _ 0 inp₃⟩
    (e₃.mono fun q h => f₃ q (f₂ q (f₁ q h)))
  obtain ⟨err, inp₄, post, -, hexec⟩ := step_flush_bad host hs₄ rfl hs₀.tls₀Init reach e₃ c₃ j₃
    ⟨jn, jp, jt, jk, ju, jpa, jv, jth, jc, jl⟩ z₃ p₃
  exact ⟨threads, 0, nD, eProp, err, _, hexec, by simp [serialEvent]⟩

/-- Full `NonVacuous (Runs b)` assembly directly from `(host : ExtractionAndHostPremises b)`. -/
theorem non_vacuous_of_host {b : BuildIdentity} (host : ExtractionAndHostPremises b) :
    NonVacuous (Runs b) :=
  ⟨non_vacuous_good host, non_vacuous_bad host⟩

open Metalean Metalean.Checker.Value in
/-- `NonVacuous (Runs b) ∧ ∀ tr, Runs b tr → SoundTranscript tr` unfolds to the right-hand side, which spells out
both definitions. -/
theorem kernel_sound_statement_refold (b : BuildIdentity) :
    (NonVacuous (Runs b) ∧ ∀ (tr : Transcript), Runs b tr → SoundTranscript tr) ↔
    (((∃ (threads : NonZeroUsize) (iid : InputId) (nD l1 eProp eType : U32),
    let sig : Kernel.declaration.Signature :=
      ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), eType⟩
    let d : Kernel.declaration.Declaration := .Definition sig eProp .Abbrev .Safe
    Runs b ([
      ⟨.newInput threads, iid⟩,
      ⟨.strName iid 0#u32 "D", nD⟩,
      ⟨.level iid (.Succ 0#u32), l1⟩,
      ⟨.node iid (.«Sort» 0#u32), eProp⟩,
      ⟨.node iid (.«Sort» l1), eType⟩,
      ⟨.declare iid d, .Ok ()⟩,
      ⟨.flush iid, .Ok ()⟩
    ])) ∧
  (∃ (threads : NonZeroUsize) (iid : InputId) (nD eProp : U32) (err : KernelError),
    let sig : Kernel.declaration.Signature :=
      ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), eProp⟩
    let d : Kernel.declaration.Declaration := .Definition sig eProp .Abbrev .Safe
    Runs b ([
      ⟨.newInput threads, iid⟩,
      ⟨.strName iid 0#u32 "D", nD⟩,
      ⟨.node iid (.«Sort» 0#u32), eProp⟩,
      ⟨.declare iid d, .Ok ()⟩,
      ⟨.flush iid, .Err err⟩
    ]))) ∧
    ∀ (tr : Transcript), Runs b tr →
      ∃ ms, Readable tr ms ∧
      ∃ (envAt : (i : Nat) → i ≤ tr.length → InputId → Σ ζ : Sigs, Σ E : Env ζ, Roles E),
        (∀ i (hi : i ≤ tr.length) iid,
          let E := (envAt i hi iid).2.1
          let ρ := (envAt i hi iid).2.2
          EnvWF E ∧
          Realizes E ρ (accepted (tr.take i) ms iid) ∧
          (∀ j ev, j < i → tr[j]? = some ev → ev.input = iid → ev.SinceLastRollback tr j i →
            InspectAnswerHolds E ρ (accepted (tr.take i) ms iid) (ms (j + 1) iid) ev) ∧
          (∀ ds', ds'.Sublist (accepted (tr.take i) ms iid) →
            DepClosed (accepted (tr.take i) ms iid) ds' → StandardAxioms ds' →
            ∃ (ζ' : Sigs) (E' : Env ζ') (ρ' : Roles E'),
              EnvWF E' ∧ Realizes E' ρ' ds' ∧ Consistent E')) ∧
        (∀ j (hj : j < tr.length) ev, tr[j]? = some ev →
          QueryAnswerHolds (envAt (j + 1) hj ev.input).2.1 (envAt (j + 1) hj ev.input).2.2
            (ms (j + 1) ev.input) ev) ∧
        (∀ i₀ i (hi₀ : i₀ ≤ tr.length) (hi : i ≤ tr.length) iid,
          i₀ ≤ i → NoRollbackBetween tr iid i₀ i →
          EnvExtends (envAt i₀ hi₀ iid).2.1 (envAt i₀ hi₀ iid).2.2
            (envAt i hi iid).2.1 (envAt i hi iid).2.2)) :=
  Iff.rfl

end Leap.Statement
