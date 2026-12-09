module

public import LeapRefinement.Statement.Theorem

/-!
# Concrete non-vacuity witness decomposition (`NonVacuous b`, `kernel-end-statement-leap.md` §1.4 item 0)

Decomposes both concrete witness runs of `NonVacuous b` — the 7-call accepting run
(`def D : Type := Prop`, `flush → Ok ()`) and the 5-call rejecting run (`def D : Prop := Prop`,
`flush → Err err`) — directly through `BoundaryReplay` over `Leap.Host.Occurrence` (`BodyEq` +
`RetainedFrame`) via `ExecToSerial` (`Host/Concurrent.lean`), with zero extra premises beyond
`(host : ExtractionAndHostPremises b)`.
-/

@[expose] public section

namespace Leap.Statement

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Host Leap.Host.Generated Leap.Host.Occurrence

/-! ### Serial single-lane replay helpers over `ExecToSerial` -/

/-- Whether a site's leaf return consumes a read of its own (`returnInputs` is nonempty). -/
def siteReadsOnReturn : Generated.Site → Bool
  | .declaring_parse_Input_install | .pass_check_check_declaration_loop => true
  | _ => false

/-- The code of every instruction-site leaf in a single-lane serial runtime: it finishes with `()`,
after one read for the sites whose return consumes one. -/
def singleLaneSiteCode (k : Generated.Site) (a : Generated.Arg k) :
    EntryCode (A := sessionABI) (.site k a) :=
  ⟨Unit, ⟨Bool, false, fun f =>
      if f then .done () else if siteReadsOnReturn k then .read k a (fun _ => true) else .done ()⟩,
    fun _ => ()⟩

theorem singleLaneSiteCode_finished (k : Generated.Site) (a : Generated.Arg k)
    (v : Generated.Reply k) (t : Nat) :
    FinishedFrom (singleLaneSiteCode k a).body (.running (singleLaneSiteCode k a).body.entry)
      (returnInputs ⟨k, a, v, t⟩) ((singleLaneSiteCode k a).pack v) := by
  cases k <;> first
    | exact ⟨false, .stop _, rfl⟩
    | exact ⟨true, .enter rfl (.leave rfl (.stop _)), rfl⟩

/-- A single-lane serial `ConcurrentRuntime` carries a distinguished caller lane `lane₀` with
registered thread-local limits `tls₀`, a trivial atomic execution assigning every log position to
`lane₀` with `.other`, empty `OpenPublic`, `now.public = endState pref`, every logged activation
ticket below `now.nextTicket`, `singleLaneSiteCode` at every instruction site, and an idle caller lane. -/
structure SingleLaneSerial (b : BuildIdentity) (pref : RustPrefix) (σ : ConcurrentRuntime) where
  serial : ExecToSerial b pref σ
  lane₀ : ResourceId σ.p .lane
  tls₀ : ThreadLocal σ.p
  atomTrivial : ∀ pos, σ.atom.event pos = some ⟨lane₀, [], .other⟩
  laneReg : σ.now.cells.heap.read ⟨.lane, lane₀, .threadLocal⟩ = some tls₀
  openEmpty : OpenPublic σ.log = []
  pubEq : σ.now.public = endState pref
  ticketsBelow : ∀ l ∈ σ.log, l.activation.ticket.serial < σ.now.nextTicket
  siteCode : ∀ k a, σ.code (.site k a) = singleLaneSiteCode k a
  laneIdle : σ.now.stack lane₀ = []

/-- Base single-lane serial runtime for the empty prefix `[]` (from `b.kernel = extractedImage`).
Proof idea: instantiate `p := 0`, `lane₀ := ⟨0⟩`, `tls₀` with default unlimited limits and
`.never` cancel location, `code (.abi c args) := sessionEntryCode c args`, and `code (.site k a)`
as the trivial leaf body returning on `returnInputs`; `replay := .nil`. -/
theorem singleLaneSerial_nil {b : BuildIdentity} (hb : b.kernel = extractedImage) :
    ∃ σ : ConcurrentRuntime, Nonempty (SingleLaneSerial b List.nil σ) := by
  let code : CodeTable sessionABI := fun e =>
    match e with
    | .abi c args => sessionEntryCode c args
    | .site k a => singleLaneSiteCode k a
    | .work _ => ⟨Unit, ⟨Unit, (), fun _ => .diverge⟩, fun _ => ()⟩
  let lane₀ : ResourceId 0 .lane := ⟨0⟩
  let tls₀ : ThreadLocal 0 := ⟨ScopedLimits.initial 0, [], none⟩
  let atom : AtomicExecution 0 :=
    { event := fun _ => some ⟨lane₀, [], .other⟩, initial := fun _ => none,
      source := fun _ => .initial, modificationBefore := fun _ _ _ => False }
  let heap : WorkerHeap 0 := Heap.empty.setEntry .lane lane₀ (some ⟨.threadLocal, tls₀⟩)
  let r : Resources code 0 :=
    { «public» := HostState.empty, cells := ⟨heap, DrawState.initial 0⟩,
      stack := fun _ => [], nextTicket := 0 }
  have hnil : ∀ {α : Type} (pre : List α) (l : α), ¬ (pre ++ [l] <+: []) := by
    intro α pre l h
    have := h.length_le
    simp at this
  let σ : ConcurrentRuntime :=
    { p := 0, code := code, atom := atom, base := r, now := r, log := [],
      replay := .nil _ _, initAct := rfl, initPub := rfl, initDraws := rfl, codeAbi := fun _ _ => rfl,
      disjoint := ⟨fun pre l h => absurd h (hnil pre l), fun pre l h => absurd h (hnil pre l)⟩,
      bracketed := ⟨fun pre l h => absurd h (hnil pre l), fun pre l h => absurd h (hnil pre l)⟩ }
  refine ⟨σ, ⟨⟨⟨hb, rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩,
      fun pre l h => absurd h (hnil pre l)⟩, lane₀, tls₀, fun _ => rfl, ?_, rfl, rfl,
      fun _ h => (nomatch h), fun _ _ => rfl, rfl⟩⟩
  simp [σ, r, heap, Heap.read, Heap.setEntry_here]
  rfl

/-- A cursor `q` is replayable on a single lane `(lane₀, tls₀)` when it contains no `.draw`
(checkpoint) site and every `.declaring` / `.pass` reply satisfies `heapEffect`'s guard. -/
def SingleLaneCursorOK {p : Nat} (h : WorkerHeap p) (tls₀ : ThreadLocal p)
    (q : Cursor Generated.signature) : Prop :=
  ∀ r ∈ q,
    match r with
    | ⟨.draw_parse_transaction_Input_checkpoint, _, _, _⟩ => False
    | ⟨.declaring_parse_Input_install, _, value, _⟩ => DeclaringReply tls₀ value
    | ⟨.pass_check_check_declaration_loop, captured, token, _⟩ =>
        captured.StartsAt token ∧ passLocation h token = some ()
    | _ => True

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
theorem BodyPrefix.retick {α : Type} {b : Body α} {s s' : CursorState b.Frame}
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
theorem BodyPrefix.split_enter {α : Type} {b : Body α} {s s'' : CursorState b.Frame} {t : Nat}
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
theorem BodyPrefix.split_leave {α : Type} {b : Body α} {g : b.Frame} {t : Nat}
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

/-- `R` with the stack of `lane`, the ticket counter and the public state replaced. -/
def laneAt {code : CodeTable sessionABI} {p : Nat} (R : Resources code p) (lane : ResourceId p .lane)
    (st : List (Saved code p)) (n : Nat) (pub : HostState) : Resources code p :=
  { R with «public» := pub, stack := Function.update R.stack lane st, nextTicket := n }

theorem laneAt_self {code : CodeTable sessionABI} {p : Nat} (R : Resources code p)
    (lane : ResourceId p .lane) : laneAt R lane (R.stack lane) R.nextTicket R.public = R := by
  unfold laneAt
  rw [Function.update_eq_self]

theorem activationStep_laneAt {code : CodeTable sessionABI} {p : Nat} {R : Resources code p}
    {lane : ResourceId p .lane} {l : Label sessionABI p} (hlane : l.activation.lane = lane)
    {st st' : List (Saved code p)} {n n' : Nat} {pub pub' : HostState}
    (h : BracketStep code l.activation n st l.bracket n' st') :
    ActivationStep (laneAt R lane st n pub).activations l (laneAt R lane st' n' pub').activations := by
  subst hlane
  refine ⟨by simpa only [Resources.activations, laneAt, Function.update_self] using h,
    fun lane' hne => ?_⟩
  simp only [Resources.activations, laneAt, Function.update_of_ne hne]

/-- Bracket labels on a lane with registered thread-local limits leave the heap unchanged. -/
theorem heapEffect_bracket {p : Nat} {h : WorkerHeap p} {tls : ThreadLocal p}
    {owner : Activation p} (hreg : h.read ⟨.lane, owner.lane, .threadLocal⟩ = some tls)
    {obs : Observation sessionABI p}
    (hobs : match obs with | .enterABI .. | .leaveABI .. | .beginSite .. => True | _ => False)
    (pos : Nat) :
    heapEffect h (⟨owner, obs⟩ : Label sessionABI p) pos = some (h, []) := by
  cases obs <;> simp_all [heapEffect] <;> rfl

/-- A replayable instruction return on a lane with registered thread-local limits leaves the heap
unchanged and is not a checkpoint draw. -/
theorem returnSite_quiet {p : Nat} {h : WorkerHeap p} {tls : ThreadLocal p} {owner : Activation p}
    (hreg : h.read ⟨.lane, owner.lane, .threadLocal⟩ = some tls)
    {k : Generated.Site} {a : Generated.Arg k} {v : Generated.Reply k} {t t' : Nat}
    (hok : SingleLaneCursorOK h tls ([⟨k, a, v, t⟩])) (pos : Nat) :
    heapEffect h (⟨owner, .returnSite ⟨k, a, v, t'⟩⟩ : Label sessionABI p) pos = some (h, []) ∧
      (⟨owner, .returnSite ⟨k, a, v, t'⟩⟩ : Label sessionABI p).drawEvent = none := by
  have hr := hok _ (List.mem_singleton_self _)
  cases k <;> simp_all [heapEffect, Label.drawEvent, Option.bind, guard]

/-- One label of a single-lane serial segment that leaves the cells unchanged. -/
theorem singleLane_step {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    (hs : SingleLaneSerial b pref σ) {hist : List (Label sessionABI σ.p)} {owner : Activation σ.p}
    (howner : owner.lane = hs.lane₀) {obs : Observation sessionABI σ.p}
    (hheap : heapEffect σ.now.cells.heap (⟨owner, obs⟩ : Label sessionABI σ.p) hist.length =
      some (σ.now.cells.heap, []))
    (hdraw : (⟨owner, obs⟩ : Label sessionABI σ.p).drawEvent = none)
    (haction : (⟨owner, obs⟩ : Label sessionABI σ.p).action = .other)
    (hpoll : ∀ loc src bit, obs ≠ .poll loc src bit)
    {st st' : List (Saved σ.code σ.p)} {n n' : Nat} {pub pub' : HostState}
    (hpublic : PublicStep (sessionPublicOps σ.p) hist (laneAt σ.now hs.lane₀ st n pub) ⟨owner, obs⟩
      (laneAt σ.now hs.lane₀ st' n' pub'))
    (hbr : BracketStep σ.code owner n st (⟨owner, obs⟩ : Label sessionABI σ.p).bracket n' st') :
    BoundaryStep (sessionPublicOps σ.p) σ.atom hist (laneAt σ.now hs.lane₀ st n pub) ⟨owner, obs⟩
      (laneAt σ.now hs.lane₀ st' n' pub') := by
  refine ⟨hpublic, ⟨?_, ⟨[], hheap, ?_⟩, fun loc src bit h => (hpoll loc src bit h).elim⟩,
    activationStep_laneAt howner hbr⟩
  · unfold DrawAt
    rw [hdraw]
    rfl
  · change σ.atom.event hist.length =
      some ⟨owner.lane, [], (⟨owner, obs⟩ : Label sessionABI σ.p).action⟩
    rw [hs.atomTrivial, haction, howner]

/-- The `beginSite` / `returnSite` pairs of a single-lane serial segment, one per reply of `q`
reticketed from `j`. -/
theorem singleLane_pairs_replay {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    (hs : SingleLaneSerial b pref σ) {c : Call} {args : SessionArgs c} {owner : Activation σ.p}
    (howner : owner.lane = hs.lane₀) (pub : HostState) :
    ∀ (q : Cursor Generated.signature) (j : Nat)
      (s s_end : CursorState (σ.code (.abi c args)).body.Frame)
      (hist : List (Label sessionABI σ.p)),
      SingleLaneCursorOK σ.now.cells.heap hs.tls₀ q →
      BodyPrefix (σ.code (.abi c args)).body s (cursorEvents (reticket id j q)) s_end →
      ∃ (labels : List (Label sessionABI σ.p)) (s' : CursorState (σ.code (.abi c args)).body.Frame),
        (∀ l ∈ labels, l.activation = owner ∧ l.isABI = false ∧
          ∀ d, l.observation ≠ .dropPublic d) ∧
        BodyPrefix (σ.code (.abi c args)).body s' ([]) s_end ∧
        BoundaryReplay (sessionPublicOps σ.p) σ.atom hist
          (laneAt σ.now hs.lane₀ ([⟨owner, none, .abi c args, s⟩]) j pub) labels
          (laneAt σ.now hs.lane₀ ([⟨owner, none, .abi c args, s'⟩]) (j + q.length) pub) := by
  have hreg : σ.now.cells.heap.read ⟨.lane, owner.lane, .threadLocal⟩ = some hs.tls₀ := by
    rw [howner]; exact hs.laneReg
  intro q
  induction q with
  | nil =>
    intro j s s_end hist _ h
    exact ⟨[], s, by simp, h, by simpa only [List.length_nil, Nat.add_zero] using .nil _ _⟩
  | cons r rs ih =>
    intro j s s_end hist hcur h
    obtain ⟨k, a, v, t0⟩ := r
    simp only [reticket, cursorEvents, List.flatMap_cons, List.cons_append, List.nil_append, id]
      at h
    obtain ⟨g, P1, P2⟩ := BodyPrefix.split_enter h
    obtain ⟨s1, P3, P4⟩ := BodyPrefix.split_leave P2
    let l1 : Label sessionABI σ.p := ⟨owner, .beginSite ⟨j⟩ k a⟩
    let l2 : Label sessionABI σ.p := ⟨owner, .returnSite ⟨k, a, v, j⟩⟩
    obtain ⟨labels, s', hl, hend, hrun⟩ := ih (j + 1) s1 s_end (hist ++ [l1] ++ [l2])
      (fun r' hr' => hcur r' (List.mem_cons_of_mem _ hr')) P4
    have hok : SingleLaneCursorOK σ.now.cells.heap hs.tls₀ ([⟨k, a, v, t0⟩]) := by
      intro r' hr'
      rw [List.mem_singleton] at hr'
      subst hr'
      exact hcur _ (List.mem_cons_self ..)
    obtain ⟨hheap2, hdraw2⟩ := returnSite_quiet hreg hok (hist ++ [l1]).length (t' := j)
    have step1 : BoundaryStep (sessionPublicOps σ.p) σ.atom hist
        (laneAt σ.now hs.lane₀ ([⟨owner, none, .abi c args, s⟩]) j pub) l1
        (laneAt σ.now hs.lane₀
          ([Saved.start σ.code ⟨owner.lane, ⟨j⟩⟩ (some owner) (.site k a),
            ⟨owner, none, .abi c args, .waiting g j⟩]) (j + 1) pub) :=
      singleLane_step hs howner (heapEffect_bracket hreg trivial _) rfl rfl
        (fun _ _ _ h => by cases h) rfl (.beginSite rfl rfl P1)
    have step2 : BoundaryStep (sessionPublicOps σ.p) σ.atom (hist ++ [l1])
        (laneAt σ.now hs.lane₀
          ([Saved.start σ.code ⟨owner.lane, ⟨j⟩⟩ (some owner) (.site k a),
            ⟨owner, none, .abi c args, .waiting g j⟩]) (j + 1) pub) l2
        (laneAt σ.now hs.lane₀ ([⟨owner, none, .abi c args, s1⟩]) (j + 1) pub) := by
      refine singleLane_step hs howner hheap2 hdraw2 rfl (fun _ _ _ h => by cases h) rfl
        (.returnSite ?_ P3)
      change FinishedFrom (σ.code (.site k a)).body (.running (σ.code (.site k a)).body.entry)
        (returnInputs ⟨k, a, v, j⟩) ((σ.code (.site k a)).pack v)
      rw [hs.siteCode]
      exact singleLaneSiteCode_finished k a v j
    refine ⟨l1 :: l2 :: labels, s', ?_, hend, ?_⟩
    · intro l hl'
      simp only [List.mem_cons] at hl'
      rcases hl' with rfl | rfl | hl'
      · exact ⟨rfl, rfl, fun _ h => by cases h⟩
      · exact ⟨rfl, rfl, fun _ h => by cases h⟩
      · exact hl l hl'
    · have hlen : j + 1 + rs.length = j + (⟨k, a, v, t0⟩ :: rs).length := by
        simp only [List.length_cons]; omega
      rw [← hlen]
      exact .cons step1 (.cons step2 hrun)

/-- Given a `BodyEq` witness for `sessionEntryCode ev.call args` on a single-lane cursor `q`,
constructs the interior label sequence `inner` (`[beginSite, returnSite]` pairs) and the full
`BoundaryReplay` from `enterABI` through `inner` to `leaveABI`, leaving `heap` unchanged, issuing
every activation ticket of the segment below the new `nextTicket`, and leaving the caller lane idle.
The replies are replayed with the fresh tickets `σ.now.nextTicket + 1, …` that the instruction
brackets assign. -/
theorem bodyEval_to_inner_replay {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    (hs : SingleLaneSerial b pref σ) {ev : CallEvent}
    {args : SessionArgs ev.call} {out : SessionWriteback ev.call args ev.ret}
    {q : Cursor Generated.signature}
    (hargs : sessionArgsAt (endState pref) ev.call = some args)
    (hleave : sessionLeaveState (endState pref) ev.call args ev.ret out = some (endState (pref ++ [ev])))
    (hbody : BodyEq ev (sessionArmWitness ev.call args ev.ret out) q)
    (hcur : SingleLaneCursorOK σ.now.cells.heap hs.tls₀ q) :
    let owner : Activation σ.p := ⟨hs.lane₀, ⟨σ.now.nextTicket⟩⟩
    ∃ (inner : List (Label sessionABI σ.p)) (now' : Resources σ.code σ.p),
      (∀ l ∈ inner, l.isABI = false) ∧
      (∀ l ∈ inner, l.activation.lane = owner.lane ∧ ∀ d, l.observation ≠ .dropPublic d) ∧
      now'.cells.heap = σ.now.cells.heap ∧
      σ.now.nextTicket < now'.nextTicket ∧
      (∀ l ∈ inner, l.activation.ticket.serial < now'.nextTicket) ∧
      now'.stack hs.lane₀ = [] ∧
      BoundaryReplay (sessionPublicOps σ.p) σ.atom σ.log σ.now
        (⟨owner, .enterABI ev.call args⟩ :: (inner ++ [⟨owner, .leaveABI ev.call args ev.ret out⟩]))
        now' := by
  intro owner
  have howner : owner.lane = hs.lane₀ := rfl
  have hreg : σ.now.cells.heap.read ⟨.lane, owner.lane, .threadLocal⟩ = some hs.tls₀ := hs.laneReg
  let E := σ.code (.abi ev.call args)
  have hE : E.body.eval E.body.entry q = .ok (E.pack ⟨ev.ret, out⟩, []) := by
    exact entryEval_congr (σ.codeAbi ev.call args)
      ((sessionEntry_eval_iff ev args out q List.nil).mpr hbody)
  obtain ⟨last, P, hdone⟩ := Body.finished_of_eval hE
  have P' : BodyPrefix E.body (.running E.body.entry)
      (cursorEvents (reticket id (σ.now.nextTicket + 1) q)) (.running last) := by
    have := BodyPrefix.retick P id (σ.now.nextTicket + 1)
    rwa [retickEvents_cursorEvents] at this
  let pubPre := σ.now.public
  let enterL : Label sessionABI σ.p := ⟨owner, .enterABI ev.call args⟩
  obtain ⟨inner, s', hinner, hend, hpairs⟩ :=
    singleLane_pairs_replay hs (args := args) howner pubPre q (σ.now.nextTicket + 1)
      (.running E.body.entry) (.running last) (σ.log ++ [enterL]) hcur P'
  let M := σ.now.nextTicket + 1 + q.length
  let leaveL : Label sessionABI σ.p := ⟨owner, .leaveABI ev.call args ev.ret out⟩
  have enterStep : BoundaryStep (sessionPublicOps σ.p) σ.atom σ.log
      (laneAt σ.now hs.lane₀ ([]) σ.now.nextTicket pubPre) enterL
      (laneAt σ.now hs.lane₀ ([Saved.start σ.code owner none (.abi ev.call args)])
        (σ.now.nextTicket + 1) pubPre) := by
    refine singleLane_step hs howner (heapEffect_bracket hreg trivial _) rfl rfl
      (fun _ _ _ h => by cases h) ?_ (.enter rfl)
    refine ⟨hs.tls₀.limits, ?_, ?_⟩
    · change (σ.now.cells.heap.read ⟨.lane, owner.lane, .threadLocal⟩).map ThreadLocal.limits = _
      rw [hreg]; rfl
    · simp [sessionPublicOps, laneAt, pubPre, hs.pubEq, hargs]
      rfl
  have leaveStep : BoundaryStep (sessionPublicOps σ.p) σ.atom ((σ.log ++ [enterL]) ++ inner)
      (laneAt σ.now hs.lane₀ ([⟨owner, none, .abi ev.call args, s'⟩]) M pubPre) leaveL
      (laneAt σ.now hs.lane₀ ([]) M (endState (pref ++ [ev]))) := by
    refine singleLane_step hs howner (heapEffect_bracket hreg trivial _) rfl rfl
      (fun _ _ _ h => by cases h) ?_ (.leave ⟨last, hend, hdone⟩)
    change sessionLeaveState σ.now.public ev.call args ev.ret out = some (endState (pref ++ [ev]))
    rw [hs.pubEq]
    exact hleave
  have hstart : laneAt σ.now hs.lane₀ ([]) σ.now.nextTicket pubPre = σ.now := by
    rw [← hs.laneIdle]
    exact laneAt_self σ.now hs.lane₀
  refine ⟨inner, laneAt σ.now hs.lane₀ ([]) M (endState (pref ++ [ev])),
    fun l hl => (hinner l hl).2.1, fun l hl => ⟨by rw [(hinner l hl).1], (hinner l hl).2.2⟩,
    rfl, by change σ.now.nextTicket < σ.now.nextTicket + 1 + q.length; omega,
    fun l hl => ?_, by simp [laneAt], ?_⟩
  · rw [(hinner l hl).1]
    change σ.now.nextTicket < σ.now.nextTicket + 1 + q.length
    omega
  · have run := BoundaryReplay.cons enterStep (hpairs.append (.cons leaveStep (.nil _ _)))
    rw [hstart] at run
    exact run

/-- Appends one serial call event `ev` to a `SingleLaneSerial` runtime from `HostFrameBetween`,
`RetainedFrame`, `BodyEq`, and `SingleLaneCursorOK`.
Proof idea: apply `bodyEval_to_inner_replay` + `ExecToSerial.snoc_segment`, obtaining fresh
`owner.ticket = σ.now.nextTicket` from `BracketStep.monotone`. -/
theorem singleLaneSerial_snoc {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    (hs : SingleLaneSerial b pref σ) {ev : CallEvent}
    {args : SessionArgs ev.call} {out : SessionWriteback ev.call args ev.ret}
    {q : Cursor Generated.signature}
    (hframe : HostFrameBetween (endState pref) ev.hostObs ev.pre)
    (hret : RetainedFrame ev (sessionArmWitness ev.call args ev.ret out))
    (hargs : sessionArgsAt (endState pref) ev.call = some args)
    (hleave : sessionLeaveState (endState pref) ev.call args ev.ret out = some (endState (pref ++ [ev])))
    (hbody : BodyEq ev (sessionArmWitness ev.call args ev.ret out) q)
    (hcur : SingleLaneCursorOK σ.now.cells.heap hs.tls₀ q) :
    ∃ σ' : ConcurrentRuntime, Nonempty (SingleLaneSerial b (pref ++ [ev]) σ') := by
  obtain ⟨inner, now', hABI, hown, hheap, hnext, htick, hidle, hseg⟩ :=
    bodyEval_to_inner_replay hs hargs hleave hbody hcur
  have hfresh : ∀ l ∈ σ.log,
      l.activation.ticket ≠ (⟨σ.now.nextTicket⟩ : ResourceId σ.p .invocation) := by
    intro l hl h
    have := hs.ticketsBelow l hl
    rw [h] at this
    exact Nat.lt_irrefl _ this
  have hbelow : ∀ l ∈ σ.log ++ (⟨⟨hs.lane₀, ⟨σ.now.nextTicket⟩⟩, .enterABI ev.call args⟩ ::
      (inner ++ [⟨⟨hs.lane₀, ⟨σ.now.nextTicket⟩⟩, .leaveABI ev.call args ev.ret out⟩])),
      l.activation.ticket.serial < now'.nextTicket := by
    intro l hl
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      at hl
    rcases hl with hl | rfl | hl | rfl
    · exact Nat.lt_trans (hs.ticketsBelow l hl) hnext
    · exact hnext
    · exact htick l hl
    · exact hnext
  obtain ⟨σ', hser, hopen, hpub, lane₀, tls₀, hatom, hreg, hlog, hsite, hlane⟩ :=
    ExecToSerial.snoc_segment (owner := ⟨hs.lane₀, ⟨σ.now.nextTicket⟩⟩) hs.serial hs.openEmpty
      hs.pubEq hframe hleave hret hfresh hABI (fun l hl => (hown l hl).2)
      (fun l hl _ => (hown l hl).1) hseg
      (fun p code atom now log => ∃ (lane₀ : ResourceId p .lane) (tls₀ : ThreadLocal p),
        (∀ pos, atom.event pos = some ⟨lane₀, [], .other⟩) ∧
        now.cells.heap.read ⟨.lane, lane₀, .threadLocal⟩ = some tls₀ ∧
        (∀ l ∈ log, l.activation.ticket.serial < now.nextTicket) ∧
        (∀ k a, code (.site k a) = singleLaneSiteCode k a) ∧ now.stack lane₀ = [])
      ⟨hs.lane₀, hs.tls₀, hs.atomTrivial, by rw [hheap]; exact hs.laneReg, hbelow, hs.siteCode,
        hidle⟩
  exact ⟨σ', ⟨hser, lane₀, tls₀, hatom, hreg, hopen, hpub, hlog, hsite, hlane⟩⟩

/-- Specialization of `singleLaneSerial_snoc` for pure `Body.lift` calls (`strName`, `node`) with
empty cursor `q = []`.
Proof idea: `SingleLaneCursorOK _ _ ([])` holds vacuously; `BodyEq` reduces directly to the
extracted function's `Result.ok` equation. -/
theorem singleLaneSerial_snoc_pure {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    (hs : SingleLaneSerial b pref σ) {ev : CallEvent}
    {args : SessionArgs ev.call} {out : SessionWriteback ev.call args ev.ret}
    (hframe : HostFrameBetween (endState pref) ev.hostObs ev.pre)
    (hret : RetainedFrame ev (sessionArmWitness ev.call args ev.ret out))
    (hargs : sessionArgsAt (endState pref) ev.call = some args)
    (hleave : sessionLeaveState (endState pref) ev.call args ev.ret out = some (endState (pref ++ [ev])))
    (hbody : BodyEq ev (sessionArmWitness ev.call args ev.ret out) List.nil) :
    ∃ σ' : ConcurrentRuntime, Nonempty (SingleLaneSerial b (pref ++ [ev]) σ') :=
  singleLaneSerial_snoc hs hframe hret hargs hleave hbody (fun _ h => by cases h)

/-! ### Concrete step evaluations for the two `NonVacuous` witness runs -/

/-- Predicate asserting `threads : NonZeroUsize` has numeric value `1`. -/
def IsOneThread (threads : NonZeroUsize) : Prop :=
  core.num.nonzero.NonZero.get
    Usize.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroUsizeInner threads = Result.ok 1#usize

/-- Extracted `Str` for `"D"`. -/
def strD : Str :=
  stringToStr "D" (by
    have : ("D" : String).toUTF8.size = 1 := by decide
    rw [this]; scalar_tac)

/-- Step 1 (`newInput 1`): evaluates `(inputNewBody oneThread).body.eval` on a replayable cursor
`q` supplying the two fresh `.exclusive .levelInterner` borrows (`Terms.new` and `Store.default`).
Proof idea: run `inputNewBody` using `default_level_insert` (`Host/InternerAllocation.lean`) and
`host.hashMapLaws`; `q` has only `.exclusive .levelInterner` replies so `SingleLaneCursorOK` holds
trivially. -/
theorem step_newInput {b : BuildIdentity} (host : ExtractionAndHostPremises b) :
    ∃ (threads : NonZeroUsize) (inp₀ : parse.Input) (q : Cursor Generated.signature),
      IsOneThread threads ∧
      (inputNewBody threads).body.eval (inputNewBody threads).body.entry q =
        Result.ok (inp₀, []) ∧
      (∀ r ∈ q, r.site ≠ .draw_parse_transaction_Input_checkpoint ∧
        r.site ≠ .declaring_parse_Input_install ∧
        r.site ≠ .pass_check_check_declaration_loop) := by
  sorry

/-- Step 2 (`strName 0 "D"`): pure evaluation of `parse.Input.str_name inp₀ 0#u32 "D"`.
Proof idea: `parse.Input.str_name` calls `storage.Map.entry` and `verified_arena.Arena.push`
(pure `Vec.push`); no host boundary sites are read. -/
theorem step_strName_D {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    {threads : NonZeroUsize} {inp₀ : parse.Input} {q₀ : Cursor Generated.signature}
    (hnew : (inputNewBody threads).body.eval (inputNewBody threads).body.entry q₀ =
      Result.ok (inp₀, [])) :
    ∃ (nD : U32) (inp₁ : parse.Input),
      parse.Input.str_name inp₀ 0#u32 strD = Result.ok (nD, inp₁) := by
  sorry

/-- Step 3 (`level (.Succ 0#u32)`): interns level `1 = Succ 0` on `inp₁` via `sessionEntryCode`.
Note: `Host/Boundary.lean:154` and `Host/SessionProgram.lean:25` currently wrap `parse.Input.level`
with `Body.lift` instead of `inputLevelBody` (over `universeLevelBody`, `Host/Generated.lean:36`),
which must be wired so the `.exclusive .levelInterner` borrow inside `verified_interner.Interner.insert`
replays through `q` rather than calling raw `alloc.sync.Arc.get_mut`. -/
theorem step_level_one {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    {p : Nat} {tls₀ : ThreadLocal p} {h : WorkerHeap p}
    {threads : NonZeroUsize} {inp₀ inp₁ : parse.Input} {q₀ : Cursor Generated.signature} {nD : U32}
    (hnew : (inputNewBody threads).body.eval (inputNewBody threads).body.entry q₀ =
      Result.ok (inp₀, []))
    (hname : parse.Input.str_name inp₀ 0#u32 strD = Result.ok (nD, inp₁)) :
    ∃ (l1 : U32) (inp₂ : parse.Input) (q : Cursor Generated.signature),
      let entry := sessionEntryCode (.level 0 (.Succ 0#u32)) inp₁
      entry.body.eval entry.body.entry q = Result.ok (entry.pack ⟨l1, inp₂⟩, []) ∧
      SingleLaneCursorOK h tls₀ q := by
  sorry

/-- Step 4 (`node (.Sort 0#u32)`): pure evaluation of `parse.Input.node inp (.«Sort» 0#u32)`.
Proof idea: `parse.Input.node` calls `scope_backend.Storage.construct` (pure `Arena.push` +
`TermHints.insert`); no host boundary sites are read. -/
theorem step_node_prop {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    {inp : parse.Input}
    (hfrom : ∃ threads inp₀ q₀ nD,
      (inputNewBody threads).body.eval (inputNewBody threads).body.entry q₀ =
        Result.ok (inp₀, []) ∧
      (parse.Input.str_name inp₀ 0#u32 strD = Result.ok (nD, inp) ∨
       ∃ inp₁ l1 q₁, parse.Input.str_name inp₀ 0#u32 strD = Result.ok (nD, inp₁) ∧
         let entry := sessionEntryCode (.level 0 (.Succ 0#u32)) inp₁
         entry.body.eval entry.body.entry q₁ = Result.ok (entry.pack ⟨l1, inp⟩, []))) :
    ∃ (eProp : U32) (inp' : parse.Input),
      parse.Input.node inp (.«Sort» 0#u32) = Result.ok (eProp, inp') := by
  sorry

/-- Step 5 (`node (.Sort l1)`): pure evaluation of `parse.Input.node inp₃ (.«Sort» l1)` (for the
good run).
Proof idea: `l1 = 1 < levels.len = 2`; `scope_backend.Storage.construct` pushes `.Sort 1` purely. -/
theorem step_node_type {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    {threads : NonZeroUsize} {inp₀ inp₁ inp₂ inp₃ : parse.Input} {q₀ q₁ : Cursor Generated.signature}
    {nD l1 eProp : U32}
    (hnew : (inputNewBody threads).body.eval (inputNewBody threads).body.entry q₀ =
      Result.ok (inp₀, []))
    (hname : parse.Input.str_name inp₀ 0#u32 strD = Result.ok (nD, inp₁))
    (hl1 : let entry := sessionEntryCode (.level 0 (.Succ 0#u32)) inp₁
      entry.body.eval entry.body.entry q₁ = Result.ok (entry.pack ⟨l1, inp₂⟩, []))
    (hprop : parse.Input.node inp₂ (.«Sort» 0#u32) = Result.ok (eProp, inp₃)) :
    ∃ (eType : U32) (inp₄ : parse.Input),
      parse.Input.node inp₃ (.«Sort» l1) = Result.ok (eType, inp₄) := by
  sorry

/-- Step 6 (`declare` of `def D : ty := Prop`): accepts the deferred definition onto the job queue
with `Ok ()` and a single `.declaring_parse_Input_install` cursor reply satisfying
`DeclaringReply tls₀`.
Proof idea: evaluate `(declareProgram inp d).body.eval` using `host.hashMapLaws` and a reply `lim`
satisfying `DeclaringReply tls₀ lim`; `jobs.len = 1` does not trigger a batch submit. -/
theorem step_declare_def {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    {p : Nat} {tls₀ : ThreadLocal p} {h : WorkerHeap p}
    {inp : parse.Input} {nD ty eProp : U32}
    (hgoodOrBad :
      (∃ threads inp₀ inp₁ inp₂ inp₃ q₀ q₁ l1,
        (inputNewBody threads).body.eval (inputNewBody threads).body.entry q₀ =
          Result.ok (inp₀, []) ∧
        parse.Input.str_name inp₀ 0#u32 strD = Result.ok (nD, inp₁) ∧
        (let entry := sessionEntryCode (.level 0 (.Succ 0#u32)) inp₁
         entry.body.eval entry.body.entry q₁ = Result.ok (entry.pack ⟨l1, inp₂⟩, [])) ∧
        parse.Input.node inp₂ (.«Sort» 0#u32) = Result.ok (eProp, inp₃) ∧
        parse.Input.node inp₃ (.«Sort» l1) = Result.ok (ty, inp)) ∨
      (ty = eProp ∧ ∃ threads inp₀ inp₁ q₀,
        (inputNewBody threads).body.eval (inputNewBody threads).body.entry q₀ =
          Result.ok (inp₀, []) ∧
        parse.Input.str_name inp₀ 0#u32 strD = Result.ok (nD, inp₁) ∧
        parse.Input.node inp₁ (.«Sort» 0#u32) = Result.ok (eProp, inp))) :
    let sig : declaration.Signature := ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), ty⟩
    let d : declaration.Declaration := .Definition sig eProp .Abbrev .Safe
    ∃ (inp' : parse.Input) (q : Cursor Generated.signature),
      (declareProgram inp d).body.eval (declareProgram inp d).body.entry q =
        Result.ok ((.Ok (), inp'), []) ∧
      SingleLaneCursorOK h tls₀ q := by
  sorry

/-- Step 7a (`flush` on `def D : Type := Prop`): returns `Ok ()` via `(flushProgram inp₅).body.eval`
with replayable cursor `q` (`workers = 1` runs `runClosureProgram_0` on the single valid job
`Prop : Type`). -/
theorem step_flush_good {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    {p : Nat} {tls₀ : ThreadLocal p} {h : WorkerHeap p}
    {threads : NonZeroUsize} {inp₀ inp₁ inp₂ inp₃ inp₄ inp₅ : parse.Input}
    {q₀ q₁ q₅ : Cursor Generated.signature} {nD l1 eProp eType : U32}
    (h1 : IsOneThread threads)
    (hnew : (inputNewBody threads).body.eval (inputNewBody threads).body.entry q₀ =
      Result.ok (inp₀, []))
    (hname : parse.Input.str_name inp₀ 0#u32 strD = Result.ok (nD, inp₁))
    (hl1 : let entry := sessionEntryCode (.level 0 (.Succ 0#u32)) inp₁
      entry.body.eval entry.body.entry q₁ = Result.ok (entry.pack ⟨l1, inp₂⟩, []))
    (hprop : parse.Input.node inp₂ (.«Sort» 0#u32) = Result.ok (eProp, inp₃))
    (htype : parse.Input.node inp₃ (.«Sort» l1) = Result.ok (eType, inp₄))
    (hdecl : (declareProgram inp₄
      (.Definition ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), eType⟩ eProp .Abbrev .Safe)).body.eval
      (declareProgram inp₄
      (.Definition ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), eType⟩ eProp .Abbrev .Safe)).body.entry q₅ =
      Result.ok ((.Ok (), inp₅), [])) :
    ∃ (inp₆ : parse.Input) (q : Cursor Generated.signature),
      (flushProgram inp₅).body.eval (flushProgram inp₅).body.entry q =
        Result.ok ((.Ok (), inp₆), []) ∧
      SingleLaneCursorOK h tls₀ q := by
  sorry

/-- Step 7b (`flush` on `def D : Prop := Prop`): returns `Err err` via `(flushProgram inp₃).body.eval`
with replayable cursor `q` (`workers = 1` runs `runClosureProgram_0` on the single ill-typed job
`Prop : Prop`, returning `Err`). -/
theorem step_flush_bad {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    {p : Nat} {tls₀ : ThreadLocal p} {h : WorkerHeap p}
    {threads : NonZeroUsize} {inp₀ inp₁ inp₂ inp₃ : parse.Input}
    {q₀ q₃ : Cursor Generated.signature} {nD eProp : U32}
    (h1 : IsOneThread threads)
    (hnew : (inputNewBody threads).body.eval (inputNewBody threads).body.entry q₀ =
      Result.ok (inp₀, []))
    (hname : parse.Input.str_name inp₀ 0#u32 strD = Result.ok (nD, inp₁))
    (hprop : parse.Input.node inp₁ (.«Sort» 0#u32) = Result.ok (eProp, inp₂))
    (hdecl : (declareProgram inp₂
      (.Definition ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), eProp⟩ eProp .Abbrev .Safe)).body.eval
      (declareProgram inp₂
      (.Definition ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), eProp⟩ eProp .Abbrev .Safe)).body.entry q₃ =
      Result.ok ((.Ok (), inp₃), [])) :
    ∃ (err : KernelError) (inp₄ : parse.Input) (q : Cursor Generated.signature),
      (flushProgram inp₃).body.eval (flushProgram inp₃).body.entry q =
        Result.ok ((.Err err, inp₄), []) ∧
      SingleLaneCursorOK h tls₀ q := by
  sorry

/-! ### Assembling `NonVacuous b` -/

/-- Left conjunct of `NonVacuous b` (7-call accepting run `D : Type := Prop`).
Proof idea: chain `singleLaneSerial_nil`, `step_newInput`, `step_strName_D`, `step_level_one`,
`step_node_prop`, `step_node_type`, `step_declare_def`, and `step_flush_good` via
`singleLaneSerial_snoc` / `singleLaneSerial_snoc_pure` and `ExecToSerial.toConcurrent`. -/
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
  sorry

/-- Right conjunct of `NonVacuous b` (5-call rejecting run `D : Prop := Prop`).
Proof idea: chain `singleLaneSerial_nil`, `step_newInput`, `step_strName_D`, `step_node_prop`,
`step_declare_def`, and `step_flush_bad` via `singleLaneSerial_snoc` / `singleLaneSerial_snoc_pure`
and `ExecToSerial.toConcurrent`. -/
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
  sorry

/-- Full `NonVacuous b` assembly directly from `(host : ExtractionAndHostPremises b)`. -/
theorem non_vacuous_of_host {b : BuildIdentity} (host : ExtractionAndHostPremises b) :
    NonVacuous b :=
  ⟨non_vacuous_good host, non_vacuous_bad host⟩

end Leap.Statement
