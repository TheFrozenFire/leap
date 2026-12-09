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

/-- A single-lane serial `ConcurrentRuntime` carries a distinguished caller lane `lane₀` with
registered thread-local limits `tls₀`, a trivial atomic execution assigning every log position to
`lane₀` with `.other`, empty `OpenPublic`, `now.public = endState pref`, and every logged activation
ticket below `now.nextTicket`. -/
structure SingleLaneSerial (b : BuildIdentity) (pref : RustPrefix) (σ : ConcurrentRuntime) where
  serial : ExecToSerial b pref σ
  lane₀ : ResourceId σ.p .lane
  tls₀ : ThreadLocal σ.p
  atomTrivial : ∀ pos, σ.atom.event pos = some ⟨lane₀, [], .other⟩
  laneReg : σ.now.cells.heap.read ⟨.lane, lane₀, .threadLocal⟩ = some tls₀
  openEmpty : OpenPublic σ.log = []
  pubEq : σ.now.public = endState pref
  ticketsBelow : ∀ l ∈ σ.log, l.activation.ticket.serial < σ.now.nextTicket

/-- Base single-lane serial runtime for the empty prefix `[]` (from `b.kernel = extractedImage`).
Proof idea: instantiate `p := 0`, `lane₀ := ⟨0⟩`, `tls₀` with default unlimited limits and
`.never` cancel location, `code (.abi c args) := sessionEntryCode c args`, and `code (.site k a)`
as the trivial leaf body returning on `returnInputs`; `replay := .nil`. -/
theorem singleLaneSerial_nil {b : BuildIdentity} (hb : b.kernel = extractedImage) :
    ∃ σ : ConcurrentRuntime, Nonempty (SingleLaneSerial b List.nil σ) := by
  let code : CodeTable sessionABI := fun e =>
    match e with
    | .abi c args => sessionEntryCode c args
    | .site _ _ => ⟨Unit, ⟨Unit, (), fun _ => .diverge⟩, fun _ => ()⟩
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
      replay := .nil _ _, initAct := rfl, initPub := rfl, codeAbi := fun _ _ => rfl,
      disjoint := ⟨fun pre l h => absurd h (hnil pre l), fun pre l h => absurd h (hnil pre l)⟩,
      bracketed := ⟨fun pre l h => absurd h (hnil pre l), fun pre l h => absurd h (hnil pre l)⟩ }
  refine ⟨σ, ⟨⟨⟨hb, rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩,
      fun pre l h => absurd h (hnil pre l)⟩, lane₀, tls₀, fun _ => rfl, ?_, rfl, rfl,
      fun _ h => by cases h⟩⟩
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

/-- Given a `BodyEq` witness for `sessionEntryCode ev.call args` on a single-lane cursor `q`,
constructs the interior label sequence `inner` (`[beginSite, returnSite]` pairs) and the full
`BoundaryReplay` from `enterABI` through `inner` to `leaveABI`, leaving `heap` unchanged and
issuing every activation ticket of the segment below the new `nextTicket`.
Proof idea: induct on the `Body.eval` derivation (`sessionEntry_eval_iff`), emitting one
`beginSite` + `returnSite` pair per `read` step with strictly increasing fresh tickets starting
at `σ.now.nextTicket + 1`; `heapEffect` preserves `σ.now.cells.heap` at every step by
`SingleLaneCursorOK`. -/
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
      cursorFor owner inner = q ∧
      now'.cells.heap = σ.now.cells.heap ∧
      σ.now.nextTicket < now'.nextTicket ∧
      (∀ l ∈ inner, l.activation.ticket.serial < now'.nextTicket) ∧
      BoundaryReplay (sessionPublicOps σ.p) σ.atom σ.log σ.now
        (⟨owner, .enterABI ev.call args⟩ :: (inner ++ [⟨owner, .leaveABI ev.call args ev.ret out⟩]))
        now' := by
  sorry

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
  obtain ⟨inner, now', hABI, hown, -, hheap, hnext, htick, hseg⟩ :=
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
    simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
      at hl
    rcases hl with hl | rfl | hl | rfl
    · exact Nat.lt_trans (hs.ticketsBelow l hl) hnext
    · exact hnext
    · exact htick l hl
    · exact hnext
  obtain ⟨σ', hser, hopen, hpub, lane₀, tls₀, hatom, hreg, hlog⟩ :=
    ExecToSerial.snoc_segment (owner := ⟨hs.lane₀, ⟨σ.now.nextTicket⟩⟩) hs.serial hs.openEmpty
      hs.pubEq hframe hleave hret hfresh hABI (fun l hl => (hown l hl).2)
      (fun l hl _ => (hown l hl).1) hseg
      (fun p _ atom now log => ∃ (lane₀ : ResourceId p .lane) (tls₀ : ThreadLocal p),
        (∀ pos, atom.event pos = some ⟨lane₀, [], .other⟩) ∧
        now.cells.heap.read ⟨.lane, lane₀, .threadLocal⟩ = some tls₀ ∧
        ∀ l ∈ log, l.activation.ticket.serial < now.nextTicket)
      ⟨hs.lane₀, hs.tls₀, hs.atomTrivial, by rw [hheap]; exact hs.laneReg, hbelow⟩
  exact ⟨σ', ⟨hser, lane₀, tls₀, hatom, hreg, hopen, hpub, hlog⟩⟩

/-- Specialization of `singleLaneSerial_snoc` for pure `Body.lift` calls (`strName`, `node`) with
empty cursor `q = []`.
Proof idea: `SingleLaneCursorOK _ _ []` holds vacuously; `BodyEq` reduces directly to the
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
