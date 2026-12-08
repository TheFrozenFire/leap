module

public import LeapRefinement.Statement.Theorem

/-!
# Concrete non-vacuity witness decomposition (`NonVacuous b`, `kernel-end-statement-leap.md` §1.4 item 0)

Decomposes both concrete witness runs of `NonVacuous b` — the 7-call accepting run
(`def D : Type := Prop`, `flush → Ok ()`) and the 5-call rejecting run (`def D : Prop := Prop`,
`flush → Err err`) — all the way down to concrete serial replay steps over `ExecToSerial`
(`Host/Concurrent.lean`).

**Blocker surfaced by drilling (Flag K):** `NonVacuous b` cannot be proved from
`(host : ExtractionAndHostPremises b)` alone under the current `generated/Kernel/FunsExternal.lean`
axioms and `ConcurrentRuntime.matchesSource : Matches sourceCall`, because `ExtractionAndHostPremises b`
lacks totality/liveness laws for the opaque external axioms executed along the two runs
(`alloc.sync.Arc.get_mut` returning `some` on a fresh `Arc`, `alloc.vec.Vec.capacity`,
`limits.Limits.declaring`, `limits.CancelToken.never`, and the concurrent shell primitives
`parse.checkers.run` / `parse.checkers.Handle.wait` / `parse.claim_range` / `parse.catch_worker`).
Those exact missing external-axiom obligations are isolated in `NonVacuousExtWitness` below.
-/

@[expose] public section

namespace Leap.Statement

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Host Leap.Host.Generated Leap.Host.Occurrence

/-! ### Isolated external-axiom liveness obligations required by `NonVacuous` (Flag K) -/

/-- Minimal totality/liveness laws for the opaque external axioms in
`generated/Kernel/FunsExternal.lean` executed during `NonVacuous`'s two concrete witness runs
(`newInput`, `strName`, `level`, `node`, `declare`, `flush`). None of these is currently implied
by `ExtractionAndHostPremises b` (`arcCowLaw` is purely universal; `Vec.capacity`,
`Limits.declaring`, `CancelToken.never`, `checkers.run`, and `Handle.wait` are absent). -/
structure NonVacuousExtWitness : Prop where
  arcGetMut : ∀ {T : Type} (x : T),
    alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (some x, fun o => o.getD x)
  vecCapacity : ∀ {T : Type} (v : alloc.vec.Vec T),
    ∃ cap : Usize, alloc.vec.Vec.capacity alloc.alloc.Global v = Result.ok cap ∧ v.val.length ≤ cap.val
  limitsDeclaring :
    ∃ lim : limits.Limits, limits.Limits.declaring = Result.ok lim
  cancelNever :
    ∃ ct : limits.CancelToken, limits.CancelToken.never = Result.ok ct
  checkersRunWait :
    ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool)) (f : F) (res : T) (rel : Bool),
      inst.call_once f () = Result.ok (res, rel) →
      ∃ h : parse.checkers.Handle T,
        parse.checkers.run inst f = Result.ok (.Ok h) ∧
        parse.checkers.Handle.wait h = Result.ok (.Ok res)

/-! ### Serial single-lane replay helpers over `ExecToSerial` -/

/-- A single-lane serial `ConcurrentRuntime` carries a distinguished caller lane `lane₀` with
registered thread-local limits `tls₀`, a trivial atomic execution assigning every log position to
`lane₀` with `.other`, empty `OpenPublic`, and `now.public = endState pref`. -/
structure SingleLaneSerial (b : BuildIdentity) (pref : RustPrefix) (σ : ConcurrentRuntime) where
  serial : ExecToSerial b pref σ
  lane₀ : ResourceId σ.p .lane
  tls₀ : ThreadLocal σ.p
  atomTrivial : ∀ pos, σ.atom.event pos = some ⟨lane₀, [], .other⟩
  laneReg : σ.now.cells.heap.read ⟨.lane, lane₀, .threadLocal⟩ = some tls₀
  openEmpty : OpenPublic σ.log = []
  pubEq : σ.now.public = endState pref

/-- Base single-lane serial runtime for the empty prefix `[]` (from `host.kernelImage`).
Proof idea: instantiate `p := 0`, `lane₀ := ⟨0⟩`, `tls₀` matching `ext.limitsDeclaring`,
`code (.abi c args) := sessionEntryCode c args`, and `code (.site k a)` as the trivial leaf body
returning on `returnInputs`; `replay := .nil`. -/
theorem singleLaneSerial_nil {b : BuildIdentity} (hb : b.kernel = extractedImage)
    (ext : NonVacuousExtWitness) :
    ∃ σ : ConcurrentRuntime, Nonempty (SingleLaneSerial b List.nil σ) := by
  sorry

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

/-- Given a `Body.eval` witness for `sessionEntryCode ev.call args` on a single-lane cursor `q`,
constructs the interior label sequence `inner` (`[beginSite, returnSite]` pairs) and the full
`BoundaryReplay` from `enterABI` through `inner` to `leaveABI`, leaving `heap` unchanged.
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
      cursorFor owner inner = q ∧
      now'.cells.heap = σ.now.cells.heap ∧
      BoundaryReplay (sessionPublicOps σ.p) σ.atom σ.log σ.now
        (⟨owner, .enterABI ev.call args⟩ :: (inner ++ [⟨owner, .leaveABI ev.call args ev.ret out⟩]))
        now' := by
  sorry

/-- Appends one serial call event `ev` to a `SingleLaneSerial` runtime from `HostFrameBetween`,
`RetainedFrame`, `Matches sourceCall q`, `BodyEq`, and `SingleLaneCursorOK`.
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
    (hmatch : Matches sourceCall q)
    (hbody : BodyEq ev (sessionArmWitness ev.call args ev.ret out) q)
    (hcur : SingleLaneCursorOK σ.now.cells.heap hs.tls₀ q) :
    ∃ σ' : ConcurrentRuntime, Nonempty (SingleLaneSerial b (pref ++ [ev]) σ') := by
  sorry

/-- Specialization of `singleLaneSerial_snoc` for pure `Body.lift` calls (`strName`, `level`,
`node`) with empty cursor `q = []`.
Proof idea: `SingleLaneCursorOK _ _ []` and `Matches sourceCall []` hold vacuously; `BodyEq`
reduces directly to the extracted function's `Result.ok` equation. -/
theorem singleLaneSerial_snoc_pure {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    (hs : SingleLaneSerial b pref σ) {ev : CallEvent}
    {args : SessionArgs ev.call} {out : SessionWriteback ev.call args ev.ret}
    (hframe : HostFrameBetween (endState pref) ev.hostObs ev.pre)
    (hret : RetainedFrame ev (sessionArmWitness ev.call args ev.ret out))
    (hargs : sessionArgsAt (endState pref) ev.call = some args)
    (hleave : sessionLeaveState (endState pref) ev.call args ev.ret out = some (endState (pref ++ [ev])))
    (hbody : BodyEq ev (sessionArmWitness ev.call args ev.ret out) List.nil) :
    ∃ σ' : ConcurrentRuntime, Nonempty (SingleLaneSerial b (pref ++ [ev]) σ') := by
  sorry

/-! ### Concrete extracted-function step evaluations for `tr₁` (`D : Type := Prop`) and `tr₂` (`D : Prop := Prop`) -/

/-- The Rust string `"D"` used by both concrete `NonVacuous` witness runs. -/
noncomputable def strD : Str :=
  stringToStr "D" (by
    have h1 : "D".toUTF8.size = 1 := by decide
    have h2 : 1 ≤ Usize.max := by scalar_tac
    omega)

/-- Step 1 (`newInput threads`): constructs a fresh `parse.Input` with `threads = NonZeroUsize.MIN`
(`threads.get = 1#usize`) and cursor `q_new` (two `.exclusive .levelInterner` replies).
Proof idea: evaluate `parse.Input.new threads` using `host.nonZeroUsizeLaws`, `host.hashMapLaws`,
and `ext.arcGetMut` (following `Probe.Witnesses`). -/
theorem step_newInput {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    (ext : NonVacuousExtWitness) :
    ∃ (threads : NonZeroUsize) (inp₀ : parse.Input) (q : Cursor Generated.signature),
      parse.Input.new threads = Result.ok inp₀ ∧
      Matches sourceCall q ∧
      (inputNewBody threads).body.eval (inputNewBody threads).body.entry q =
        Result.ok (inp₀, []) ∧
      (∀ r ∈ q, r.site ≠ DrawSite ∧ r.site ≠ .declaring_parse_Input_install ∧
        r.site ≠ .pass_check_check_declaration_loop) := by
  sorry

/-- Step 2 (`strName 0 "D"`): interns `"D"` under root `0#u32` on `inp₀`.
Proof idea: evaluate `parse.Input.str_name inp₀ 0#u32 "D"` using `host.hashMapLaws` and
`ext.arcGetMut`. -/
theorem step_strName_D {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    (ext : NonVacuousExtWitness) {threads : NonZeroUsize} {inp₀ : parse.Input}
    (hnew : parse.Input.new threads = Result.ok inp₀) :
    ∃ (nD : U32) (inp₁ : parse.Input),
      parse.Input.str_name inp₀ 0#u32 strD = Result.ok (nD, inp₁) := by
  sorry

/-- Step 3 (`level (.Succ 0#u32)`): interns level `1 = Succ 0` on `inp₁`.
Proof idea: evaluate `parse.Input.level inp₁ (.Succ 0#u32)` using `host.hashMapLaws` and
`ext.arcGetMut`. -/
theorem step_level_one {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    (ext : NonVacuousExtWitness) {inp₁ : parse.Input}
    {threads : NonZeroUsize} {inp₀ : parse.Input} {nD : U32}
    (hnew : parse.Input.new threads = Result.ok inp₀)
    (hname : parse.Input.str_name inp₀ 0#u32 strD = Result.ok (nD, inp₁)) :
    ∃ (l1 : U32) (inp₂ : parse.Input),
      parse.Input.level inp₁ (.Succ 0#u32) = Result.ok (l1, inp₂) := by
  sorry

/-- Step 4 (`node (.Sort 0#u32)`): interns `Prop = Sort 0` on `inp`.
Proof idea: evaluate `parse.Input.node inp (.«Sort» 0#u32)` using `host.hashMapLaws` and
`ext.arcGetMut`. -/
theorem step_node_prop {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    (ext : NonVacuousExtWitness) {inp : parse.Input}
    (hfrom : ∃ threads inp₀ nD,
      parse.Input.new threads = Result.ok inp₀ ∧
      (parse.Input.str_name inp₀ 0#u32 strD = Result.ok (nD, inp) ∨
       ∃ inp₁ l1, parse.Input.str_name inp₀ 0#u32 strD = Result.ok (nD, inp₁) ∧
         parse.Input.level inp₁ (.Succ 0#u32) = Result.ok (l1, inp))) :
    ∃ (eProp : U32) (inp' : parse.Input),
      parse.Input.node inp (.«Sort» 0#u32) = Result.ok (eProp, inp') := by
  sorry

/-- Step 5 (`node (.Sort l1)`): interns `Type = Sort 1` on `inp₃` (for the good run `tr₁`).
Proof idea: evaluate `parse.Input.node inp₃ (.«Sort» l1)` using `host.hashMapLaws` and
`ext.arcGetMut`. -/
theorem step_node_type {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    (ext : NonVacuousExtWitness) {threads : NonZeroUsize} {inp₀ inp₁ inp₂ inp₃ : parse.Input}
    {nD l1 eProp : U32}
    (hnew : parse.Input.new threads = Result.ok inp₀)
    (hname : parse.Input.str_name inp₀ 0#u32 strD = Result.ok (nD, inp₁))
    (hl1 : parse.Input.level inp₁ (.Succ 0#u32) = Result.ok (l1, inp₂))
    (hprop : parse.Input.node inp₂ (.«Sort» 0#u32) = Result.ok (eProp, inp₃)) :
    ∃ (eType : U32) (inp₄ : parse.Input),
      parse.Input.node inp₃ (.«Sort» l1) = Result.ok (eType, inp₄) := by
  sorry

/-- Step 6 (`declare` of `def D : ty := Prop`): accepts the deferred definition onto the job queue
with `Ok ()` and a single `.declaring_parse_Input_install` cursor reply.
Proof idea: evaluate `declaration.Input.declare inp d` using `host.hashMapLaws`, `ext.arcGetMut`,
and `ext.limitsDeclaring`; `jobs.len = 1` does not trigger a batch submit. -/
theorem step_declare_def {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    (ext : NonVacuousExtWitness) {p : Nat} {tls₀ : ThreadLocal p} {h : WorkerHeap p}
    {inp : parse.Input} {nD ty eProp : U32}
    (hlim : ∃ lim, limits.Limits.declaring = Result.ok lim ∧ DeclaringReply tls₀ lim)
    (hgoodOrBad :
      (∃ threads inp₀ inp₁ inp₂ inp₃ l1,
        parse.Input.new threads = Result.ok inp₀ ∧
        parse.Input.str_name inp₀ 0#u32 strD = Result.ok (nD, inp₁) ∧
        parse.Input.level inp₁ (.Succ 0#u32) = Result.ok (l1, inp₂) ∧
        parse.Input.node inp₂ (.«Sort» 0#u32) = Result.ok (eProp, inp₃) ∧
        parse.Input.node inp₃ (.«Sort» l1) = Result.ok (ty, inp)) ∨
      (ty = eProp ∧ ∃ threads inp₀ inp₁,
        parse.Input.new threads = Result.ok inp₀ ∧
        parse.Input.str_name inp₀ 0#u32 strD = Result.ok (nD, inp₁) ∧
        parse.Input.node inp₁ (.«Sort» 0#u32) = Result.ok (eProp, inp))) :
    let sig : declaration.Signature := ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), ty⟩
    let d : declaration.Declaration := .Definition sig eProp .Abbrev .Safe
    ∃ (inp' : parse.Input) (q : Cursor Generated.signature),
      declaration.Input.declare inp d = Result.ok (.Ok (), inp') ∧
      Matches sourceCall q ∧
      (declareProgram inp d).body.eval (declareProgram inp d).body.entry q =
        Result.ok ((.Ok (), inp'), []) ∧
      SingleLaneCursorOK h tls₀ q := by
  sorry

/-- Step 7a (`flush` on `def D : Type := Prop`): returns `Ok ()` with replayable cursor `q`.
Proof idea: evaluate `parse.Input.flush inp₅` via `ext.arcGetMut`, `ext.vecCapacity`,
`ext.cancelNever`, and `ext.checkersRunWait` on the 1-job worker checking `Prop : Sort 1` (`Ok`). -/
theorem step_flush_good {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    (ext : NonVacuousExtWitness) {p : Nat} {tls₀ : ThreadLocal p} {h : WorkerHeap p}
    {threads : NonZeroUsize} {inp₀ inp₁ inp₂ inp₃ inp₄ inp₅ : parse.Input}
    {nD l1 eProp eType : U32}
    (hnew : parse.Input.new threads = Result.ok inp₀)
    (hname : parse.Input.str_name inp₀ 0#u32 strD = Result.ok (nD, inp₁))
    (hl1 : parse.Input.level inp₁ (.Succ 0#u32) = Result.ok (l1, inp₂))
    (hprop : parse.Input.node inp₂ (.«Sort» 0#u32) = Result.ok (eProp, inp₃))
    (htype : parse.Input.node inp₃ (.«Sort» l1) = Result.ok (eType, inp₄))
    (hdecl : declaration.Input.declare inp₄
      (.Definition ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), eType⟩ eProp .Abbrev .Safe) =
      Result.ok (.Ok (), inp₅)) :
    ∃ (inp₆ : parse.Input) (q : Cursor Generated.signature),
      parse.Input.flush inp₅ = Result.ok (.Ok (), inp₆) ∧
      Matches sourceCall q ∧
      (flushProgram inp₅).body.eval (flushProgram inp₅).body.entry q =
        Result.ok ((.Ok (), inp₆), []) ∧
      SingleLaneCursorOK h tls₀ q := by
  sorry

/-- Step 7b (`flush` on `def D : Prop := Prop`): returns `Err err` with replayable cursor `q`.
Proof idea: evaluate `parse.Input.flush inp₃` via `ext.arcGetMut`, `ext.vecCapacity`,
`ext.cancelNever`, and `ext.checkersRunWait` on the 1-job worker rejecting `Prop : Prop` (`Err`). -/
theorem step_flush_bad {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    (ext : NonVacuousExtWitness) {p : Nat} {tls₀ : ThreadLocal p} {h : WorkerHeap p}
    {threads : NonZeroUsize} {inp₀ inp₁ inp₂ inp₃ : parse.Input}
    {nD eProp : U32}
    (hnew : parse.Input.new threads = Result.ok inp₀)
    (hname : parse.Input.str_name inp₀ 0#u32 strD = Result.ok (nD, inp₁))
    (hprop : parse.Input.node inp₁ (.«Sort» 0#u32) = Result.ok (eProp, inp₂))
    (hdecl : declaration.Input.declare inp₂
      (.Definition ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), eProp⟩ eProp .Abbrev .Safe) =
      Result.ok (.Ok (), inp₃)) :
    ∃ (err : KernelError) (inp₄ : parse.Input) (q : Cursor Generated.signature),
      parse.Input.flush inp₃ = Result.ok (.Err err, inp₄) ∧
      Matches sourceCall q ∧
      (flushProgram inp₃).body.eval (flushProgram inp₃).body.entry q =
        Result.ok ((.Err err, inp₄), []) ∧
      SingleLaneCursorOK h tls₀ q := by
  sorry

/-! ### Assembling `NonVacuous b` -/

/-- Left conjunct of `NonVacuous b` (7-call accepting run `D : Type := Prop`).
Proof idea: chain `singleLaneSerial_nil`, `step_newInput`, `step_strName_D`, `step_level_one`,
`step_node_prop`, `step_node_type`, `step_declare_def`, and `step_flush_good` via
`singleLaneSerial_snoc` / `singleLaneSerial_snoc_pure` and `ExecToSerial.toConcurrent`. -/
theorem non_vacuous_good {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    (ext : NonVacuousExtWitness) :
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
theorem non_vacuous_bad {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    (ext : NonVacuousExtWitness) :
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

/-- Full `NonVacuous b` assembly from `ExtractionAndHostPremises b` and `NonVacuousExtWitness`. -/
theorem non_vacuous_of_host {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    (ext : NonVacuousExtWitness) :
    NonVacuous b :=
  ⟨non_vacuous_good host ext, non_vacuous_bad host ext⟩

end Leap.Statement
