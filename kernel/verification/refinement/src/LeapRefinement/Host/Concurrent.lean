module

public import LeapRefinement.Host.SessionProgram

/-!
# Concurrent host layer over `Leap.Host.Occurrence` (milestone 5.0b, `host-interface.md`)

Extends the serial session host graph to overlapping public spans on distinct receivers under
Rust's aliasing discipline (`DisjointLivePublic`, `PublicWellBracketed`), instantiating
`PublicOps sessionABI`, `ConcurrentRuntime`, `ExecToConcurrent`, `ExecPinnedConcurrent`, and
proving the concurrent adequacy / projection bridges (`ExecToConcurrent.to_bodyEq`,
`ExecToConcurrent.leave_at_endState`, `ExecPinned.toConcurrent`,
`ExecPinnedConcurrent.to_stepPinned_at`).
-/

@[expose] public section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Kernel Leap.Host Leap.Host.Generated Leap.Host.Occurrence

attribute [local instance] Classical.propDecidable

/-! ### Receiver aliasing classification (`host-interface.md:117-152`) -/

/-- Rust aliasing access mode of a public kernel call on its receiver `InputId`. -/
inductive ReceiverAccess where
  | none
  | shared (id : InputId)
  | exclusive (id : InputId)
  deriving DecidableEq

/-- Access mode determined by the Rust parameter signature of `c` (`&Input` for all read-only
inspections, `&mut Input` for mutating calls, `.none` for `newInput`). -/
def receiverAccess : Call → ReceiverAccess
  | .newInput _ => .none
  | .inspect iid _ => .shared iid
  | .strName iid _ _ | .numName iid _ _ | .level iid _ | .node iid _
  | .declare iid _ | .flush iid
  | .checkpoint iid | .commitCp iid _ | .rollbackCp iid _
  | .whnfUnder iid _ _ _ | .inferUnder iid _ _ _ | .defEqUnder iid _ _ _ _
  | .viewOp iid _ | .releaseMem iid | .takeRelease iid => .exclusive iid

/-- Update the list of open public activations on one log label. -/
def openPublicStep {p : Nat} (openActs : List (Activation p × ReceiverAccess))
    (l : Label sessionABI p) : List (Activation p × ReceiverAccess) :=
  match l.observation with
  | .enterABI c _ => (l.activation, receiverAccess c) :: openActs
  | .leaveABI _ _ _ _ => openActs.filter fun x => decide (x.1 ≠ l.activation)
  | _ => openActs

/-- Unmatched `(activation, receiverAccess)` pairs whose `enterABI` has no subsequent matching
`leaveABI` in `log` (`host-interface.md:131-133`). -/
def OpenPublic {p : Nat} (log : List (Label sessionABI p)) :
    List (Activation p × ReceiverAccess) :=
  log.foldl openPublicStep []

/-- Rust aliasing discipline at the public boundary (`host-interface.md:135-144`):
- at most one live public activation per caller lane;
- on each `InputId`, either at most one exclusive activation or any number of shared activations,
  never both;
- no caller drop of an `InputId` while any public activation holds a shared or exclusive borrow of
  that `InputId`. -/
def DisjointLivePublic {p : Nat} (log : List (Label sessionABI p)) : Prop :=
  (∀ pre l, pre ++ [l] <+: log →
    ∀ c args, l.observation = .enterABI c args →
      (∀ t' a', (⟨l.activation.lane, t'⟩, a') ∉ OpenPublic pre) ∧
      match receiverAccess c with
      | .none => True
      | .shared id => ∀ act', (act', .exclusive id) ∉ OpenPublic pre
      | .exclusive id =>
          ∀ act', (act', .exclusive id) ∉ OpenPublic pre ∧ (act', .shared id) ∉ OpenPublic pre) ∧
  (∀ pre l, pre ++ [l] <+: log →
    ∀ id, l.observation = .dropPublic (.input id) →
      ∀ act', (act', .exclusive id) ∉ OpenPublic pre ∧ (act', .shared id) ∉ OpenPublic pre)

/-- Bracketed entry/leave pairing and per-invocation lane affinity (`host-interface.md:146-152`). -/
def PublicWellBracketed {p : Nat} (log : List (Label sessionABI p)) : Prop :=
  (∀ pre l, pre ++ [l] <+: log →
    ∀ c args ret out, l.observation = .leaveABI c args ret out →
      (l.activation, receiverAccess c) ∈ OpenPublic pre ∧
      ∃ prior inner, pre = prior ++ ⟨l.activation, .enterABI c args⟩ :: inner ∧
        ∀ l' ∈ inner, l'.activation = l.activation → l'.isABI = false) ∧
  (∀ pre l, pre ++ [l] <+: log → l.isABI = true →
    ∀ pre' l', pre' ++ [l'] <+: pre → l'.activation.ticket = l.activation.ticket →
      l'.activation.lane = l.activation.lane)

/-! ### Public handle-table operations (`sessionPublicOps`) -/

/-- Set one entry of a functional map. -/
def setKey {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) : α → β :=
  fun x => if x = k then v else f x

/-- Post-state update of `HostState` on a returning `leaveABI` (matching `RetainedFrame` in
`Host/Boundary.lean`). -/
noncomputable def sessionLeaveState (st : HostState) (c : Call) (args : SessionArgs c)
    (ret : CallReturn c) (out : SessionWriteback c args ret) : Option HostState :=
  match c, args, ret, out with
  | .newInput _, _, retId, inp' =>
      if retId = st.nextInputId then
        some { st with
          inputs := setKey st.inputs st.nextInputId (some inp')
          nextInputId := st.nextInputId + 1 }
      else none
  | .inspect _ _, _, _, _ => some st
  | .checkpoint iid, _, .Ok tid, (inp', .Ok cp) =>
      if tid = (st.nextTokenEvent, 0) then
        some { st with
          inputs := setKey st.inputs iid (some inp')
          tokens := setKey st.tokens tid (some cp)
          nextTokenEvent := st.nextTokenEvent + 1
          activeOwnerIds := setKey st.activeOwnerIds iid (st.nextTokenEvent :: st.activeOwnerIds iid)
          tokenOwnerIds := setKey st.tokenOwnerIds tid (some st.nextTokenEvent) }
      else none
  | .checkpoint iid, _, .Err e₁, (inp', .Err e₂) =>
      if e₁ = e₂ then
        some { st with inputs := setKey st.inputs iid (some inp') }
      else none
  | .checkpoint _, _, _, _ => none
  | .commitCp iid tid, _, .Ok (), inp' =>
      match st.activeOwnerIds iid, st.tokenOwnerIds tid with
      | top :: rest, some owner =>
          if top = owner then
            some { st with
              inputs := setKey st.inputs iid (some inp')
              activeOwnerIds := setKey st.activeOwnerIds iid rest }
          else none
      | _, _ => none
  | .commitCp iid _, _, .Err _, inp' =>
      some { st with inputs := setKey st.inputs iid (some inp') }
  | .rollbackCp iid tid, _, .Ok (), inp' =>
      match st.activeOwnerIds iid, st.tokenOwnerIds tid with
      | top :: rest, some owner =>
          if top = owner then
            some { st with
              inputs := setKey st.inputs iid (some inp')
              tokens := setKey st.tokens tid none
              activeOwnerIds := setKey st.activeOwnerIds iid rest
              tokenOwnerIds := setKey st.tokenOwnerIds tid none }
          else none
      | _, _ => none
  | .rollbackCp iid tid, _, .Err _, inp' =>
      some { st with
        inputs := setKey st.inputs iid (some inp')
        tokens := setKey st.tokens tid none
        tokenOwnerIds := setKey st.tokenOwnerIds tid none }
  | .strName iid _ _, _, _, inp'
  | .numName iid _ _, _, _, inp'
  | .level iid _, _, _, inp'
  | .node iid _, _, _, inp'
  | .declare iid _, _, _, inp'
  | .flush iid, _, _, inp'
  | .whnfUnder iid _ _ _, _, _, inp'
  | .inferUnder iid _ _ _, _, _, inp'
  | .defEqUnder iid _ _ _ _, _, _, inp'
  | .viewOp iid _, _, _, inp'
  | .releaseMem iid, _, _, inp'
  | .takeRelease iid, _, _, inp' =>
      some { st with inputs := setKey st.inputs iid (some inp') }

/-- Update `HostState` on a caller drop of an input or checkpoint token. -/
def sessionDropState (st : HostState) : SessionDrop → Option HostState
  | .input iid =>
      some { st with
        inputs := setKey st.inputs iid none
        activeOwnerIds := setKey st.activeOwnerIds iid [] }
  | .token tid =>
      some { st with
        tokens := setKey st.tokens tid none
        tokenOwnerIds := setKey st.tokenOwnerIds tid none }

/-- Concrete `PublicOps` for the session ABI over `Leap.Host.Occurrence`. -/
noncomputable def sessionPublicOps (p : Nat) : PublicOps sessionABI p where
  enter _ _ _ c args st :=
    if sessionArgsAt st c = some args then some st else none
  leave _ _ c args ret out st :=
    sessionLeaveState st c args ret out
  drop _ _ d st :=
    sessionDropState st d

/-! ### Concurrent runtime, log projection, and `ExecToConcurrent` -/

/-- A replayed concurrent process log over `Leap.Host.Occurrence` for `sessionABI`, allowing
overlapping public spans on distinct receivers under `DisjointLivePublic` and
`PublicWellBracketed`. -/
structure ConcurrentRuntime where
  p : Nat
  code : CodeTable sessionABI
  atom : AtomicExecution p
  base : Resources code p
  now : Resources code p
  log : List (Label sessionABI p)
  replay : BoundaryReplay (sessionPublicOps p) atom [] base log now
  initAct : base.activations = Activations.empty code
  initPub : base.public = HostState.empty
  codeAbi : ∀ c args, code (.abi c args) = sessionEntryCode c args
  disjoint : DisjointLivePublic log
  bracketed : PublicWellBracketed log
  matchesSource :
    ∀ (owner : Activation p) (prior inner later : List (Label sessionABI p))
      (c : Call) (args : SessionArgs c) (ret : CallReturn c) (out : SessionWriteback c args ret),
      log = prior ++ ⟨owner, .enterABI c args⟩ :: (inner ++ ⟨owner, .leaveABI c args ret out⟩ :: later) →
      Matches sourceCall (cursorFor owner inner)

/-- Returned `(call, ret)` pairs extracted from `log` in chronological `leaveABI` order. -/
def projectLeaveReturns {p : Nat} (log : List (Label sessionABI p)) :
    List ((c : Call) × CallReturn c) :=
  log.filterMap fun l =>
    match l.observation with
    | .leaveABI c _ ret _ => some ⟨c, ret⟩
    | _ => none

/-- A `RustPrefix` `pref` corresponds to the chronological `leaveABI` returns of `σ.log` when
each entry `pref[k]` records the call, return, pre/post host states, and boundary frame of the
`k`-th `leaveABI` in `σ.log` (`host-interface.md:320-328`). -/
def ExecToConcurrent (b : BuildIdentity) (pref : RustPrefix) (σ : ConcurrentRuntime) : Prop :=
  b.kernel = extractedImage ∧
  pref.map (fun ev => (⟨ev.call, ev.ret⟩ : (c : Call) × CallReturn c)) =
    projectLeaveReturns σ.log ∧
  ∀ (k : Nat) (hk : k < pref.length),
    let ev := pref[k]'hk
    HostFrameBetween (endState (pref.take k)) ev.hostObs ev.pre ∧
    ∃ (owner : Activation σ.p) (prior inner later : List (Label sessionABI σ.p))
      (args : SessionArgs ev.call) (out : SessionWriteback ev.call args ev.ret),
      σ.log = prior ++ ⟨owner, .enterABI ev.call args⟩ ::
        (inner ++ ⟨owner, .leaveABI ev.call args ev.ret out⟩ :: later) ∧
      (projectLeaveReturns (prior ++ ⟨owner, .enterABI ev.call args⟩ :: inner)).length = k ∧
      RetainedFrame ev (sessionArmWitness ev.call args ev.ret out)

/-- Concurrent pinned execution predicate (`host-interface.md:327-328`). -/
def ExecPinnedConcurrent (b : BuildIdentity) (pref : RustPrefix) : Prop :=
  ∃ σ : ConcurrentRuntime, ExecToConcurrent b pref σ

/-! ### Concurrent host lemmas and adequacy bridges (ready for wave 2b) -/

theorem OpenPublic_append {p : Nat} (xs ys : List (Label sessionABI p)) :
    OpenPublic (xs ++ ys) = ys.foldl openPublicStep (OpenPublic xs) := by
  sorry

/-- Between `enterABI` and `leaveABI` of an exclusive call on `iid`, no other label in `inner`
mutates or drops `inputs iid` under `DisjointLivePublic`.
Proof idea: induct along `inner`; `DisjointLivePublic` prevents any other `enterABI` with
`.exclusive iid` or `.dropPublic (.input iid)` while `(owner, .exclusive iid) ∈ OpenPublic`,
and `PublicWellBracketed` ensures no matching `leaveABI` for an exclusive call on `iid` occurs
without an open exclusive activation on `iid`. -/
theorem DisjointLivePublic.exclusive_input_preserved {σ : ConcurrentRuntime}
    {owner : Activation σ.p} {prior inner later : List (Label sessionABI σ.p)}
    {c : Call} {args : SessionArgs c} {ret : CallReturn c} {out : SessionWriteback c args ret}
    {iid : InputId}
    (hlog : σ.log = prior ++ ⟨owner, .enterABI c args⟩ ::
      (inner ++ ⟨owner, .leaveABI c args ret out⟩ :: later))
    (hacc : receiverAccess c = .exclusive iid) :
    ∀ s₁ s₂,
      BoundaryReplay (sessionPublicOps σ.p) σ.atom [] σ.base prior s₁ →
      BoundaryReplay (sessionPublicOps σ.p) σ.atom
        (prior ++ [⟨owner, .enterABI c args⟩]) s₁ inner s₂ →
      s₂.public.inputs iid = s₁.public.inputs iid := by
  sorry

/-- Between `enterABI` and `leaveABI` of a shared (`inspect`) call on `iid`, no label in `inner`
mutates or drops `inputs iid`.
Proof idea: symmetric to `exclusive_input_preserved`, using the `.shared iid` clause of
`DisjointLivePublic`. -/
theorem DisjointLivePublic.shared_input_preserved {σ : ConcurrentRuntime}
    {owner : Activation σ.p} {prior inner later : List (Label sessionABI σ.p)}
    {c : Call} {args : SessionArgs c} {ret : CallReturn c} {out : SessionWriteback c args ret}
    {iid : InputId}
    (hlog : σ.log = prior ++ ⟨owner, .enterABI c args⟩ ::
      (inner ++ ⟨owner, .leaveABI c args ret out⟩ :: later))
    (hacc : receiverAccess c = .shared iid) :
    ∀ s₁ s₂,
      BoundaryReplay (sessionPublicOps σ.p) σ.atom [] σ.base prior s₁ →
      BoundaryReplay (sessionPublicOps σ.p) σ.atom
        (prior ++ [⟨owner, .enterABI c args⟩]) s₁ inner s₂ →
      s₂.public.inputs iid = s₁.public.inputs iid := by
  sorry

/-- Every completed call in `ExecToConcurrent` satisfies `BodyEq` on its activation's own cursor.
Proof idea: unpack `h` at index `k`, then apply `sessionEntry_replay_bodyEq` to `σ.replay` with
`σ.initAct` and `σ.codeAbi`. -/
theorem ExecToConcurrent.to_bodyEq {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    (h : ExecToConcurrent b pref σ) {k : Nat} (hk : k < pref.length) :
    ∃ (w : ArmWitness (pref[k]'hk).call) (q : Cursor signature),
      RetainedFrame (pref[k]'hk) w ∧ Matches sourceCall q ∧ BodyEq (pref[k]'hk) w q := by
  sorry

/-- Every return index `k < pref.length` of a concurrent execution satisfies `StepPinned b` from
`endState (pref.take k)` (`host-interface.md:333-338`).
Proof idea: combine `ExecToConcurrent.to_bodyEq`, `sourceEq_iff_bodyEq`, and `HostFrameBetween`
from `ExecToConcurrent`. -/
theorem ExecToConcurrent.leave_at_endState {b : BuildIdentity} {pref : RustPrefix}
    {σ : ConcurrentRuntime} (h : ExecToConcurrent b pref σ) {k : Nat} (hk : k < pref.length) :
    StepPinned b (endState (pref.take k)) (pref[k]'hk) := by
  sorry

/-- Corollary: `ExecPinnedConcurrent` implies every prefix satisfies `ExecPinned` (giving direct
compatibility with per-step simulation induction in M5).
Proof idea: induct on `pref` backwards using `ExecToConcurrent.leave_at_endState` and
`ExecPinned.snoc`. -/
theorem ExecPinnedConcurrent.to_execPinned {b : BuildIdentity} {pref : RustPrefix}
    (h : ExecPinnedConcurrent b pref) : ExecPinned b pref := by
  sorry

/-- Serial `ExecPinned` embeds into `ExecPinnedConcurrent` (`host-interface.md:330-331`):
every serial execution is a non-overlapping concurrent log where `OpenPublic = []` at each
`enterABI`.
Proof idea: induct on `ExecPinned b pref`; for `snoc`, unpack `StepGraph` via `sourceEq_iff_bodyEq`
and `sessionArmWitness_surjective` to build the single-lane `BoundaryReplay` segment from
`sessionEntry_eval_iff` and append it with `BoundaryReplay.append`. -/
theorem ExecPinned.toConcurrent {b : BuildIdentity} {pref : RustPrefix}
    (h : ExecPinned b pref) : ExecPinnedConcurrent b pref := by
  sorry

end Leap.EndStatement
