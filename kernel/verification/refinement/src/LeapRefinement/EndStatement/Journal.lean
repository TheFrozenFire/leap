module

public import LeapRefinement.EndStatement.Calls

/-!
# End statement §1.3: History fold (`Journal`) and compulsory observations (`observations`)

Transcribes `ideas/kernel-end-statement.md` §1.3 (`Occurrence`, `HistoryCut`, `Journal`, `Obs`,
`advance`, `scan`, `journal`, `observations`).
All definitions only — no proofs and no `sorry`.
-/

@[expose] public section

namespace Leap.EndStatement

open Aeneas Aeneas.Std

/-- Unique identity of a live installed row occurrence across epochs, rollbacks, and copies
(`ideas/kernel-end-statement.md` §2.1). -/
structure Occurrence where
  epoch      : InputId
  eventIdx   : Nat
  rowInBlock : Nat
  deriving DecidableEq, Repr

/-- Captured physical arena cells at a call boundary (`keys`, `levels`, `nodes`), returning
`none` outside the arena's extent (§2). -/
structure CapturedArenas where
  keys       : Nat → Option Kernel.env.NameKey
  levels     : Nat → Option Kernel.level_ast.Univ
  nodes      : Nat → Option Kernel.expr_ast.Node
  nameCount  : Nat
  levelCount : Nat
  nodeCount  : Nat

/-- Capture physical in-memory arena accessors from a live `Input`. -/
def captureArenas (inp : Kernel.parse.Input) : CapturedArenas where
  keys       := arenaCell inp.env.name_keys
  levels     := arenaCell inp.t.u.levels
  nodes      := arenaCell inp.t.scope.nodes
  nameCount  := arenaLen inp.env.name_keys
  levelCount := arenaLen inp.t.u.levels
  nodeCount  := arenaLen inp.t.scope.nodes

/-- Captured module-view state (routing, active module, partial-definition mask, generation)
at a call boundary or saved frame (§1.3). -/
structure CapturedView where
  currentModule   : Option U32
  viewGeneration  : U64
  partialMasked   : List (U32 × Kernel.env.Decl)
  visibleRouting  : U32 → U32
  isVisible       : U32 → Bool
  baseCount       : Nat

/-- Capture view metadata from a live `Input`. -/
def captureView (inp : Kernel.parse.Input) : CapturedView where
  currentModule  := inp.views.current
  viewGeneration := inp.views.generation
  partialMasked  := inp.views.partial_definitions.val.map fun d => (d.«name», d)
  visibleRouting := fun n => n
  isVisible      := fun _ => true
  baseCount      := inp.views.base.val

/-- Whether a submitted `Declaration` is safe (neither `unsafe_` nor `Partial`, and not
`MutualDefinitions`, which requires unsafe/partial flags). -/
def declSubmittedSafe : Kernel.declaration.Declaration → Bool
  | .Axiom _ unsafe_              => !unsafe_
  | .Definition _ _ _ .Safe       => true
  | .Definition _ _ _ _           => false
  | .Theorem _ _                  => true
  | .Opaque _ _ unsafe_           => !unsafe_
  | .Inductive blk                =>
    blk.types.val.all fun ind =>
      !ind.unsafe_ && ind.constructors.val.all fun ctor => !ctor.unsafe_
  | .Quotient _ _                 => true
  | .MutualDefinitions _ _        => false

/-- Expected primary member name handles of a submitted `Declaration` (in submission order,
excluding generated recursors which are recorded in the installed delta; `declaration.rs:138-163`). -/
def submittedPrimaryNames : Kernel.declaration.Declaration → List U32
  | .Axiom sig _            => [sig.«name»]
  | .Definition sig _ _ _   => [sig.«name»]
  | .Theorem sig _          => [sig.«name»]
  | .Opaque sig _ _         => [sig.«name»]
  | .Quotient sig _         => [sig.«name»]
  | .Inductive blk          =>
    blk.types.val.foldr (fun ind acc =>
      ind.signature.«name» :: (ind.constructors.val.map (·.signature.«name») ++ acc)) []
  | .MutualDefinitions defs _ =>
    defs.val.map (·.signature.«name»)

/-- Captured caller-supplied submission record at a fresh `declare` call (§1.3). -/
structure SubmittedBlock where
  eventIdx      : Nat
  decl          : Kernel.declaration.Declaration
  preArenas     : CapturedArenas
  view          : CapturedView
  expectedNames : List U32
  submittedSafe : Bool

/-- Actual post-call physical row delta (installed or modified rows in order, plus post-call
arenas; retains missing or extra rows faithfully rather than dropping submissions). -/
structure RowDelta where
  rows       : List (U32 × Kernel.env.Decl)
  removed    : List U32
  postArenas : CapturedArenas

/-- Combined captured submission and actual physical delta for one history step. -/
structure SubmittedRecord where
  epoch    : InputId
  captured : SubmittedBlock
  rows     : RowDelta

/-- Record of an external/internal byte acquisition (snapshot load, bootstrap load,
`snapshot::create` trusted export read, or `import_module_artifact`). -/
structure AcquisitionRecord where
  eventIdx      : Nat
  epoch         : InputId
  isBootstrap   : Bool
  isSection     : Bool
  isTrustedRead : Bool
  bytes         : ByteArray
  expectedHash  : Option Digest
  moduleSpec    : Option ModuleSpec
  exportPath    : Option String
  sections      : List (U32 × Digest)
  toolchain     : Option Digest
  delta         : RowDelta

/-- Ordered completed-history cut (`ideas/kernel-end-statement.md` §3.3):
fresh seed, loaded base, addition of a submitted block, or replayed artifact section. -/
inductive HistoryCut where
  | fresh    (i : InputId)
  | loaded   (b : AcquisitionRecord)
  | snoc     (h : HistoryCut) (ev : SubmittedRecord)
  | imported (h : HistoryCut) (acq : AcquisitionRecord)

/-- Append a list of submitted records in submission order onto a `HistoryCut`. -/
def HistoryCut.appendSubmitted (h : HistoryCut) : List SubmittedRecord → HistoryCut
  | []        => h
  | ev :: evs => (h.snoc ev).appendSubmitted evs

/-- Epoch (`InputId`) originating a `HistoryCut`. -/
def HistoryCut.epoch : HistoryCut → InputId
  | .fresh i        => i
  | .loaded b       => b.epoch
  | .snoc h _       => h.epoch
  | .imported h _   => h.epoch

/-- Query call kind for a query observation (§1.3 & §4.1). -/
inductive QueryKind where
  | whnf
  | infer
  | defEq
  deriving DecidableEq, Repr

/-- Return payload of a successful M3 query observation. -/
inductive QueryResultVal where
  | expr (h : U32)
  | flag (b : Bool)
  deriving DecidableEq, Repr

/-- Published cross-process byte product (emitted module section or renamed snapshot/bootstrap file),
retaining its exact producing cut independently of later caller rollback (§1.3 & §4.1). -/
structure PublishedProduct where
  eventIdx      : Nat
  isSection     : Bool
  isBootstrap   : Bool
  producingCut  : HistoryCut
  bytes         : ByteArray
  hash          : Option Digest
  destination   : Option String
  moduleSpec    : Option ModuleSpec
  sections      : List (U32 × Digest)
  toolchain     : Option Digest
  sourceArenas  : CapturedArenas

/-- Saved transaction frame in an `InputJournal` (§1.3): captures only journalled view data
and the physical cut at checkpoint open. -/
structure FrameState where
  tokenId        : TokenId
  ownerId        : Nat
  cut            : HistoryCut
  view           : CapturedView
  isPublication  : Bool
  isModule       : Bool
  capturedArenas : CapturedArenas
  capturedKeys   : List U32

/-- Journalled state of one live `Input` (`H` settled history, `Q` provisional suffix,
`frames` saved transaction stack, `failed` poison flag, installed key set, view & arenas). -/
structure InputJournal where
  iid            : InputId
  H              : HistoryCut
  Q              : List SubmittedRecord
  frames         : List FrameState
  failed         : Bool
  view           : CapturedView
  arenas         : CapturedArenas
  installedKeys  : List (U32 × Occurrence)

/-- Whole-session journal state across all live inputs and published products. -/
structure Journal where
  nextEvent         : Nat
  inputs            : InputId → Option InputJournal
  liveIds           : List InputId
  publishedProducts : List PublishedProduct

/-- Empty initial journal (`scan [] = (Journal.empty, [])`). -/
def Journal.empty : Journal where
  nextEvent         := 0
  inputs            := fun _ => none
  liveIds           := []
  publishedProducts := []

/-- Compulsory observations emitted by `scan` at every call boundary (`ideas/kernel-end-statement.md`
§1.3 table). Every entry is checked unconditionally by `PhysicalAt` and selectively by `ExactAt`. -/
inductive Obs where
  | boundary (eventIdx : Nat) (ev : CallEvent)
  | currentState (eventIdx : Nat) (iid : InputId) (H : HistoryCut) (Q : List SubmittedRecord)
      (failed : Bool) (view : CapturedView) (arenas : CapturedArenas)
      (installedKeys : List (U32 × Occurrence))
  | savedFrame (eventIdx : Nat) (iid : InputId) (frame : FrameState)
  | settledState (eventIdx : Nat) (iid : InputId) (H : HistoryCut)
      (view : CapturedView) (arenas : CapturedArenas)
  | retainedPrefix (eventIdx : Nat) (iid : InputId) (H : HistoryCut)
      (view : CapturedView) (arenas : CapturedArenas)
  | freshReceipt (eventIdx : Nat) (iid : InputId) (settledBase : HistoryCut)
      (predecessor : HistoryCut) (sub : SubmittedRecord)
  | duplicateReceipt (eventIdx : Nat) (iid : InputId) (H : HistoryCut)
      (decl : Kernel.declaration.Declaration) (existing : List Occurrence) (delta : RowDelta)
  | queryObs (eventIdx : Nat) (iid : InputId) (H : HistoryCut) (view : CapturedView)
      (kind : QueryKind) (params : List U32) (arg1 : U32) (arg2 : Option U32) (n : Usize)
      (result : QueryResultVal) (arenas : CapturedArenas)
  | productObs (eventIdx : Nat) (prod : PublishedProduct)
  | discrepancy (eventIdx : Nat) (reason : String)

/-- Current-state and saved-frame observations emitted at the end of every `scan` step (§1.3). -/
def current (s : Journal) : List Obs :=
  s.liveIds.foldr (fun iid acc =>
    match s.inputs iid with
    | none => acc
    | some ij =>
      Obs.currentState s.nextEvent iid ij.H ij.Q ij.failed ij.view ij.arenas ij.installedKeys ::
      (ij.frames.map (Obs.savedFrame s.nextEvent iid)) ++ acc) []

/-- Erase caller-dropped input IDs from a `Journal` before advancing the next call (§1.3). -/
def eraseDropped (s : Journal) (dropped : List InputId) : Journal where
  nextEvent := s.nextEvent
  inputs := fun iid => if iid ∈ dropped then none else s.inputs iid
  liveIds := s.liveIds.filter fun iid => !(dropped.contains iid)
  publishedProducts := s.publishedProducts

/-- Update one live `InputJournal` entry in `Journal`. -/
def Journal.setInput (s : Journal) (iid : InputId) (ij : InputJournal) : Journal where
  nextEvent := s.nextEvent
  inputs := fun j => if j = iid then some ij else s.inputs j
  liveIds := if s.liveIds.contains iid then s.liveIds else s.liveIds ++ [iid]
  publishedProducts := s.publishedProducts

/-- Record a newly published product in `Journal`. -/
def Journal.addProduct (s : Journal) (prod : PublishedProduct) : Journal where
  nextEvent := s.nextEvent
  inputs := s.inputs
  liveIds := s.liveIds
  publishedProducts := s.publishedProducts ++ [prod]

/-- Compute installed-key occurrences introduced by a fresh submission's expected primary names. -/
def freshOccurrences (epoch eventIdx : Nat) (names : List U32) : List (U32 × Occurrence) :=
  (names.zipIdx).map fun (n, k) => (n, { epoch, eventIdx, rowInBlock := k })

/-- Look up existing `Occurrence`s for a list of names in an `InputJournal`. -/
def lookupOccurrences (ij : InputJournal) (names : List U32) : List Occurrence :=
  names.filterMap fun n => (ij.installedKeys.find? fun p => p.1 == n).map Prod.snd

/-- Whether an `Input` is physically drained (computable `Bool` companion to `drained`). -/
def drainedBool (r : Kernel.parse.Input) : Bool :=
  !r.transaction_failed && r.jobs.val.isEmpty && r.pending.val.isEmpty

/-- Total journal transition `advance(s, e)` implementing every row of the §1.3 table
(`ideas/kernel-end-statement.md` lines 106–119). Produces a `discrepancy` observation on
missing IDs, incompatible frame effects, or missing mandatory post-state data. -/
def advance (s0 : Journal) (ev : CallEvent) : Journal × List Obs :=
  let idx := s0.nextEvent
  let s := { eraseDropped s0 ev.hostObs.droppedInputs with nextEvent := idx + 1 }
  match ev with
  | ⟨.newInput _, _, iid, post, _⟩ =>
    match post.inputs iid with
    | none => (s, [.discrepancy idx "newInput returned missing InputId in post-state"])
    | some inp =>
      let ij : InputJournal := {
        iid := iid
        H := .fresh iid
        Q := []
        frames := []
        failed := inp.transaction_failed
        view := captureView inp
        arenas := captureArenas inp
        installedKeys := []
      }
      (s.setInput iid ij, [])
  | ⟨.strName iid _ _, _, _, post, _⟩
  | ⟨.numName iid _ _, _, _, post, _⟩
  | ⟨.level iid _, _, _, post, _⟩
  | ⟨.node iid _, _, _, post, _⟩
  | ⟨.releaseMem iid, _, _, post, _⟩
  | ⟨.takeRelease iid, _, _, post, _⟩
  | ⟨.inspect iid _, _, _, post, _⟩ =>
    match s.inputs iid, post.inputs iid with
    | some ij, some inp =>
      (s.setInput iid { ij with
        failed := inp.transaction_failed
        view := captureView inp
        arenas := captureArenas inp }, [])
    | _, _ => (s, [.discrepancy idx "builder/inspect/memory call on missing InputId"])
  | ⟨.declare iid decl, pre, ret, post, obs⟩ =>
    match s.inputs iid, pre.inputs iid, post.inputs iid with
    | some ij, some preInp, some postInp =>
      let preArenas := captureArenas preInp
      let postArenas := captureArenas postInp
      let expected := submittedPrimaryNames decl
      let existing := lookupOccurrences ij expected
      let delta : RowDelta := {
        rows := obs.installedDelta,
        removed := obs.removedKeys,
        postArenas := postArenas
      }
      match ret with
      | .Ok () =>
        if existing.isEmpty then
          let sub : SubmittedBlock := {
            eventIdx := idx
            decl := decl
            preArenas := preArenas
            view := captureView preInp
            expectedNames := expected
            submittedSafe := declSubmittedSafe decl
          }
          let rec_ : SubmittedRecord := { epoch := iid, captured := sub, rows := delta }
          let pred := ij.H.appendSubmitted ij.Q
          let newKeys := freshOccurrences iid idx expected
          let ij' : InputJournal := {
            ij with
            Q := ij.Q ++ [rec_]
            failed := postInp.transaction_failed
            view := captureView postInp
            arenas := postArenas
            installedKeys := ij.installedKeys ++ newKeys
          }
          (s.setInput iid ij', [.freshReceipt idx iid ij.H pred rec_])
        else
          let ij' : InputJournal := {
            ij with
            failed := postInp.transaction_failed
            view := captureView postInp
            arenas := postArenas
          }
          (s.setInput iid ij', [.duplicateReceipt idx iid ij.H decl existing delta])
      | .Err _ =>
        let ij' : InputJournal := {
          ij with
          failed := postInp.transaction_failed
          view := captureView postInp
          arenas := postArenas
        }
        (s.setInput iid ij', [.retainedPrefix idx iid ij.H ij'.view postArenas])
    | _, _, _ => (s, [.discrepancy idx "declare on missing InputId"])
  | ⟨.flush iid, _, ret, post, _⟩ =>
    match s.inputs iid, post.inputs iid with
    | some ij, some postInp =>
      let postArenas := captureArenas postInp
      let postView := captureView postInp
      match ret with
      | .Ok () =>
        let H' := ij.H.appendSubmitted ij.Q
        let ij' : InputJournal := {
          ij with
          H := H', Q := [], failed := postInp.transaction_failed,
          view := postView, arenas := postArenas
        }
        (s.setInput iid ij', [.settledState idx iid H' postView postArenas])
      | .Err _ =>
        let ij' : InputJournal := {
          ij with
          failed := true, view := postView, arenas := postArenas
        }
        (s.setInput iid ij', [.retainedPrefix idx iid ij.H postView postArenas])
    | _, _ => (s, [.discrepancy idx "flush on missing InputId"])
  | ⟨.checkpoint iid, _, ret, post, _⟩ =>
    match s.inputs iid, post.inputs iid with
    | some ij, some postInp =>
      let postArenas := captureArenas postInp
      let postView := captureView postInp
      match ret with
      | .Ok tid =>
        let H' := ij.H.appendSubmitted ij.Q
        let ownerId := (post.activeOwnerIds iid).head?.getD idx
        let fr : FrameState := {
          tokenId := tid, ownerId := ownerId, cut := H', view := postView,
          isPublication := false, isModule := false,
          capturedArenas := postArenas,
          capturedKeys := ij.installedKeys.map Prod.fst
        }
        let ij' : InputJournal := {
          ij with
          H := H', Q := [], frames := fr :: ij.frames,
          failed := postInp.transaction_failed, view := postView, arenas := postArenas
        }
        (s.setInput iid ij', [.settledState idx iid H' postView postArenas])
      | .Err _ =>
        if drainedBool postInp then
          let H' := ij.H.appendSubmitted ij.Q
          let ij' : InputJournal := {
            ij with H := H', Q := [], failed := postInp.transaction_failed,
            view := postView, arenas := postArenas
          }
          (s.setInput iid ij', [.settledState idx iid H' postView postArenas])
        else
          let ij' : InputJournal := {
            ij with failed := postInp.transaction_failed, view := postView, arenas := postArenas
          }
          (s.setInput iid ij', [.retainedPrefix idx iid ij.H postView postArenas])
    | _, _ => (s, [.discrepancy idx "checkpoint on missing InputId"])
  | ⟨.commitCp iid tid, _, ret, post, _⟩ =>
    match s.inputs iid, post.inputs iid with
    | some ij, some postInp =>
      let postArenas := captureArenas postInp
      let postView := captureView postInp
      match ret with
      | .Ok () =>
        match ij.frames with
        | fr :: rest =>
          if fr.tokenId == tid then
            let H' := ij.H.appendSubmitted ij.Q
            let ij' : InputJournal := {
              ij with H := H', Q := [], frames := rest,
              failed := postInp.transaction_failed, view := postView, arenas := postArenas
            }
            (s.setInput iid ij', [.settledState idx iid H' postView postArenas])
          else
            (s, [.discrepancy idx "commitCp Ok did not match top saved frame token"])
        | [] => (s, [.discrepancy idx "commitCp Ok with empty frame stack"])
      | .Err _ =>
        let ij' : InputJournal := {
          ij with failed := postInp.transaction_failed, view := postView, arenas := postArenas
        }
        (s.setInput iid ij', [.retainedPrefix idx iid ij.H postView postArenas])
    | _, _ => (s, [.discrepancy idx "commitCp on missing InputId"])
  | ⟨.rollbackCp iid tid, _, ret, post, _⟩ =>
    match s.inputs iid, post.inputs iid with
    | some ij, some postInp =>
      let postArenas := captureArenas postInp
      let postView := captureView postInp
      match ret with
      | .Ok () =>
        match ij.frames with
        | fr :: rest =>
          if fr.tokenId == tid then
            let restoredKeys := ij.installedKeys.filter fun p => fr.capturedKeys.contains p.1
            let ij' : InputJournal := {
              ij with H := fr.cut, Q := [], frames := rest, failed := false,
              view := postView, arenas := postArenas, installedKeys := restoredKeys
            }
            (s.setInput iid ij', [.settledState idx iid fr.cut postView postArenas])
          else
            (s, [.discrepancy idx "rollbackCp Ok did not match top saved frame token"])
        | [] => (s, [.discrepancy idx "rollbackCp Ok with empty frame stack"])
      | .Err _ =>
        let ij' : InputJournal := {
          ij with failed := postInp.transaction_failed, view := postView, arenas := postArenas
        }
        (s.setInput iid ij', [.retainedPrefix idx iid ij.H postView postArenas])
    | _, _ => (s, [.discrepancy idx "rollbackCp on missing InputId"])
  | ⟨.whnfUnder iid params e n, _, ret, post, _⟩ =>
    match s.inputs iid, post.inputs iid with
    | some ij, some postInp =>
      let postArenas := captureArenas postInp
      let postView := captureView postInp
      match ret with
      | .Ok res =>
        let H' := ij.H.appendSubmitted ij.Q
        let ij' : InputJournal := {
          ij with H := H', Q := [], failed := postInp.transaction_failed,
          view := postView, arenas := postArenas
        }
        (s.setInput iid ij', [
          .settledState idx iid H' postView postArenas,
          .queryObs idx iid H' postView .whnf params e none n (.expr res) postArenas
        ])
      | .Err _ =>
        if drainedBool postInp then
          let H' := ij.H.appendSubmitted ij.Q
          let ij' : InputJournal := {
            ij with H := H', Q := [], failed := postInp.transaction_failed,
            view := postView, arenas := postArenas
          }
          (s.setInput iid ij', [.settledState idx iid H' postView postArenas])
        else
          let ij' : InputJournal := {
            ij with failed := postInp.transaction_failed, view := postView, arenas := postArenas
          }
          (s.setInput iid ij', [.retainedPrefix idx iid ij.H postView postArenas])
    | _, _ => (s, [.discrepancy idx "whnfUnder on missing InputId"])
  | ⟨.inferUnder iid params e n, _, ret, post, _⟩ =>
    match s.inputs iid, post.inputs iid with
    | some ij, some postInp =>
      let postArenas := captureArenas postInp
      let postView := captureView postInp
      match ret with
      | .Ok res =>
        let H' := ij.H.appendSubmitted ij.Q
        let ij' : InputJournal := {
          ij with H := H', Q := [], failed := postInp.transaction_failed,
          view := postView, arenas := postArenas
        }
        (s.setInput iid ij', [
          .settledState idx iid H' postView postArenas,
          .queryObs idx iid H' postView .infer params e none n (.expr res) postArenas
        ])
      | .Err _ =>
        if drainedBool postInp then
          let H' := ij.H.appendSubmitted ij.Q
          let ij' : InputJournal := {
            ij with H := H', Q := [], failed := postInp.transaction_failed,
            view := postView, arenas := postArenas
          }
          (s.setInput iid ij', [.settledState idx iid H' postView postArenas])
        else
          let ij' : InputJournal := {
            ij with failed := postInp.transaction_failed, view := postView, arenas := postArenas
          }
          (s.setInput iid ij', [.retainedPrefix idx iid ij.H postView postArenas])
    | _, _ => (s, [.discrepancy idx "inferUnder on missing InputId"])
  | ⟨.defEqUnder iid params a b n, _, ret, post, _⟩ =>
    match s.inputs iid, post.inputs iid with
    | some ij, some postInp =>
      let postArenas := captureArenas postInp
      let postView := captureView postInp
      match ret with
      | .Ok res =>
        let H' := ij.H.appendSubmitted ij.Q
        let ij' : InputJournal := {
          ij with H := H', Q := [], failed := postInp.transaction_failed,
          view := postView, arenas := postArenas
        }
        (s.setInput iid ij', [
          .settledState idx iid H' postView postArenas,
          .queryObs idx iid H' postView .defEq params a (some b) n (.flag res) postArenas
        ])
      | .Err _ =>
        if drainedBool postInp then
          let H' := ij.H.appendSubmitted ij.Q
          let ij' : InputJournal := {
            ij with H := H', Q := [], failed := postInp.transaction_failed,
            view := postView, arenas := postArenas
          }
          (s.setInput iid ij', [.settledState idx iid H' postView postArenas])
        else
          let ij' : InputJournal := {
            ij with failed := postInp.transaction_failed, view := postView, arenas := postArenas
          }
          (s.setInput iid ij', [.retainedPrefix idx iid ij.H postView postArenas])
    | _, _ => (s, [.discrepancy idx "defEqUnder on missing InputId"])
  | ⟨.viewOp iid _, _, _, post, _⟩ =>
    match s.inputs iid, post.inputs iid with
    | some ij, some postInp =>
      (s.setInput iid { ij with
        failed := postInp.transaction_failed,
        view := captureView postInp,
        arenas := captureArenas postInp }, [])
    | _, _ => (s, [.discrepancy idx "viewOp on missing InputId"])
  | ⟨.artifactOp iid op, _, ret, post, obs⟩ =>
    match s.inputs iid, post.inputs iid with
    | some ij, some postInp =>
      let postArenas := captureArenas postInp
      let postView := captureView postInp
      match op, ret with
      | .beginModuleArtifact _, .Ok tid =>
        let H' := ij.H.appendSubmitted ij.Q
        let pubFr : FrameState := {
          tokenId := (tid.1, 0), ownerId := tid.1, cut := H', view := ij.view,
          isPublication := true, isModule := false, capturedArenas := postArenas,
          capturedKeys := ij.installedKeys.map Prod.fst
        }
        let modFr : FrameState := {
          tokenId := (tid.1, 1), ownerId := tid.1 + 1, cut := H', view := postView,
          isPublication := false, isModule := true, capturedArenas := postArenas,
          capturedKeys := ij.installedKeys.map Prod.fst
        }
        let ij' : InputJournal := {
          ij with H := H', Q := [], frames := modFr :: pubFr :: ij.frames,
          failed := postInp.transaction_failed, view := postView, arenas := postArenas
        }
        (s.setInput iid ij', [.settledState idx iid H' postView postArenas])
      | .commitModuleArtifact tid modSpec _, .Ok sec =>
        match ij.frames with
        | modFr :: pubFr :: rest =>
          if modFr.isModule && pubFr.isPublication && pubFr.tokenId.1 == tid.1 then
            let H' := ij.H.appendSubmitted ij.Q
            let prod : PublishedProduct := {
              eventIdx := idx, isSection := true, isBootstrap := false,
              producingCut := H', bytes := sec.bytes, hash := some sec.hash,
              destination := none, moduleSpec := some modSpec,
              sections := [], toolchain := some modSpec.toolchain,
              sourceArenas := postArenas
            }
            let ij' : InputJournal := {
              ij with H := H', Q := [], frames := rest,
              failed := postInp.transaction_failed, view := postView, arenas := postArenas
            }
            ((s.setInput iid ij').addProduct prod, [
              .settledState idx iid H' postView postArenas,
              .productObs idx prod
            ])
          else
            (s, [.discrepancy idx "commitModuleArtifact Ok did not match top module+publication frames"])
        | _ => (s, [.discrepancy idx "commitModuleArtifact Ok without module+publication frames"])
      | .rollbackModuleArtifact tid, .Ok () =>
        match ij.frames with
        | modFr :: pubFr :: rest =>
          if modFr.isModule && pubFr.isPublication && pubFr.tokenId.1 == tid.1 then
            let restoredKeys := ij.installedKeys.filter fun p => pubFr.capturedKeys.contains p.1
            let ij' : InputJournal := {
              ij with H := pubFr.cut, Q := [], frames := rest, failed := false,
              view := postView, arenas := postArenas, installedKeys := restoredKeys
            }
            (s.setInput iid ij', [.settledState idx iid pubFr.cut postView postArenas])
          else
            (s, [.discrepancy idx "rollbackModuleArtifact Ok did not match top module+publication frames"])
        | _ => (s, [.discrepancy idx "rollbackModuleArtifact Ok without module+publication frames"])
      | .importModuleArtifact modSpec bytes expectedHash, .Ok _ =>
        let H0 := ij.H.appendSubmitted ij.Q
        let acq : AcquisitionRecord := {
          eventIdx := idx, epoch := iid, isBootstrap := false, isSection := true,
          isTrustedRead := false, bytes := bytes, expectedHash := some expectedHash,
          moduleSpec := some modSpec, exportPath := none, sections := [],
          toolchain := some modSpec.toolchain,
          delta := { rows := obs.installedDelta, removed := obs.removedKeys, postArenas := postArenas }
        }
        let H' := HistoryCut.imported H0 acq
        let ij' : InputJournal := {
          ij with H := H', Q := [], failed := postInp.transaction_failed,
          view := postView, arenas := postArenas
        }
        (s.setInput iid ij', [.settledState idx iid H' postView postArenas])
      | _, .Err _ =>
        let ij' : InputJournal := {
          ij with failed := postInp.transaction_failed, view := postView, arenas := postArenas
        }
        (s.setInput iid ij', [.retainedPrefix idx iid ij.H postView postArenas])
    | _, _ => (s, [.discrepancy idx "artifactOp on missing InputId"])
  | ⟨.snapshotOp op, _, ret, post, obs⟩ =>
    match op, ret with
    | .path _, _ => (s, [])
    | .create exportPath, _ =>
      match obs.publishedRename with
      | some ren =>
        let acq : AcquisitionRecord := {
          eventIdx := idx, epoch := post.nextInputId, isBootstrap := false, isSection := false,
          isTrustedRead := true, bytes := obs.fileBytesRead.getD ByteArray.empty,
          expectedHash := none, moduleSpec := none, exportPath := some exportPath,
          sections := [], toolchain := none,
          delta := { rows := obs.installedDelta, removed := obs.removedKeys, postArenas := {
            keys := fun _ => none, levels := fun _ => none, nodes := fun _ => none,
            nameCount := 0, levelCount := 0, nodeCount := 0 } }
        }
        let prod : PublishedProduct := {
          eventIdx := idx, isSection := false, isBootstrap := false,
          producingCut := .loaded acq, bytes := ren.bytes, hash := none,
          destination := some ren.destination, moduleSpec := none,
          sections := [], toolchain := none, sourceArenas := acq.delta.postArenas
        }
        (s.addProduct prod, [.productObs idx prod])
      | none => (s, [])
    | .write iid _, _ =>
      match s.inputs iid, obs.publishedRename with
      | some ij, some ren =>
        let prod : PublishedProduct := {
          eventIdx := idx, isSection := false, isBootstrap := false,
          producingCut := ij.H.appendSubmitted ij.Q, bytes := ren.bytes, hash := none,
          destination := some ren.destination, moduleSpec := none,
          sections := [], toolchain := none, sourceArenas := ij.arenas
        }
        (s.addProduct prod, [.productObs idx prod])
      | none, _ => (s, [.discrepancy idx "snapshot write on missing InputId"])
      | some _, none => (s, [])
    | .writeBootstrap iid _ sections toolchain, _ =>
      match s.inputs iid, obs.publishedRename with
      | some ij, some ren =>
        let prod : PublishedProduct := {
          eventIdx := idx, isSection := false, isBootstrap := true,
          producingCut := ij.H.appendSubmitted ij.Q, bytes := ren.bytes, hash := none,
          destination := some ren.destination, moduleSpec := none,
          sections := sections, toolchain := some toolchain, sourceArenas := ij.arenas
        }
        (s.addProduct prod, [.productObs idx prod])
      | none, _ => (s, [.discrepancy idx "snapshot writeBootstrap on missing InputId"])
      | some _, none => (s, [])
    | .load exportPath _, .ok iid =>
      match post.inputs iid with
      | none => (s, [.discrepancy idx "snapshot load returned missing InputId"])
      | some inp =>
        let arenas := captureArenas inp
        let acq : AcquisitionRecord := {
          eventIdx := idx, epoch := iid, isBootstrap := false, isSection := false,
          isTrustedRead := false, bytes := obs.fileBytesRead.getD ByteArray.empty,
          expectedHash := none, moduleSpec := none, exportPath := some exportPath,
          sections := [], toolchain := none, delta := { rows := obs.installedDelta, removed := obs.removedKeys, postArenas := arenas }
        }
        let ij : InputJournal := {
          iid := iid, H := .loaded acq, Q := [], frames := [],
          failed := inp.transaction_failed, view := captureView inp,
          arenas := arenas, installedKeys := []
        }
        (s.setInput iid ij, [.settledState idx iid (.loaded acq) ij.view arenas])
    | .loadMapped exportPath backing _, .ok iid =>
      match post.inputs iid with
      | none => (s, [.discrepancy idx "snapshot loadMapped returned missing InputId"])
      | some inp =>
        let arenas := captureArenas inp
        let acq : AcquisitionRecord := {
          eventIdx := idx, epoch := iid, isBootstrap := false, isSection := false,
          isTrustedRead := false, bytes := backing,
          expectedHash := none, moduleSpec := none, exportPath := some exportPath,
          sections := [], toolchain := none, delta := { rows := obs.installedDelta, removed := obs.removedKeys, postArenas := arenas }
        }
        let ij : InputJournal := {
          iid := iid, H := .loaded acq, Q := [], frames := [],
          failed := inp.transaction_failed, view := captureView inp,
          arenas := arenas, installedKeys := []
        }
        (s.setInput iid ij, [.settledState idx iid (.loaded acq) ij.view arenas])
    | .loadBootstrapMapped backing sections toolchain _, .ok iid =>
      match post.inputs iid with
      | none => (s, [.discrepancy idx "snapshot loadBootstrapMapped returned missing InputId"])
      | some inp =>
        let arenas := captureArenas inp
        let acq : AcquisitionRecord := {
          eventIdx := idx, epoch := iid, isBootstrap := true, isSection := false,
          isTrustedRead := false, bytes := backing,
          expectedHash := none, moduleSpec := none, exportPath := none,
          sections := sections, toolchain := some toolchain,
          delta := { rows := obs.installedDelta, removed := obs.removedKeys, postArenas := arenas }
        }
        let ij : InputJournal := {
          iid := iid, H := .loaded acq, Q := [], frames := [],
          failed := inp.transaction_failed, view := captureView inp,
          arenas := arenas, installedKeys := []
        }
        (s.setInput iid ij, [.settledState idx iid (.loaded acq) ij.view arenas])
    | .load _ _, .err _ | .loadMapped _ _ _, .err _ | .loadBootstrapMapped _ _ _ _, .err _ =>
      (s, [])

/-- Left-to-right fold `scan` implementing `scan [] = (empty, [])` and
`scan (p ++ [e]) = (s', os ++ [boundary e] ++ extra ++ current s')` (§1.3). -/
def scanAux (s : Journal) (os : List Obs) : RustPrefix → Journal × List Obs
  | [] => (s, os)
  | e :: rest =>
    let idx := s.nextEvent
    let (s', extra) := advance s e
    scanAux s' (os ++ [.boundary idx e] ++ extra ++ current s') rest

/-- Fold a concrete prefix `p` into its final `Journal` and list of compulsory observations (§1.3). -/
def scan (p : RustPrefix) : Journal × List Obs :=
  scanAux Journal.empty [] p

/-- Final journal state of a concrete prefix `p`. -/
def journal (p : RustPrefix) : Journal := (scan p).1

/-- Compulsory observations emitted across a concrete prefix `p`. -/
def observations (p : RustPrefix) : List Obs := (scan p).2

end Leap.EndStatement
