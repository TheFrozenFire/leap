import Layered.Stateful.Module
import Layered.Stateful.ModuleImport
import Layered.Stateful.StepSim
import LeapRefinement.Statement.Theorem
import LeapRefinement.Statement.ConsistencyBridge
import LeapRefinement.Host.Concurrent

/-!
# Milestone 6d multi-process DAG simulation outline (`Layered.Stateful.DagSim`)

Outlines M6d (`stateful-layer-m6.md` §§4.1–4.2) against the rank-based site order
`InvImage (· < ·) W.rank` over `Model.Module.Dag` (`DagTransition`, `dag_model_sound`):
1. M6 ABI/call/event/transcript surface (`AbiModuleArg`, `CallM6`, `EventM6`, `TranscriptM6`),
   `RunsM6` (`HostStateM6`, `HostObsM6`, `DrawOwner`, `WriteBootstrapBytes`, `LoadBootstrapStep`,
   `StepSessionM6`, `StepGraphM6`, `ExecPinnedM6`, `receiverAccessM6`, `held_owners_distinct`,
   `thaw_in_run`, `CallM6.entry`, `InventoryModeledM6`).
2. Open-checkpoint tracking (`OpenCp`, `cpStep`, `cpStackAt`, `OwnsModule`, `IsRollbackAtM6`,
   `RollsBackToM6`), rank-based causal wiring `DagWiring F`, `HasBlake3CollisionM6`, `ReadableM6`,
   `ReadableDag`, rank-terminating settled-declaration pass (`AcceptedStateM6`, `stepOwn`,
   `moduleDecls`, `freezeSite`, `acceptedDagState`, `acceptedDag`, `acceptedDagState_saved`),
   `DepClosedM6`, `QuotEqNameM6`, and `AnswerHoldsM6`.
3. Certified product registry (`CertSection`, `CertSnapshot`, `CertFrozen`, `CertReg`) and
   process-wide M6 host simulation invariant (`HostSimM6`).
4. Single-site DAG simulation lemmas (`dag_step_local`, `dag_step_import`,
   `dag_step_loadBootstrap`, `dag_step_thaw`) connecting `Layered.Stateful.Module` to
   `Model.DagTransition` and `Model.dag_transition_preserves`.
5. Well-founded strong induction along `W.wf` (`dag_trace_sim`), proved per-part consistency
   (`m6_depClosed_consistent`), and top-level assembly (`kernel_sound_dag`).
-/

namespace Layered.Stateful

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Statement Layered.Sim Layered.Check
  Layered.Session

/-! ### 1. M6 ABI/call surface, `RunsM6`, and `InventoryModeledM6` (`stateful-layer-m6.md` §4.1) -/

abbrev ModuleTokenId := Nat
abbrev FrozenId := Nat
abbrev IoError := core.io.error.Error

/-- A module argument at the Rust ABI boundary (`artifact/mod.rs:29-37`, `stateful-layer-m6.md`
§4.1): `partialAxioms` carries raw `(ownerModIdx, displayName)` handles. -/
structure AbiModuleArg where
  index : U32
  «name» : String
  toolchain : Model.Digest
  imports : List (U32 × Model.Digest)
  partialAxioms : List (U32 × U32)

/-- Raw M6 call alphabet extending `Call` (`stateful-layer-m6.md` §4.1). -/
inductive CallM6 where
  | session (c : Call)
  | newRoot (threads : NonZeroUsize)
  | nameNativeModule (iid : InputId) (modIdx : U32) («name» : String)
  | enterRootView (iid : InputId) (modIdx : U32) («name» : String)
      (imports : List U32) (partialAxioms : List (U32 × U32))
  | beginModuleArtifact (iid : InputId) (arg : AbiModuleArg)
  | commitModuleArtifact (iid : InputId) (cp : ModuleTokenId)
      (arg : AbiModuleArg) (prov : Model.Provenance)
  | rollbackModuleArtifact (iid : InputId) (cp : ModuleTokenId)
  | importModuleArtifact (iid : InputId) (arg : AbiModuleArg)
      (bytes : List UInt8) (hash : Model.Digest)
  | writeBootstrap (iid : InputId) (path : String)
      (secs : List (U32 × Model.Digest)) (tc : Model.Digest)
  | loadBootstrapMapped (bytes : List UInt8)
      (secs : List (U32 × Model.Digest)) (tc : Model.Digest) (threads : NonZeroUsize)
  | loadBootstrapMappedRoot (bytes : List UInt8)
      (secs : List (U32 × Model.Digest)) (tc : Model.Digest) (threads : NonZeroUsize)
  | freeze (iid : InputId)
  | thaw (fid : FrozenId) (threads : NonZeroUsize)

/-- Return type of each M6 call. -/
abbrev CallReturnM6 : CallM6 → Type
  | .session c => CallReturn c
  | .newRoot _ => InputId
  | .nameNativeModule .. => core.result.Result Unit KernelError
  | .enterRootView .. => core.result.Result Unit KernelError
  | .beginModuleArtifact .. => core.result.Result ModuleTokenId KernelError
  | .commitModuleArtifact .. => core.result.Result (List UInt8 × Model.Digest) KernelError
  | .rollbackModuleArtifact .. => core.result.Result Unit KernelError
  | .importModuleArtifact .. => core.result.Result Model.Provenance KernelError
  | .writeBootstrap .. => core.result.Result (List UInt8) IoError
  | .loadBootstrapMapped .. => core.result.Result InputId IoError
  | .loadBootstrapMappedRoot .. => core.result.Result InputId IoError
  | .freeze _ => core.result.Result FrozenId IoError
  | .thaw .. => InputId

structure EventM6 where
  call : CallM6
  ret : CallReturnM6 call

abbrev TranscriptM6 := List EventM6

def abiSlice {α : Type} (xs : List α) (h : xs.length ≤ Usize.max) : Slice α :=
  Slice.from xs h

def abiBytes (bs : List UInt8) (h : bs.length ≤ Usize.max) : Slice Std.U8 :=
  abiSlice (bs.map u8OfUInt8) (by simpa using h)

def abiDigest (d : Model.Digest) : Array Std.U8 32#usize :=
  Array.from (d.toArray.toList.map u8OfUInt8) (by simp)

def abiProvenance : Model.Provenance → parse.artifact.manifest.Provenance
  | .source => .Source
  | .standIn => .StandIn
  | .stockBootstrap => .StockBootstrap

def abiSections (secs : List (U32 × Model.Digest)) (h : secs.length ≤ Usize.max) :
    Slice (U32 × Array Std.U8 32#usize) :=
  abiSlice (secs.map fun (i, d) => (i, abiDigest d)) (by simpa using h)

def AbiModuleArg.AtABI (arg : AbiModuleArg) (raw : parse.artifact.Module) : Prop :=
  ∃ (hn : arg.name.toUTF8.size ≤ Usize.max)
    (hi : arg.imports.length ≤ Usize.max)
    (hm : arg.partialAxioms.length ≤ Usize.max),
    raw = {
      index := arg.index
      «name» := stringToStr arg.name hn
      toolchain := abiDigest arg.toolchain
      imports := abiSlice (arg.imports.map fun (i, d) => ⟨i, abiDigest d⟩) (by simpa using hi)
      partial_axioms := abiSlice arg.partialAxioms hm
    }

/-- M6 host state across normally returning calls (`stateful-layer-m6.md` §4.1):
ownership of both session and module checkpoints lives in the extracted `U64` data
(`Input.transaction` and `Checkpoint.owner`). -/
structure HostStateM6 where
  inputs : InputId → Option parse.Input
  nextInputId : InputId
  tokens : TokenId → Option parse.transaction.Checkpoint
  nextTokenEvent : Nat
  modTokens : ModuleTokenId → Option parse.artifact.ModuleCheckpoint
  nextModToken : ModuleTokenId
  frozens : FrozenId → Option (alloc.sync.Arc snapshot.thaw.Frozen)
  nextFrozenId : FrozenId
  nextOwner : U64
  limits : ThreadLimits

def HostStateM6.empty : HostStateM6 where
  inputs := fun _ => none
  nextInputId := 0
  tokens := fun _ => none
  nextTokenEvent := 0
  modTokens := fun _ => none
  nextModToken := 0
  frozens := fun _ => none
  nextFrozenId := 0
  nextOwner := 0#u64
  limits := { maxRecDepth := none, cancel := false }

/-- Caller-owned handle drops and thread-limit changes between M6 calls. -/
structure HostObsM6 where
  droppedInputs : List InputId
  droppedTokens : List TokenId
  droppedModTokens : List ModuleTokenId
  droppedFrozens : List FrozenId
  limitsBefore : ThreadLimits

def HostObsM6.apply (obs : HostObsM6) (st : HostStateM6) : HostStateM6 where
  inputs := fun i => if i ∈ obs.droppedInputs then none else st.inputs i
  nextInputId := st.nextInputId
  tokens := fun t => if t ∈ obs.droppedTokens then none else st.tokens t
  nextTokenEvent := st.nextTokenEvent
  modTokens := fun m => if m ∈ obs.droppedModTokens then none else st.modTokens m
  nextModToken := st.nextModToken
  frozens := fun f => if f ∈ obs.droppedFrozens then none else st.frozens f
  nextFrozenId := st.nextFrozenId
  nextOwner := st.nextOwner
  limits := obs.limitsBefore

def setFnM6 {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) : α → β :=
  fun x => if x = k then v else f x

def HostStateM6.allocInput (st : HostStateM6) (inp : parse.Input) : HostStateM6 :=
  { st with inputs := setFnM6 st.inputs st.nextInputId (some inp), nextInputId := st.nextInputId + 1 }

def HostStateM6.updateInput (st : HostStateM6) (iid : InputId) (inp : parse.Input) : HostStateM6 :=
  { st with inputs := setFnM6 st.inputs iid (some inp) }

def HostStateM6.dropInput (st : HostStateM6) (iid : InputId) : HostStateM6 :=
  { st with inputs := setFnM6 st.inputs iid none }

def HostStateM6.allocToken (st : HostStateM6) (cp : parse.transaction.Checkpoint) : HostStateM6 :=
  { st with
    tokens := setFnM6 st.tokens (st.nextTokenEvent, 0) (some cp)
    nextTokenEvent := st.nextTokenEvent + 1 }

def HostStateM6.dropToken (st : HostStateM6) (tid : TokenId) : HostStateM6 :=
  { st with tokens := setFnM6 st.tokens tid none }

def HostStateM6.allocModToken (st : HostStateM6) (cp : parse.artifact.ModuleCheckpoint) :
    HostStateM6 :=
  { st with modTokens := setFnM6 st.modTokens st.nextModToken (some cp), nextModToken := st.nextModToken + 1 }

def HostStateM6.dropModToken (st : HostStateM6) (cp : ModuleTokenId) : HostStateM6 :=
  { st with modTokens := setFnM6 st.modTokens cp none }

def HostStateM6.allocFrozen (st : HostStateM6) (fr : alloc.sync.Arc snapshot.thaw.Frozen) :
    HostStateM6 :=
  { st with frozens := setFnM6 st.frozens st.nextFrozenId (some fr), nextFrozenId := st.nextFrozenId + 1 }

/-- One atomic draw from `CHECKPOINTS` (`parse/transaction.rs:8-14`, `stateful-layer-m6.md` §4.1):
returns `none` at `U64.max`, otherwise `some (c + 1)` and advances the counter. -/
def DrawOwner (c : U64) (ans : Option U64) (c' : U64) : Prop :=
  if c.val = U64.max then ans = none ∧ c' = c
  else
    let next : U64 := ⟨BitVec.ofNat 64 (c.val + 1)⟩
    ans = some next ∧ c' = next

/-- Host draw-contract bridge for paired artifact checkpoint draws (`beginModuleArtifactDraw` /
`importModuleArtifactDraw`): two consecutive `DrawOwner` steps from `c` with `ctr ≤ c.val`
supply the exact strict-ordering premise `hdraws` of `begin_module_artifact_sim`,
`import_open_module_artifact_sim`, `import_hashed_artifact_sim`, `import_realizes`, and
`import_module_artifact_sim`. -/
theorem drawOwner_pair_strict {c mid c' : U64} {draw₁ draw₂ : Option U64} {ctr : Nat}
    (hctr : ctr ≤ c.val)
    (hd₁ : DrawOwner c draw₁ mid) (hd₂ : DrawOwner mid draw₂ c') :
    (∀ o₁, draw₁ = some o₁ → ctr < o₁.val) ∧
    (∀ o₁ o₂, draw₁ = some o₁ → draw₂ = some o₂ → o₁.val < o₂.val) := by
  unfold DrawOwner at hd₁ hd₂
  constructor
  · intro o₁ ho₁
    split at hd₁
    · rcases hd₁ with ⟨rfl, _⟩; cases ho₁
    · rcases hd₁ with ⟨hd₁Eq, _⟩
      injection hd₁Eq with hEq
      subst hEq
      have hlt : c.val < U64.max := Nat.lt_of_le_of_ne c.hBounds.2 (by assumption)
      have hmod : (c.val + 1) % 2 ^ 64 = c.val + 1 := Nat.mod_eq_of_lt (by unfold U64.max at hlt; omega)
      show ctr < (BitVec.ofNat 64 (c.val + 1)).toNat
      rw [BitVec.toNat_ofNat, hmod]
      omega
  · intro o₁ o₂ ho₁ ho₂
    split at hd₁
    · rcases hd₁ with ⟨rfl, _⟩; cases ho₁
    · rcases hd₁ with ⟨hd₁Eq, rfl⟩
      injection hd₁Eq with hEq₁
      subst hEq₁
      split at hd₂
      · rcases hd₂ with ⟨rfl, _⟩; cases ho₂
      · rcases hd₂ with ⟨hd₂Eq, _⟩
        injection hd₂Eq with hEq₂
        subst hEq₂
        have hlt₂ : mid.val < U64.max := Nat.lt_of_le_of_ne mid.hBounds.2 (by assumption)
        have hmod₂ : (mid.val + 1) % 2 ^ 64 = mid.val + 1 :=
          Nat.mod_eq_of_lt (by unfold U64.max at hlt₂; omega)
        show mid.val < (BitVec.ofNat 64 (mid.val + 1)).toNat
        rw [BitVec.toNat_ofNat, hmod₂]
        omega

/-- Generated-core bridge for `checkpointCore` (`Host/Generated.lean:113-127, 858-859`): decomposes
`(Host.Generated.checkpointCore inp).core q = .ok ((r, inp'), rest)` into `(flushCore inp).core q`
producing `(flushRet, inp1)` and remaining cursor `q₁`, plus on `flushRet = .Ok ()` a recorded
`.draw_parse_transaction_Input_checkpoint` reply `drawAns` at the head of `q₁` and
`parse.transaction.Input.checkpoint_after_flush inp1 drawAns = .ok (r, inp')` (under
`CursorContractsOK q`; the host's draw contract supplies `∀ o, drawAns = some o → ctr < o.val`).
M6 artifact cores (`beginModuleArtifactCore` / `importModuleArtifactCore`, once generated in
`Host/Generated.lean`) decompose analogously into `flushCore` + two recorded
`.draw_parse_transaction_Input_checkpoint` replies (`draw₁`, `draw₂`) feeding
`openModuleArtifactDraw`. -/
theorem checkpointCore_to_checkpoint_after_flush {inp inp' : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result parse.transaction.Checkpoint (error_ast.Error error.Diagnostic)}
    {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hrep : RepM inp k g ctr)
    (hq : Leap.Host.Transfer.CursorContractsOK q)
    (hcore : (Leap.Host.Generated.checkpointCore inp).core q = .ok ((r, inp'), rest)) :
    ∃ flushRet inp1 q₁,
      (Leap.Host.Generated.flushCore inp).core q = .ok ((flushRet, inp1), q₁) ∧
      match flushRet with
      | .Err e => r = .Err e ∧ inp' = inp1 ∧ q₁ = rest
      | .Ok () =>
          ∃ a drawAns ticket q₂,
            parse.transaction.CHECKPOINTS = .ok a ∧
            q₁ = ⟨.draw_parse_transaction_Input_checkpoint, a, drawAns, ticket⟩ :: q₂ ∧
            parse.transaction.Input.checkpoint_after_flush inp1 drawAns = .ok (r, inp') := by
  sorry

/-- What an `Ok bytes` return of `snapshot::write_bootstrap` produces (`snapshot.rs:49-58, 102-114`),
parameterized over an arbitrary 10-bit `PtrEqReplies` record `r` via `Layered.Check.encodeReply r`
(covering runs that answer two `Arc::ptr_eq` calls on equal images differently; the extracted
`snapshot.encode.encode` call is included by `Layered.Check.encode_eq_some_reply`). -/
def WriteBootstrapBytes (inp : parse.Input) (secs : List (U32 × Model.Digest))
    (tc : Model.Digest) (bytes : List UInt8) : Prop :=
  ∃ (hsecs : secs.length ≤ Usize.max) (reg : alloc.vec.Vec Std.U8)
    (hreg : reg.val.length ≤ Usize.max) (r : Layered.Check.PtrEqReplies)
    (ioErr : IoError) (buf : ByteBuf),
    parse.Input.ensure_quiescent inp = .ok (.Ok ()) ∧
    parse.artifact.io.bootstrap.encode_bootstrap_registry
      inp (abiSections secs hsecs) (abiDigest tc) = .ok (.Ok reg) ∧
    Layered.Check.encodeReply r (ByteBuf.writeInst ioErr) (ByteBuf.seekInst ioErr)
      inp (Slice.from reg.val hreg) (0#u64, 0#u64) ByteBuf.empty = .ok (.Ok buf) ∧
    bytes = buf.bytes

/-- What `snapshot::load_bootstrap_mapped{,_root}` runs (`snapshot.rs:118-145`). -/
def LoadBootstrapStep (isRoot : Bool) (backing : Backing) (secs : List (U32 × Model.Digest))
    (tc : Model.Digest) (threads : NonZeroUsize)
    (res : core.result.Result parse.Input IoError) : Prop :=
  ∃ (hsecs : secs.length ≤ Usize.max),
    (if isRoot then snapshot.load_bootstrap_mapped_root
     else snapshot.load_bootstrap_mapped)
      backing (abiSections secs hsecs) (abiDigest tc) threads = .ok res

structure CallEventM6 where
  call : CallM6
  pre : HostStateM6
  ret : CallReturnM6 call
  post : HostStateM6
  hostObs : HostObsM6

/-- The 14 non-checkpoint session calls lifted to `HostStateM6` (`stateful-layer-m6.md` §4.1),
preserving `tokens`, `nextTokenEvent`, `modTokens`, `nextModToken`, `frozens`, `nextFrozenId`,
and `nextOwner`. -/
def StepSessionNonCpM6 (c : Call) (pre : HostStateM6) (ret : CallReturn c) (post : HostStateM6) :
    Prop :=
  match c, ret with
  | .newInput threads, retId =>
      ∃ inp', parse.Input.new threads = .ok inp' ∧ retId = pre.nextInputId ∧
        post = pre.allocInput inp'
  | .strName iid pfx s, h =>
      ∃ inp inp' (hs : s.toUTF8.size ≤ Usize.max),
        pre.inputs iid = some inp ∧
        parse.Input.str_name inp pfx (stringToStr s hs) = .ok (h, inp') ∧
        post = pre.updateInput iid inp'
  | .numName iid pfx k, h =>
      ∃ inp inp', pre.inputs iid = some inp ∧
        parse.Input.num_name inp pfx k = .ok (h, inp') ∧
        post = pre.updateInput iid inp'
  | .level iid u, h =>
      ∃ inp inp', pre.inputs iid = some inp ∧
        parse.Input.level inp u = .ok (h, inp') ∧
        post = pre.updateInput iid inp'
  | .node iid e, h =>
      ∃ inp inp', pre.inputs iid = some inp ∧
        parse.Input.node inp e = .ok (h, inp') ∧
        post = pre.updateInput iid inp'
  | .declare iid d, r =>
      ∃ inp inp', pre.inputs iid = some inp ∧
        declaration.Input.declare inp d = .ok (r, inp') ∧
        post = pre.updateInput iid inp'
  | .flush iid, r =>
      ∃ inp inp', pre.inputs iid = some inp ∧
        parse.Input.flush inp = .ok (r, inp') ∧
        post = pre.updateInput iid inp'
  | .whnfUnder iid ps e n, r =>
      ∃ inp inp' (hp : ps.length ≤ Usize.max), pre.inputs iid = some inp ∧
        parse.query.Input.whnf_under inp (listToVec ps hp) e n = .ok (r, inp') ∧
        post = pre.updateInput iid inp'
  | .inferUnder iid ps e n, r =>
      ∃ inp inp' (hp : ps.length ≤ Usize.max), pre.inputs iid = some inp ∧
        parse.query.Input.infer_under inp (listToVec ps hp) e n = .ok (r, inp') ∧
        post = pre.updateInput iid inp'
  | .defEqUnder iid ps a b n, r =>
      ∃ inp inp' (hp : ps.length ≤ Usize.max), pre.inputs iid = some inp ∧
        parse.query.Input.is_def_eq_under inp (listToVec ps hp) a b n = .ok (r, inp') ∧
        post = pre.updateInput iid inp'
  | .inspect iid op, r =>
      ∃ inp, pre.inputs iid = some inp ∧ op.run inp = .ok r ∧ post = pre
  | .viewOp iid op, r =>
      ∃ inp inp', pre.inputs iid = some inp ∧ op.run inp = .ok (r, inp') ∧
        post = pre.updateInput iid inp'
  | .releaseMem iid, r =>
      ∃ inp inp', pre.inputs iid = some inp ∧
        parse.Input.release_checking_memory inp = .ok (r, inp') ∧
        post = pre.updateInput iid inp'
  | .takeRelease iid, r =>
      ∃ inp inp', pre.inputs iid = some inp ∧
        parse.Input.take_large_checking_release inp = .ok (r, inp') ∧
        post = pre.updateInput iid inp'
  | _, _ => False

/-- All 17 session calls on `HostStateM6` (`stateful-layer-m6.md` §4.1): checkpoint ownership is
read directly from `Input.transaction` and `Checkpoint.owner`, with `checkpoint` draw-explicit. -/
def StepSessionM6 (c : Call) (pre : HostStateM6) (ret : CallReturn c) (post : HostStateM6) : Prop :=
  match c, ret with
  | .checkpoint iid, ret =>
      ∃ inp inp1 flushRet,
        pre.inputs iid = some inp ∧
        parse.Input.flush inp = .ok (flushRet, inp1) ∧
        match flushRet with
        | .Err e =>
            ret = .Err e ∧ post = pre.updateInput iid inp1
        | .Ok () =>
            ∃ drawAns nextOwner' inp' rawRet,
              DrawOwner pre.nextOwner drawAns nextOwner' ∧
              parse.transaction.Input.checkpoint_after_flush inp1 drawAns = .ok (rawRet, inp') ∧
              match rawRet with
              | .Ok cp =>
                  ret = .Ok (pre.nextTokenEvent, 0) ∧
                  post = { (pre.updateInput iid inp').allocToken cp with nextOwner := nextOwner' }
              | .Err e =>
                  ret = .Err e ∧
                  post = { pre.updateInput iid inp' with nextOwner := nextOwner' }
  | .commitCp iid tid, ret =>
      ∃ inp inp' cp,
        pre.inputs iid = some inp ∧
        pre.tokens tid = some cp ∧
        parse.transaction.Input.commit_checkpoint inp cp = .ok (ret, inp') ∧
        post = pre.updateInput iid inp'
  | .rollbackCp iid tid, ret =>
      ∃ inp inp' cp,
        pre.inputs iid = some inp ∧
        pre.tokens tid = some cp ∧
        parse.transaction.Input.rollback inp cp = .ok (ret, inp') ∧
        post = (pre.updateInput iid inp').dropToken tid
  | c, ret => StepSessionNonCpM6 c pre ret post

/-- One normally returning M6 step (`stateful-layer-m6.md` §4.1). -/
def StepGraphM6 (st : HostStateM6) (ev : CallEventM6) : Prop :=
  ev.pre = ev.hostObs.apply st ∧
  match ev with
  | ⟨.session c, pre, ret, post, _⟩ =>
      StepSessionM6 c pre ret post
  | ⟨.newRoot threads, pre, ret, post, _⟩ =>
      ∃ inp',
        parse.Input.new_root threads = .ok inp' ∧
        ret = pre.nextInputId ∧
        post = pre.allocInput inp'
  | ⟨.nameNativeModule iid idx nm, pre, ret, post, _⟩ =>
      ∃ inp inp' (hn : nm.toUTF8.size ≤ Usize.max),
        pre.inputs iid = some inp ∧
        parse.views.Input.name_native_module inp idx (stringToStr nm hn) = .ok (ret, inp') ∧
        post = pre.updateInput iid inp'
  | ⟨.enterRootView iid idx nm imports mask, pre, ret, post, _⟩ =>
      ∃ inp inp' (hn : nm.toUTF8.size ≤ Usize.max)
        (hi : imports.length ≤ Usize.max) (hm : mask.length ≤ Usize.max),
        pre.inputs iid = some inp ∧
        parse.views.Input.enter_root_view inp idx (stringToStr nm hn)
          (abiSlice imports hi) (abiSlice mask hm) = .ok (ret, inp') ∧
        post = pre.updateInput iid inp'
  | ⟨.beginModuleArtifact iid arg, pre, ret, post, _⟩ =>
      ∃ inp inp' rawArg draw₁ draw₂ midOwner nextOwner' rawRet,
        pre.inputs iid = some inp ∧
        arg.AtABI rawArg ∧
        DrawOwner pre.nextOwner draw₁ midOwner ∧
        DrawOwner midOwner draw₂ nextOwner' ∧
        beginModuleArtifactDraw draw₁ draw₂ inp rawArg = .ok (rawRet, inp') ∧
        match rawRet with
        | .Ok rawCp =>
            ret = .Ok pre.nextModToken ∧
            post = { (pre.updateInput iid inp').allocModToken rawCp with nextOwner := nextOwner' }
        | .Err e =>
            ret = .Err e ∧
            post = { pre.updateInput iid inp' with nextOwner := nextOwner' }
  | ⟨.commitModuleArtifact iid cp arg prov, pre, ret, post, _⟩ =>
      ∃ inp inp' rawCp rawArg rawRet,
        pre.inputs iid = some inp ∧
        pre.modTokens cp = some rawCp ∧
        arg.AtABI rawArg ∧
        parse.artifact.io.Input.commit_module_artifact
          inp rawCp rawArg (abiProvenance prov) = .ok (rawRet, inp') ∧
        post = (pre.updateInput iid inp').dropModToken cp ∧
        match rawRet with
        | .Ok sec => ret = .Ok (bytesOfU8List sec.bytes.val, digestOfArray sec.hash)
        | .Err e => ret = .Err e
  | ⟨.rollbackModuleArtifact iid cp, pre, ret, post, _⟩ =>
      ∃ inp inp' rawCp,
        pre.inputs iid = some inp ∧
        pre.modTokens cp = some rawCp ∧
        parse.artifact.Input.rollback_module_artifact inp rawCp = .ok (ret, inp') ∧
        post = (pre.updateInput iid inp').dropModToken cp
  | ⟨.importModuleArtifact iid arg bytes hash, pre, ret, post, _⟩ =>
      ∃ inp inp' rawArg (hb : bytes.length ≤ Usize.max) draw₁ draw₂ midOwner nextOwner' rawRet,
        pre.inputs iid = some inp ∧
        arg.AtABI rawArg ∧
        DrawOwner pre.nextOwner draw₁ midOwner ∧
        DrawOwner midOwner draw₂ nextOwner' ∧
        importModuleArtifactDraw draw₁ draw₂
          inp rawArg (abiBytes bytes hb) (abiDigest hash) = .ok (rawRet, inp') ∧
        post = { pre.updateInput iid inp' with nextOwner := nextOwner' } ∧
        match rawRet with
        | .Ok p => ret = .Ok (provenanceOfRaw p)
        | .Err e => ret = .Err e
  | ⟨.writeBootstrap iid _path secs tc, pre, ret, post, _⟩ =>
      ∃ inp,
        pre.inputs iid = some inp ∧
        post = pre ∧
        match ret with
        | .Ok bytes => WriteBootstrapBytes inp secs tc bytes
        | .Err _ => True
  | ⟨.loadBootstrapMapped bytes secs tc threads, pre, ret, post, _⟩ =>
      ∃ backing rawRet,
        BackingBytes backing bytes ∧
        LoadBootstrapStep false backing secs tc threads rawRet ∧
        match rawRet with
        | .Ok inp' => ret = .Ok pre.nextInputId ∧ post = pre.allocInput inp'
        | .Err e => ret = .Err e ∧ post = pre
  | ⟨.loadBootstrapMappedRoot bytes secs tc threads, pre, ret, post, _⟩ =>
      ∃ backing rawRet,
        BackingBytes backing bytes ∧
        LoadBootstrapStep true backing secs tc threads rawRet ∧
        match rawRet with
        | .Ok inp' => ret = .Ok pre.nextInputId ∧ post = pre.allocInput inp'
        | .Err e => ret = .Err e ∧ post = pre
  | ⟨.freeze iid, pre, ret, post, _⟩ =>
      ∃ inp rawRet,
        pre.inputs iid = some inp ∧
        snapshot.thaw.freeze inp = .ok rawRet ∧
        match rawRet with
        | .Ok arcFr =>
            ret = .Ok pre.nextFrozenId ∧
            post = (pre.dropInput iid).allocFrozen arcFr
        | .Err (e, inp') =>
            ret = .Err e ∧
            post = pre.updateInput iid inp'
  | ⟨.thaw fid threads, pre, ret, post, _⟩ =>
      ∃ arcFr inp',
        pre.frozens fid = some arcFr ∧
        snapshot.thaw.thaw arcFr threads = .ok inp' ∧
        ret = pre.nextInputId ∧
        post = pre.allocInput inp'

def endStateM6 (p : List CallEventM6) : HostStateM6 :=
  match p.getLast? with
  | none => HostStateM6.empty
  | some ev => ev.post

/-- Serial step-graph prefix pinned to build `b` (`stateful-layer-m6.md` §4.1). -/
inductive ExecPinnedM6 (b : BuildIdentity) : List CallEventM6 → Prop where
  | nil : b.kernel = extractedImage → ExecPinnedM6 b ([] : List _)
  | snoc : ExecPinnedM6 b p → StepGraphM6 (endStateM6 p) ev → ExecPinnedM6 b (p ++ [ev])

/-- Rust aliasing discipline for concurrent overlapping M6 spans (`stateful-layer-m6.md` §4.1). -/
def receiverAccessM6 : CallM6 → ReceiverAccess
  | .session c => receiverAccess c
  | .newRoot _ | .loadBootstrapMapped .. | .loadBootstrapMappedRoot .. | .thaw .. => .none
  | .writeBootstrap iid .. => .shared iid
  | .nameNativeModule iid .. | .enterRootView iid .. | .beginModuleArtifact iid _
  | .commitModuleArtifact iid .. | .rollbackModuleArtifact iid _ | .importModuleArtifact iid ..
  | .freeze iid => .exclusive iid

/-- M6 execution predicate over `ExecPinnedM6` (`stateful-layer-m6.md` §4.1). -/
def RunsM6 (b : BuildIdentity) (tr : TranscriptM6) : Prop :=
  b.kernel = extractedImage ∧
  ∃ p, ExecPinnedM6 b p ∧ tr = p.map fun ev => ⟨ev.call, ev.ret⟩

/-- The owners of checkpoints the caller currently holds in `st`. -/
def heldOwners (st : HostStateM6) (o : U64) : Prop :=
  (∃ tid cp, st.tokens tid = some cp ∧ cp.owner = o) ∨
  (∃ m mcp, st.modTokens m = some mcp ∧ (mcp.publication.owner = o ∨ mcp.module.owner = o))

/-- Distinctness and `nextOwner` bound of all held checkpoint owners along `ExecPinnedM6`
(`stateful-layer-m6.md` §4.1). -/
theorem held_owners_distinct {b p} (hrun : ExecPinnedM6 b p) :
    let st := endStateM6 p
    (∀ t₁ t₂ c₁ c₂, st.tokens t₁ = some c₁ → st.tokens t₂ = some c₂ → c₁.owner = c₂.owner → t₁ = t₂) ∧
    (∀ m₁ m₂ c₁ c₂, st.modTokens m₁ = some c₁ → st.modTokens m₂ = some c₂ →
       (c₁.publication.owner = c₂.publication.owner ∨ c₁.module.owner = c₂.module.owner ∨
        c₁.publication.owner = c₂.module.owner) → m₁ = m₂) ∧
    (∀ m c, st.modTokens m = some c → c.publication.owner ≠ c.module.owner) ∧
    (∀ t c m mc, st.tokens t = some c → st.modTokens m = some mc →
       c.owner ≠ mc.publication.owner ∧ c.owner ≠ mc.module.owner) ∧
    (∀ o, heldOwners st o → o.val ≤ st.nextOwner.val) ∧
    (∀ iid inp o, st.inputs iid = some inp → inp.transaction = some o → o.val ≤ st.nextOwner.val) := by
  sorry

/-- Every `thaw` in a run cites a unique earlier `Ok` `freeze` in the same run. -/
theorem thaw_in_run {b tr i fid threads iid'} (hrun : RunsM6 b tr)
    (hi : tr[i]? = some (⟨.thaw fid threads, iid'⟩ : EventM6)) :
    ∃ j iidF, j < i ∧ tr[j]? = some (⟨.freeze iidF, .Ok fid⟩ : EventM6) ∧
      ∀ j' iidF', tr[j']? = some (⟨.freeze iidF', .Ok fid⟩ : EventM6) → j' = j ∧ iidF' = iidF := by
  sorry

/-- The ABI entry a `CallM6` invokes (`stateful-layer-m6.md` §4.1). -/
def CallM6.entry : CallM6 → AbiEntry
  | .session c => c.entry
  | .newRoot _ => .inputNewRoot
  | .nameNativeModule .. => .nameNativeModule
  | .enterRootView .. => .enterRootView
  | .beginModuleArtifact .. => .beginModuleArtifact
  | .commitModuleArtifact .. => .commitModuleArtifact
  | .rollbackModuleArtifact .. => .rollbackModuleArtifact
  | .importModuleArtifact .. => .importModuleArtifact
  | .writeBootstrap .. => .snapshotWriteBootstrap
  | .loadBootstrapMapped .. => .snapshotLoadBootstrapMapped
  | .loadBootstrapMappedRoot .. => .snapshotLoadBootstrapMappedRoot
  | .freeze _ => .snapshotFreeze
  | .thaw .. => .snapshotThaw

/-- Every `leap-kernel` entry point invoked by either consumer of build `b` is modeled by `CallM6`,
except the stateless ABI-fingerprint helper `snapshot::path`. -/
def InventoryModeledM6 (b : BuildIdentity) : Prop :=
  ∀ e, e ∈ b.elaborator.inventory ∨ e ∈ b.cli.inventory →
    e = .snapshotPath ∨ ∃ c : CallM6, c.entry = e

def CallM6.targetInput : CallM6 → Option InputId
  | .session c => Leap.Statement.Call.targetInput c
  | .newRoot _ | .loadBootstrapMapped .. | .loadBootstrapMappedRoot .. | .thaw .. => none
  | .nameNativeModule iid .. | .enterRootView iid .. | .beginModuleArtifact iid _
  | .commitModuleArtifact iid .. | .rollbackModuleArtifact iid _ | .importModuleArtifact iid ..
  | .writeBootstrap iid .. | .freeze iid => some iid

def EventM6.input? (ev : EventM6) : Option InputId :=
  match ev.call, ev.ret with
  | .session (.newInput _), iid => some iid
  | .newRoot _, iid => some iid
  | .thaw _ _, iid => some iid
  | .loadBootstrapMapped .., .Ok iid => some iid
  | .loadBootstrapMappedRoot .., .Ok iid => some iid
  | c, _ => c.targetInput

/-! ### 2. Open checkpoints, rollbacks, rank-based `DagWiring`, `ReadableDag`, and `acceptedDag` -/

/-- Open checkpoints tracked from a single run's transcript (`stateful-layer-m6.md` §4.1). -/
inductive OpenCp where
  | session (tid : TokenId)
  | modOuter (cp : ModuleTokenId)
  | modInner (cp : ModuleTokenId)
  deriving DecidableEq

/-- Effect of one event on the open checkpoint stack of `iid`, innermost first. -/
def cpStep (iid : InputId) (ev : EventM6) (s : List OpenCp) : List OpenCp :=
  if ev.input? ≠ some iid then s else
  match ev.call, ev.ret with
  | .session (.checkpoint _), .Ok tid => .session tid :: s
  | .session (.commitCp _ tid), .Ok () | .session (.rollbackCp _ tid), .Ok () =>
      match s with
      | .session t :: rest => if t = tid then rest else s
      | _ => s
  | .beginModuleArtifact _ _, .Ok cp => .modInner cp :: .modOuter cp :: s
  | .commitModuleArtifact _ cp _ _, _ | .rollbackModuleArtifact _ cp, .Ok () =>
      match s with
      | .modInner a :: .modOuter b :: rest => if a = cp ∧ b = cp then rest else s
      | _ => s
  | .thaw _ _, _ | .loadBootstrapMapped .., .Ok _ | .loadBootstrapMappedRoot .., .Ok _ => []
  | _, _ => s

def cpStackAt (tr : TranscriptM6) (i : Nat) (iid : InputId) : List OpenCp :=
  (tr.take i).foldl (fun s ev => cpStep iid ev s) ([] : List _)

/-- Before event `i`, `cp` is the innermost open checkpoint of `iid`. -/
def OwnsModule (tr : TranscriptM6) (i : Nat) (iid : InputId) (cp : ModuleTokenId) : Prop :=
  ∃ rest, cpStackAt tr i iid = .modInner cp :: .modOuter cp :: rest

/-- All section byte vectors emitted by `Ok` `commitModuleArtifact` events across `F`. -/
def emittedSectionsM6 (F : List TranscriptM6) : List (List UInt8) :=
  F.flatMap fun tr => tr.filterMap fun ev =>
    match ev.call, ev.ret with
    | .commitModuleArtifact .., .Ok (bytes, _) => some bytes
    | _, _ => none

/-- Explicit BLAKE3 collision between two distinct module sections written by runs in `F`. -/
def HasBlake3CollisionM6 (F : List TranscriptM6) : Prop :=
  ∃ s₁ ∈ emittedSectionsM6 F, ∃ s₂ ∈ emittedSectionsM6 F,
    s₁ ≠ s₂ ∧ blake3M6 s₁ = blake3M6 s₂

theorem hasBlake3CollisionM6_iff_not_noHashCollision (F : List TranscriptM6) :
    HasBlake3CollisionM6 F ↔ ¬ Model.NoHashCollision blake3M6 (emittedSectionsM6 F) := by
  unfold HasBlake3CollisionM6 Model.NoHashCollision
  constructor
  · rintro ⟨s₁, h₁, s₂, h₂, hne, hEq⟩ hnc
    exact hne (hnc s₁ h₁ s₂ h₂ hEq)
  · intro h
    push Not at h
    obtain ⟨s₁, h₁, s₂, h₂, hEq, hne⟩ := h
    exact ⟨s₁, h₁, s₂, h₂, hne, hEq⟩

/-- Rank-based causal wiring of a finite acyclic family `F` (`stateful-layer-m6.md` §4.1):
`rank` increases strictly along every step of every run and along every import or snapshot edge,
covering concurrent processes sharing a cache or artifact store. -/
structure DagWiring (F : List TranscriptM6) where
  rank : Model.DagSite → Nat
  rankStep : ∀ r s, rank ⟨r, s⟩ < rank ⟨r, s + 1⟩
  importSrc : Model.DagSite → Option Model.DagSite
  snapshotSrc : Model.DagSite → Option Model.DagSite
  acyclic : ∀ s t, (importSrc s = some t ∨ snapshotSrc s = some t) → rank t < rank s
  importMatch : ∀ (k i : Nat) (trK : TranscriptM6) (iid : InputId)
      (arg : AbiModuleArg) (bytes : List UInt8) (hash : Model.Digest) (prov : Model.Provenance),
      F[k]? = some trK →
      trK[i]? = some (⟨.importModuleArtifact iid arg bytes hash, .Ok prov⟩ : EventM6) →
      ∃ (t : Model.DagSite) (trJ : TranscriptM6) (iidJ : InputId) (cpJ : ModuleTokenId)
        (argJ : AbiModuleArg) (provJ : Model.Provenance),
        importSrc ⟨k, i⟩ = some t ∧ F[t.run]? = some trJ ∧
        trJ[t.step]? = some (⟨.commitModuleArtifact iidJ cpJ argJ provJ, .Ok (bytes, hash)⟩ : EventM6)
  snapshotMatch : ∀ (k i : Nat) (trK : TranscriptM6) (ev : EventM6)
      (bytes : List UInt8) (secsL : List (U32 × Model.Digest))
      (tcL : Model.Digest) (threads : NonZeroUsize) (iid' : InputId),
      F[k]? = some trK → trK[i]? = some ev →
      (ev = ⟨.loadBootstrapMapped bytes secsL tcL threads, .Ok iid'⟩ ∨
       ev = ⟨.loadBootstrapMappedRoot bytes secsL tcL threads, .Ok iid'⟩) →
      ∃ (t : Model.DagSite) (trJ : TranscriptM6) (iidJ : InputId) (pathJ : String)
        (secsW : List (U32 × Model.Digest)) (tcW : Model.Digest),
        snapshotSrc ⟨k, i⟩ = some t ∧ F[t.run]? = some trJ ∧
        trJ[t.step]? = some (⟨.writeBootstrap iidJ pathJ secsW tcW, .Ok bytes⟩ : EventM6)

/-- Whether event `i` of `tr` rolls back its input: an `Ok` session rollback, an `Ok` module
rollback, or a refused commit of the innermost open module (`OwnsModule tr i iid cp`). -/
def IsRollbackAtM6 (tr : TranscriptM6) (i : Nat) : Prop :=
  ∃ ev, tr[i]? = some ev ∧
    ((∃ iid tid, ev = ⟨.session (.rollbackCp iid tid), .Ok ()⟩) ∨
     (∃ iid cp, ev = ⟨.rollbackModuleArtifact iid cp, .Ok ()⟩) ∨
     (∃ iid cp M prov e, ev = ⟨.commitModuleArtifact iid cp M prov, .Err e⟩ ∧
        OwnsModule tr i iid cp))

/-- Event `i` returns its input to the state before event `j`, which opened the checkpoint. -/
def RollsBackToM6 (tr : TranscriptM6) (i j : Nat) : Prop :=
  ∃ ev, tr[i]? = some ev ∧
    ((∃ iid tid, ev = ⟨.session (.rollbackCp iid tid), .Ok ()⟩ ∧
        tr[j]? = some (⟨.session (.checkpoint iid), .Ok tid⟩ : EventM6)) ∨
     (∃ iid cp M,
        (ev = ⟨.rollbackModuleArtifact iid cp, .Ok ()⟩ ∨
         ∃ M' prov e, ev = ⟨.commitModuleArtifact iid cp M' prov, .Err e⟩ ∧
            OwnsModule tr i iid cp) ∧
        tr[j]? = some (⟨.beginModuleArtifact iid M, .Ok cp⟩ : EventM6)))

def NoRollbackBetweenM6 (tr : TranscriptM6) (iid : InputId) (i₀ i : Nat) : Prop :=
  ∀ (k : Nat) (ev : EventM6), i₀ ≤ k → k < i →
    tr[k]? = some ev → ev.input? = some iid → ¬ IsRollbackAtM6 tr k

def SinceLastRollbackM6 (tr : TranscriptM6) (iid : InputId) (j i : Nat) : Prop :=
  NoRollbackBetweenM6 tr iid (j + 1) i

/-- Single-run `ReadableM6` (`stateful-layer-m6.md` §4.1). -/
structure ReadableM6 (tr : TranscriptM6) (ms : Nat → InputId → Meaning) : Prop where
  base : ∀ i iid, (ms i iid).name 0#u32 = some .anonymous ∧ (ms i iid).level 0#u32 = some .zero
  built : ∀ (i : Nat) (c : Call) (r : CallReturn c),
    tr[i]? = some (⟨.session c, r⟩ : EventM6) → BuilderAgrees (ms i) ⟨c, r⟩ (ms (i + 1))
  inspected : ∀ (i : Nat) (c : Call) (r : CallReturn c),
    tr[i]? = some (⟨.session c, r⟩ : EventM6) → InspectionAgrees (ms (i + 1)) ⟨c, r⟩
  named : ∀ (i : Nat) (iid : InputId) (op : ViewCallOp) (n : U32),
    tr[i]? = some (⟨.session (.viewOp iid op), n⟩ : EventM6) → ((ms (i + 1) iid).name n).isSome
  kept : ∀ (i : Nat) (ev : EventM6) (iid : InputId), tr[i]? = some ev →
    (ev.input? ≠ some iid ∨ ¬ IsRollbackAtM6 tr i) → ms i iid ≤ ms (i + 1) iid
  otherInput : ∀ (i : Nat) (ev : EventM6) (iid : InputId), tr[i]? = some ev →
    ev.input? ≠ some iid → ms (i + 1) iid = ms i iid
  restored : ∀ (i j : Nat) (ev : EventM6) (iid : InputId), tr[i]? = some ev →
    ev.input? = some iid → RollsBackToM6 tr i j → ms (i + 1) iid = ms j iid
  declared : ∀ (i : Nat) (iid : InputId) (raw : declaration.Declaration),
    tr[i]? = some (⟨.session (.declare iid raw), .Ok ()⟩ : EventM6) →
    ((ms i iid).readDecl raw).isSome

/-- Strict site order induced by a rank-based `DagWiring`. -/
def DagWiring.lt {F : List TranscriptM6} (W : DagWiring F) : Model.DagSite → Model.DagSite → Prop :=
  InvImage (· < ·) W.rank

theorem DagWiring.wf {F : List TranscriptM6} (W : DagWiring F) : WellFounded W.lt :=
  InvImage.wf W.rank Nat.lt_wfRel.wf

theorem DagWiring.runMono {F : List TranscriptM6} (W : DagWiring F) (r s₁ s₂ : Nat)
    (h : s₁ < s₂) : W.lt ⟨r, s₁⟩ ⟨r, s₂⟩ := by
  induction s₂ with
  | zero => exact False.elim (Nat.not_lt_zero s₁ h)
  | succ s₂ ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · exact Nat.lt_trans (ih hlt) (W.rankStep r s₂)
    · exact W.rankStep r s₁

/-- Family-wide `ReadableDag`: `ReadableM6` per run, plus exact handle-meaning inheritance across
`thaw` and `loadBootstrapMapped{,Root}`. -/
structure ReadableDag (F : List TranscriptM6) (W : DagWiring F)
    (ms : Nat → Nat → InputId → Meaning) : Prop where
  perRun : ∀ (k : Nat) (tr : TranscriptM6), F[k]? = some tr → ReadableM6 tr (ms k)
  thawInherits : ∀ (k i j : Nat) (tr : TranscriptM6) (fid : FrozenId)
      (threads : NonZeroUsize) (iidF iid' : InputId),
      F[k]? = some tr → j < i →
      tr[j]? = some (⟨.freeze iidF, .Ok fid⟩ : EventM6) →
      tr[i]? = some (⟨.thaw fid threads, iid'⟩ : EventM6) →
      ms k (i + 1) iid' = ms k j iidF
  loadInherits : ∀ (k i : Nat) (trK : TranscriptM6) (ev : EventM6)
      (bytes : List UInt8) (secsL secsW : List (U32 × Model.Digest))
      (tcL tcW : Model.Digest) (threads : NonZeroUsize) (iid' : InputId)
      (t : Model.DagSite) (trJ : TranscriptM6) (iidJ : InputId) (pathJ : String),
      F[k]? = some trK → trK[i]? = some ev →
      (ev = ⟨.loadBootstrapMapped bytes secsL tcL threads, .Ok iid'⟩ ∨
       ev = ⟨.loadBootstrapMappedRoot bytes secsL tcL threads, .Ok iid'⟩) →
      W.snapshotSrc ⟨k, i⟩ = some t → F[t.run]? = some trJ →
      trJ[t.step]? = some (⟨.writeBootstrap iidJ pathJ secsW tcW, .Ok bytes⟩ : EventM6) →
      ms k (i + 1) iid' = ms t.run t.step iidJ

/-- State of the transcript pass for one input (`stateful-layer-m6.md` §4.1). -/
structure AcceptedStateM6 where
  decls : List (Model.Decl × Bool)
  saved : List (OpenCp × List (Model.Decl × Bool))

def AcceptedStateM6.settle (st : AcceptedStateM6) : AcceptedStateM6 :=
  { st with decls := st.decls.map fun (d, _) => (d, true) }

def AcceptedStateM6.inherit (st : AcceptedStateM6) : AcceptedStateM6 :=
  { st.settle with saved := [] }

/-- Effect on `st` of an event of its own input needing nothing of the family. -/
def stepOwn (m : Meaning) (ev : EventM6) (st : AcceptedStateM6) : AcceptedStateM6 :=
  match ev.call, ev.ret with
  | .session (.declare _ raw), .Ok () =>
      match m.readDecl raw with
      | none => st
      | some d =>
          let existing := st.decls.flatMap fun (d', _) => Model.Decl.primaryNames d'
          if (Model.Decl.primaryNames d).all (· ∈ existing) then st
          else { st with decls := st.decls ++ [(d, false)] }
  | .session (.flush _), .Ok ()
  | .session (.whnfUnder _ _ _ _), .Ok _
  | .session (.inferUnder _ _ _ _), .Ok _
  | .session (.defEqUnder _ _ _ _ _), .Ok _
  | .writeBootstrap _ _ _ _, .Ok _ => st.settle
  | .session (.checkpoint _), .Ok tid =>
      let s := st.settle
      { s with saved := (.session tid, s.decls) :: s.saved }
  | .session (.commitCp _ tid), .Ok () =>
      match st.saved with
      | (.session t, _) :: rest => if t = tid then { st.settle with saved := rest } else st
      | _ => st
  | .session (.rollbackCp _ tid), .Ok () =>
      match st.saved with
      | (.session t, snap) :: rest => if t = tid then ⟨snap, rest⟩ else st
      | _ => st
  | .beginModuleArtifact _ _, .Ok cp =>
      let s := st.settle
      { s with saved := (.modInner cp, s.decls) :: (.modOuter cp, s.decls) :: s.saved }
  | .commitModuleArtifact _ cp _ _, .Ok _ =>
      match st.saved with
      | (.modInner a, _) :: (.modOuter b, _) :: rest =>
          if a = cp ∧ b = cp then { st.settle with saved := rest } else st
      | _ => st
  | .commitModuleArtifact _ cp _ _, .Err _ | .rollbackModuleArtifact _ cp, .Ok () =>
      match st.saved with
      | (.modInner a, _) :: (.modOuter b, snap) :: rest =>
          if a = cp ∧ b = cp then ⟨snap, rest⟩ else st
      | _ => st
  | _, _ => st

/-- Declarations a module commit publishes from its input's state before the commit event. -/
def moduleDecls (stBefore : AcceptedStateM6) (cp : ModuleTokenId) : List Model.Decl :=
  match stBefore.saved with
  | (.modInner a, _) :: (.modOuter b, snap) :: _ =>
      if a = cp ∧ b = cp then (stBefore.decls.drop snap.length).map (·.1) else ([] : List _)
  | _ => []

/-- The `freeze` of `tr` before event `i` that returned `fid`: its index `< i` and its input. -/
def freezeSite (tr : TranscriptM6) (i : Nat) (fid : FrozenId) : Option (Nat × InputId) :=
  (List.range i).findSome? fun j =>
    match tr[j]? with
    | some ⟨.freeze iidF, .Ok f⟩ => if f = fid then some (j, iidF) else none
    | _ => none

theorem freezeSite_lt {tr : TranscriptM6} {i : Nat} {fid : FrozenId} {j : Nat} {iidF : InputId}
    (h : freezeSite tr i fid = some (j, iidF)) : j < i := by
  unfold freezeSite at h
  obtain ⟨j', hj', hval⟩ := List.exists_of_findSome?_eq_some h
  have hjlt : j' < i := List.mem_range.mp hj'
  cases hget : tr[j']? with
  | none => simp [hget] at hval
  | some ev =>
    rcases ev with ⟨c, r⟩
    cases c <;> simp [hget] at hval
    case freeze iid0 =>
      cases r <;> simp at hval
      case Ok f =>
        obtain ⟨_, rfl, _⟩ := hval
        exact hjlt

/-- Settled-declaration state of input `iid` of run `k` after the first `i` events of that run,
defined by well-founded recursion on `W.rank ⟨k, i⟩` (`stateful-layer-m6.md` §4.1). -/
def acceptedDagState (F : List TranscriptM6) (W : DagWiring F)
    (ms : Nat → Nat → InputId → Meaning) (importRen : Model.DagSite → Model.Renaming)
    (k i : Nat) (iid : InputId) : AcceptedStateM6 :=
  match i with
  | 0 => ⟨[], []⟩
  | i + 1 =>
    let st := acceptedDagState F W ms importRen k i iid
    match (F[k]?).bind (·[i]?) with
    | none => st
    | some ev =>
      if ev.input? ≠ some iid then st else
      match ev.call, ev.ret with
      | .thaw fid _, _ =>
          match hfr : (F[k]?).bind (freezeSite · i fid) with
          | some (j, iidF) =>
              have hlt : j < i := by
                cases hfk : F[k]? with
                | none => simp [hfk] at hfr
                | some tr => simp [hfk] at hfr; exact freezeSite_lt hfr
              (acceptedDagState F W ms importRen k j iidF).inherit
          | none => ⟨[], []⟩
      | .loadBootstrapMapped .., .Ok _ | .loadBootstrapMappedRoot .., .Ok _ =>
          match hsrc : W.snapshotSrc ⟨k, i⟩ with
          | some t =>
              match (F[t.run]?).bind (·[t.step]?) with
              | some ⟨.writeBootstrap iidW _ _ _, .Ok _⟩ =>
                  (acceptedDagState F W ms importRen t.run t.step iidW).inherit
              | _ => ⟨[], []⟩
          | none => ⟨[], []⟩
      | .importModuleArtifact _ _ _ _, .Ok _ =>
          match hsrc : W.importSrc ⟨k, i⟩ with
          | some t =>
              match (F[t.run]?).bind (·[t.step]?) with
              | some ⟨.commitModuleArtifact iidW cp _ _, .Ok _⟩ =>
                  let src := acceptedDagState F W ms importRen t.run t.step iidW
                  let new := (moduleDecls src cp).map fun d => (d.rename (importRen ⟨k, i⟩), true)
                  { st.settle with decls := st.settle.decls ++ new }
              | _ => st
          | none => st
      | _, _ => stepOwn (ms k i iid) ev st
termination_by W.rank ⟨k, i⟩
decreasing_by
  all_goals first
    | exact W.rankStep k i
    | exact Nat.lt_trans (W.runMono k _ i hlt) (W.rankStep k i)
    | exact Nat.lt_trans (W.acyclic ⟨k, i⟩ t (Or.inr hsrc)) (W.rankStep k i)
    | exact Nat.lt_trans (W.acyclic ⟨k, i⟩ t (Or.inl hsrc)) (W.rankStep k i)

/-- Settled-declaration pass over an acyclic M6 family `F` wired under `W : DagWiring F`. -/
def acceptedDag (F : List TranscriptM6) (W : DagWiring F)
    (ms : Nat → Nat → InputId → Meaning) (importRen : Model.DagSite → Model.Renaming)
    (k i : Nat) (iid : InputId) : List Model.Decl :=
  ((acceptedDagState F W ms importRen k i iid).decls.filter (·.2)).map (·.1)

/-- The saved checkpoints of `acceptedDagState` agree with `cpStackAt` on every transcript. -/
theorem acceptedDagState_saved (F : List TranscriptM6) (W : DagWiring F)
    (ms : Nat → Nat → InputId → Meaning) (importRen : Model.DagSite → Model.Renaming)
    (k i : Nat) (iid : InputId) (tr : TranscriptM6) (h : F[k]? = some tr) :
    (acceptedDagState F W ms importRen k i iid).saved.map (·.1) = cpStackAt tr i iid := by
  sorry

/-- `DepClosed` lifted to M6: a quotient type brings every inductive declaration of `Eq` or a copy
of `Eq` into `ds'` (`stateful-layer-m6.md` §4.1). -/
def DepClosedM6 (ds ds' : List Model.Decl) : Prop :=
  DepClosed ds ds' ∧
  ((∃ s, Model.Decl.quotient s .type ∈ ds') →
    ∀ d₀ ∈ ds, (∃ ps types t, d₀ = .inductive ps types ∧ t ∈ types ∧ IsEqName t.sig.name) →
      d₀ ∈ ds')

/-- M6 answer specification extending `InspectAnswerHolds` / `QueryAnswerHolds`. -/
def AnswerHoldsM6 {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (ρ : Roles E)
    (ds : List Model.Decl) (m : Meaning) (ev : EventM6) : Prop :=
  match ev.call, ev.ret with
  | .commitModuleArtifact .., .Ok (bytes, hash) => hash = blake3M6 bytes
  | .session c, r =>
      InspectAnswerHolds E ρ ds m ⟨c, r⟩ ∧ QueryAnswerHolds E ρ m ⟨c, r⟩
  | _, _ => True

/-! ### 3. Lockstep (`AcceptedSyncM6`, `ModelEventSimM6`), site-linked `CertReg`, and `HostSimM6` -/

/-- Lockstep invariant between `k : Model.KM` and `st : AcceptedStateM6` (M6 analogue of
`TraceSim.AcceptedSync`, matching `acceptedDag` to `Model.checkedPrefix k.toK.entries`). -/
structure AcceptedSyncM6 (k : Model.KM) (st : AcceptedStateM6) : Prop where
  declsEq : st.decls.map Prod.fst = k.toK.entries.map (·.decl)
  settledPrefix : ∀ (j : Nat) (p : Model.Decl × Bool), st.decls[j]? = some p →
    (p.2 = true ↔ j < settledCount st.decls)
  settledLeChecked : settledCount st.decls ≤ (Model.checkedPrefix k.toK.entries).length
  savedLen : st.saved.length = k.marks.length
  savedAt : ∀ (r : Nat) (hr : r < k.marks.length),
    let mk := k.marks[r]'hr
    let sv := st.saved[r]'(savedLen ▸ hr)
    (match mk.kind, sv.1 with
      | .session, .session _ => True
      | .modOuter, .modOuter _ => True
      | .modInner, .modInner _ => True
      | _, _ => False) ∧
    sv.2.map Prod.fst = (k.toK.entries.take mk.len).map (·.decl) ∧
    (∀ p ∈ sv.2, p.2 = true) ∧
    mk.len ≤ (Model.checkedPrefix k.toK.entries).length

/-- Per-event simulation agreement for `EventM6` at site `⟨runIdx, i⟩` on input `iid`
(extending `TraceSim.ModelEventSim` to M6 module, bootstrap, and freeze/thaw events, and handling
`.session (.declare _ _), .Err _` directly so an import root's unpoisoned `sessionRefusedBefore`
refusal is permitted alongside `declareRefused`). -/
def ModelEventSimM6 (ms : Nat → Nat → InputId → Meaning)
    (importRen : Model.DagSite → Model.Renaming)
    (runIdx i : Nat) (iid : InputId) (ev : EventM6)
    (k k' : Model.KM) : Prop :=
  if ev.input? ≠ some iid then
    k' = k
  else match ev.call, ev.ret with
  | .session (.declare _ _), .Err _ =>
      k' = k ∨ k' = { k with failed := true }
  | .session c, r =>
      ∃ tids tids',
        ModelEventSim (ms runIdx) iid i ⟨c, r⟩ k.toK k'.toK tids tids'
  | .commitModuleArtifact .., .Ok (bytes, hash) =>
      hash = blake3M6 bytes ∧ k'.toK.entries = k.flushed.toK.entries
  | _, _ => True

/-- Certified artifact section emitted by producer site `t`'s `kW` and `acceptedDagState` `stW`. -/
structure CertSection (emitted : List (List UInt8)) (kW : Model.KM) (stW : AcceptedStateM6)
    (cpW : ModuleTokenId) (bytes : List UInt8) (h : Model.Digest) : Prop where
  mem : bytes ∈ emitted
  hashEq : blake3M6 bytes = h
  flushOK : kW.toK.FlushOK
  invW : Model.KM.Inv kW
  notRootW : kW.isRoot = false
  quotW : QuotEqNameM6 kW
  certW : Model.ArtifactsCertified (Model.secOfHashFrom blake3M6 emitted) kW
  witness : ∃ (MW : Model.ModuleArg) (σ : Model.ASection),
    (∀ o, o ∈ Model.closureOfAt kW MW.index ↔ o ∈ Model.closureOf kW MW) ∧
    Model.SectionOf kW.flushed MW σ ∧
    Model.Encodes σ bytes ∧
    (kW.flushed.entries.filter (·.owner == some MW.index)).map (·.decl) = moduleDecls stW cpW

/-- Certified quiescent bootstrap snapshot emitted by producer site `t`'s `(kW, mW)`. -/
structure CertSnapshot (emitted : List (List UInt8)) (kW : Model.KM) (mW : Meaning)
    (bytes : List UInt8) (secs : List (U32 × Model.Digest)) (tc : Model.Digest) : Prop where
  quiescent : kW.Quiescent
  noUnowned : Model.NoUnowned kW
  secsMatch : Model.SectionsMatch kW (secs.map fun p => (UInt32.ofNat p.1.val, p.2)) tc
  invW : Model.KM.Inv kW
  quotW : QuotEqNameM6 kW
  certW : Model.ArtifactsCertified (Model.secOfHashFrom blake3M6 emitted) kW
  witness : ∃ (sW : parse.Input) (gW : RepGhost) (ctrW : Nat),
    RepM sW kW gW ctrW ∧
    meaningOfInput sW = mW ∧
    WriteBootstrapBytes sW secs tc bytes

/-- Certified frozen state created by an earlier `freeze` site `(kF, mF)` in the same run. -/
structure CertFrozen (emitted : List (List UInt8)) (kF : Model.FrozenK) (mF : Meaning)
    (fr : snapshot.thaw.Frozen) : Prop where
  quiescent : kF.Quiescent
  invF : Model.KM.Inv kF
  quotF : QuotEqNameM6 kF
  certF : Model.ArtifactsCertified (Model.secOfHashFrom blake3M6 emitted) kF
  witness : ∃ (sF : parse.Input) (gF : RepGhost) (ctrF : Nat),
    RepM sF kF gF ctrF ∧ meaningOfInput sF = mF ∧ RepFrozen fr kF sF

/-- Site-linked product registry certified at every site `t` strictly below `cur` in `W.lt`,
binding each producer's `CertSection` / `CertSnapshot` directly to `kAt`, `ms`, and
`acceptedDagState` at `t`. -/
structure CertReg (F : List TranscriptM6) (W : DagWiring F)
    (ms : Nat → Nat → InputId → Meaning) (importRen : Model.DagSite → Model.Renaming)
    (kAt : Nat → Nat → InputId → Model.KM) (cur : Model.DagSite) : Prop where
  sections : ∀ (t : Model.DagSite) (trJ : TranscriptM6) (iidJ : InputId) (cpJ : ModuleTokenId)
      (argJ : AbiModuleArg) (provJ : Model.Provenance) (bytes : List UInt8) (h : Model.Digest),
      W.lt t cur → F[t.run]? = some trJ →
      trJ[t.step]? = some (⟨.commitModuleArtifact iidJ cpJ argJ provJ, .Ok (bytes, h)⟩ : EventM6) →
      CertSection (emittedSectionsM6 F) (kAt t.run t.step iidJ)
        (acceptedDagState F W ms importRen t.run t.step iidJ) cpJ bytes h
  snapshots : ∀ (t : Model.DagSite) (trJ : TranscriptM6) (iidJ : InputId) (pathJ : String)
      (secs : List (U32 × Model.Digest)) (tc : Model.Digest) (bytes : List UInt8),
      W.lt t cur → F[t.run]? = some trJ →
      trJ[t.step]? = some (⟨.writeBootstrap iidJ pathJ secs tc, .Ok bytes⟩ : EventM6) →
      CertSnapshot (emittedSectionsM6 F) (kAt t.run t.step iidJ) (ms t.run t.step iidJ)
        bytes secs tc

/-- Cross-input M6 checkpoint and module-token ownership invariant tying `HostStateM6`'s
`tokens`, `modTokens`, `nextTokenEvent`, `nextModToken`, and `nextOwner` to each live input's
`RepGhost.marks`, `ctr`, and `cpStack`. -/
structure HostTokensM6OK (st : HostStateM6) (g : InputId → RepGhost)
    (cpStack : InputId → List OpenCp) (ctr : InputId → Nat) : Prop where
  tokenOwnerInj : ∀ t₁ t₂ c₁ c₂, st.tokens t₁ = some c₁ → st.tokens t₂ = some c₂ →
    c₁.owner = c₂.owner → t₁ = t₂
  modOwnerInj : ∀ m₁ m₂ c₁ c₂, st.modTokens m₁ = some c₁ → st.modTokens m₂ = some c₂ →
    (c₁.publication.owner = c₂.publication.owner ∨ c₁.module.owner = c₂.module.owner ∨
     c₁.publication.owner = c₂.module.owner) → m₁ = m₂
  modDistinct : ∀ m c, st.modTokens m = some c → c.publication.owner ≠ c.module.owner
  disjointOwners : ∀ t c m mc, st.tokens t = some c → st.modTokens m = some mc →
    c.owner ≠ mc.publication.owner ∧ c.owner ≠ mc.module.owner
  heldLeNext : ∀ o, heldOwners st o → o.val ≤ st.nextOwner.val
  ctrLeNext : ∀ iid, ctr iid ≤ st.nextOwner.val
  tokensLt : ∀ tid cp, st.tokens tid = some cp → ∃ oid, oid < st.nextTokenEvent ∧ tid = (oid, 0)
  modTokensLt : ∀ m mcp, st.modTokens m = some mcp → m < st.nextModToken
  inputMarks : ∀ iid inp, st.inputs iid = some inp →
    (cpStack iid).length = (g iid).marks.length ∧
    (∀ pos tid m, (cpStack iid)[pos]? = some (.session tid) → (g iid).marks[pos]? = some m →
      m.tokenId = tid ∧ ∀ cp, st.tokens tid = some cp → cp = m.cp) ∧
    (∀ pos cp mIn mOut,
      (cpStack iid)[pos]? = some (.modInner cp) →
      (cpStack iid)[pos + 1]? = some (.modOuter cp) →
      (g iid).marks[pos]? = some mIn →
      (g iid).marks[pos + 1]? = some mOut →
      ∀ mcp, st.modTokens cp = some mcp → mcp.module = mIn.cp ∧ mcp.publication = mOut.cp)
  openMarkSessionDisjoint : ∀ iid inp pos m tid cp,
    st.inputs iid = some inp → (g iid).marks[pos]? = some m →
    (cpStack iid)[pos]? ≠ some (.session tid) → st.tokens tid = some cp →
    cp.owner ≠ m.cp.owner
  openMarkModDisjoint : ∀ iid inp pos m mId mcp,
    st.inputs iid = some inp → (g iid).marks[pos]? = some m →
    st.modTokens mId = some mcp →
    ((cpStack iid)[pos]? ≠ some (.modInner mId) → mcp.module.owner ≠ m.cp.owner) ∧
    ((cpStack iid)[pos]? ≠ some (.modOuter mId) → mcp.publication.owner ≠ m.cp.owner)

/-- Process-wide M6 host simulation invariant (`RepM` / `RepMFailed` + `KM.Inv` + `QuotEqNameM6` +
`ArtifactsCertified` + `HostTokensM6OK` + site-linked certified `frozens`). -/
structure HostSimM6 (emitted : List (List UInt8)) (st : HostStateM6)
    (k : InputId → Model.KM) (g : InputId → RepGhost)
    (cpStack : InputId → List OpenCp) (ctr : InputId → Nat)
    (frozenModel : FrozenId → Model.FrozenK) (frozenMeaning : FrozenId → Meaning) : Prop where
  freshInputs : ∀ iid, st.nextInputId ≤ iid →
    st.inputs iid = none ∧ k iid = Model.KM.init false ∧
    (g iid).marks = [] ∧ cpStack iid = [] ∧ ctr iid = 0
  liveInv : ∀ iid inp, st.inputs iid = some inp →
    if (k iid).failed then RepMFailed inp (k iid) (g iid) (ctr iid)
    else RepM inp (k iid) (g iid) (ctr iid)
  allModelInv : ∀ iid,
    Model.KM.Inv (k iid) ∧
    QuotEqNameM6 (k iid) ∧
    Model.ArtifactsCertified (Model.secOfHashFrom blake3M6 emitted) (k iid)
  frozenCert : ∀ fid fr, st.frozens fid = some fr →
    fid < st.nextFrozenId ∧ CertFrozen emitted (frozenModel fid) (frozenMeaning fid) fr
  tokens : HostTokensM6OK st g cpStack ctr

/-! ### 4. Single-site DAG simulation lemmas (connecting `Module.lean` and `Model.DagTransition`) -/

/-- Local (non-import, non-bootstrap-load, non-thaw) M6 step from `StepGraphM6`: preserves
`HostSimM6`, steps `Model.DagTransition.localStep`, updates `cpStack`, and certifies any emitted
section (`commit_encodes`), bootstrap snapshot (`WriteBootstrapBytes`), or frozen base (`freeze_sim`). -/
theorem dag_step_local {F : List TranscriptM6} (W : DagWiring F) {cur : Model.DagSite}
    {st : HostStateM6} {ev : CallEventM6}
    {k : InputId → Model.KM} {g : InputId → RepGhost}
    {cpStack : InputId → List OpenCp} {ctr : InputId → Nat}
    {frozenModel : FrozenId → Model.FrozenK} {frozenMeaning : FrozenId → Meaning}
    {stateAt : Model.DagSite → Model.KM} {iid : InputId}
    (hnc : Model.NoHashCollision blake3M6 (emittedSectionsM6 F))
    (hsim : HostSimM6 (emittedSectionsM6 F) st k g cpStack ctr frozenModel frozenMeaning)
    (hstep : StepGraphM6 st ev)
    (hwork : ∀ j inp, ev.pre.inputs j = some inp → (k j).failed = false →
      FlushWorkerContracts inp (k j).toK (g j))
    (hlocal : (∀ j arg bs h p, (⟨ev.call, ev.ret⟩ : EventM6) ≠ ⟨.importModuleArtifact j arg bs h, .Ok p⟩) ∧
      (∀ bs secs tc th j, (⟨ev.call, ev.ret⟩ : EventM6) ≠ ⟨.loadBootstrapMapped bs secs tc th, .Ok j⟩) ∧
      (∀ bs secs tc th j, (⟨ev.call, ev.ret⟩ : EventM6) ≠ ⟨.loadBootstrapMappedRoot bs secs tc th, .Ok j⟩) ∧
      (∀ fid th j, (⟨ev.call, ev.ret⟩ : EventM6) ≠ ⟨.thaw fid th, j⟩))
    (hmem : ∀ j cp arg prov bs h,
      (⟨ev.call, ev.ret⟩ : EventM6) = ⟨.commitModuleArtifact j cp arg prov, .Ok (bs, h)⟩ →
      bs ∈ emittedSectionsM6 F) :
    ∃ (k' : InputId → Model.KM) (g' : InputId → RepGhost)
      (cpStack' : InputId → List OpenCp) (ctr' : InputId → Nat)
      (frozenModel' : FrozenId → Model.FrozenK) (frozenMeaning' : FrozenId → Meaning),
      HostSimM6 (emittedSectionsM6 F) ev.post k' g' cpStack' ctr' frozenModel' frozenMeaning' ∧
      (∀ x, cpStack' x = cpStep x ⟨ev.call, ev.ret⟩ (cpStack x)) ∧
      Model.DagTransition blake3M6 (emittedSectionsM6 F) W.lt stateAt cur (k iid) (k' iid) := by
  sorry

/-- Certified module import step (`import_realizes` + `CertReg.sections` + `Model.Module.ImportSound`):
from producer site `src = W.importSrc cur` (`W.lt src cur`) with `stateAt src = kAt src.run src.step iidJ`,
produces `φ : Model.Renaming`, steps `Model.DagTransition.importFrom` with the exact renamed
writer entries, and preserves `KM.Inv`, `QuotEqNameM6`, `ArtifactsCertified`, and `RepM`. -/
theorem dag_step_import {F : List TranscriptM6} {W : DagWiring F}
    {ms : Nat → Nat → InputId → Meaning} {importRen : Model.DagSite → Model.Renaming}
    {kAt : Nat → Nat → InputId → Model.KM}
    {cur src : Model.DagSite} {trJ : TranscriptM6} {iidJ : InputId} {cpJ : ModuleTokenId}
    {argJ : AbiModuleArg} {provJ : Model.Provenance}
    {draw₁ draw₂ : Option U64}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {rawBytes : Slice Std.U8} {rawHash : Array Std.U8 32#usize}
    {prov : parse.artifact.manifest.Provenance}
    {stateAt : Model.DagSite → Model.KM}
    (hnc : Model.NoHashCollision blake3M6 (emittedSectionsM6 F))
    (hreg : CertReg F W ms importRen kAt cur)
    (hlt : W.lt src cur)
    (hsrc : W.importSrc cur = some src)
    (hFsrc : F[src.run]? = some trJ)
    (hevSrc : trJ[src.step]? = some (⟨.commitModuleArtifact iidJ cpJ argJ provJ,
      .Ok (bytesOfU8List rawBytes.val, digestOfArray rawHash)⟩ : EventM6))
    (hstateSrc : stateAt src = kAt src.run src.step iidJ)
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k) (hquot : QuotEqNameM6 k)
    (hwork : FlushWorkerContracts s k.toK g)
    (hcert : Model.ArtifactsCertified (Model.secOfHashFrom blake3M6 (emittedSectionsM6 F)) k)
    (hmod : DenotesModuleArg s rawMod M)
    (hdraws : (∀ o₁, draw₁ = some o₁ → ctr < o₁.val) ∧
      (∀ o₁ o₂, draw₁ = some o₁ → draw₂ = some o₂ → o₁.val < o₂.val))
    (hcall : importModuleArtifactDraw draw₁ draw₂ s rawMod rawBytes rawHash =
      .ok (.Ok prov, s')) :
    ∃ (φ : Model.Renaming) (MW : Model.ModuleArg) (σ : Model.ASection)
      (k' : Model.KM) (g' : RepGhost),
      let kW := kAt src.run src.step iidJ
      let new := (kW.flushed.entries.filter (·.owner == some MW.index)).map
        (Model.MEntry.renameForImport φ M.index)
      k' = { k.flushed with
        entries := k.flushed.entries ++ new
        artifacts := (M.index, k.flushed.entries.length + new.length,
          ⟨M.name, digestOfArray rawHash, M.toolchain, σ.provenance,
            M.imports.map Prod.fst, Model.rowNamesOf new⟩) :: k.artifacts } ∧
      new.map (·.decl) = (moduleDecls (acceptedDagState F W ms importRen src.run src.step iidJ) cpJ).map
        (·.rename φ) ∧
      Model.DagTransition blake3M6 (emittedSectionsM6 F) W.lt stateAt cur k k' ∧
      Model.KM.Inv k' ∧
      QuotEqNameM6 k' ∧
      Model.ArtifactsCertified (Model.secOfHashFrom blake3M6 (emittedSectionsM6 F)) k' ∧
      ArenasExtend s s' ∧
      RepM s' k' g' ctr := by
  sorry

/-- Certified bootstrap load step (`CertReg.snapshots` + `Module.load_bootstrap_mapped_sim` +
`Model.DagTransition.loadBootstrapFrom`): from producer site `src = W.snapshotSrc cur`
(`W.lt src cur`) with `stateAt src = kAt src.run src.step iidJ`, verifies `load_bootstrap_mapped{,_root}`
derives `secsL = secsW ∧ tcL = tcW` from `decode_bootstrap_registry` (`snapshot.rs:118-132`) and
produces a fresh input at `(kAt src.run src.step iidJ).loadBootstrap isRoot` with
`meaningOfInput s' = ms src.run src.step iidJ` (for `ReadableDag.loadInherits`). -/
theorem dag_step_loadBootstrap {F : List TranscriptM6} {W : DagWiring F}
    {ms : Nat → Nat → InputId → Meaning} {importRen : Model.DagSite → Model.Renaming}
    {kAt : Nat → Nat → InputId → Model.KM}
    {cur src : Model.DagSite} {trJ : TranscriptM6} {iidJ : InputId} {pathJ : String}
    {backing : Backing} {bytes : List UInt8}
    {secsW secsL : List (U32 × Model.Digest)} {tcW tcL : Model.Digest}
    {threads : NonZeroUsize} {s' : parse.Input}
    (isRoot : Bool) {stateAt : Model.DagSite → Model.KM}
    (hreg : CertReg F W ms importRen kAt cur)
    (hlt : W.lt src cur)
    (hsrc : W.snapshotSrc cur = some src)
    (hFsrc : F[src.run]? = some trJ)
    (hevSrc : trJ[src.step]? = some (⟨.writeBootstrap iidJ pathJ secsW tcW, .Ok bytes⟩ : EventM6))
    (hstateSrc : stateAt src = kAt src.run src.step iidJ)
    (hback : BackingBytes backing bytes)
    (hload : LoadBootstrapStep isRoot backing secsL tcL threads (.Ok s')) :
    let kW := kAt src.run src.step iidJ
    secsL = secsW ∧ tcL = tcW ∧
    ∃ (g' : RepGhost),
      kW.Quiescent ∧
      meaningOfInput s' = ms src.run src.step iidJ ∧
      Model.DagTransition blake3M6 (emittedSectionsM6 F) W.lt stateAt cur
        (Model.KM.init isRoot) (kW.loadBootstrap isRoot) ∧
      Model.KM.Inv (kW.loadBootstrap isRoot) ∧
      QuotEqNameM6 (kW.loadBootstrap isRoot) ∧
      Model.ArtifactsCertified (Model.secOfHashFrom blake3M6 (emittedSectionsM6 F))
        (kW.loadBootstrap isRoot) ∧
      RepM s' (kW.loadBootstrap isRoot) g' 0 := by
  sorry

/-- Certified in-run `thaw` step (`thaw_sim` + `W.runMono` + `Model.DagTransition.thawFrom`):
from an earlier `freeze` at `j < i` in the same run (`W.lt ⟨runIdx, j⟩ ⟨runIdx, i⟩` via `W.runMono`)
with `stateAt ⟨runIdx, j⟩ = kF`, produces a fresh input at `kF.thaw` with `meaningOfInput s' = mF`
(for `ReadableDag.thawInherits`). -/
theorem dag_step_thaw {F : List TranscriptM6} (W : DagWiring F) {runIdx j i : Nat}
    {kF : Model.FrozenK} {mF : Meaning}
    {fr : alloc.sync.Arc snapshot.thaw.Frozen} {threads : NonZeroUsize} {s' : parse.Input}
    {stateAt : Model.DagSite → Model.KM}
    (hj : j < i)
    (hstateSrc : stateAt ⟨runIdx, j⟩ = kF)
    (hcertF : CertFrozen (emittedSectionsM6 F) kF mF fr)
    (hcall : snapshot.thaw.thaw fr threads = .ok s') :
    W.lt ⟨runIdx, j⟩ ⟨runIdx, i⟩ ∧
    ∃ (g' : RepGhost),
      kF.Quiescent ∧
      meaningOfInput s' = mF ∧
      Model.DagTransition blake3M6 (emittedSectionsM6 F) W.lt stateAt ⟨runIdx, i⟩
        (Model.KM.init false) kF.thaw ∧
      Model.KM.Inv kF.thaw ∧
      QuotEqNameM6 kF.thaw ∧
      Model.ArtifactsCertified (Model.secOfHashFrom blake3M6 (emittedSectionsM6 F)) kF.thaw ∧
      RepM s' kF.thaw g' 0 := by
  sorry

/-! ### 5. Well-founded DAG trace simulation (`dag_trace_sim`) -/

/-- Strong-induction DAG trace simulation along `W.wf`: either `F` exhibits an explicit BLAKE3
collision, or there exist handle meanings `ms`, import renamings `importRen`, and per-site `KM`
states satisfying `ReadableDag`, `KM.Inv`, `QuotEqNameM6`, `ArtifactsCertified`, `AcceptedSyncM6`
(tying `kAt` to `acceptedDagState`/`acceptedDag`), `ModelEventSimM6` (tying `kAt` to `tr` and
`AnswerHoldsM6`), and settled-prefix monotonicity across `NoRollbackBetweenM6` (for `EnvExtends`). -/
theorem dag_trace_sim {b : BuildIdentity}
    {F : List TranscriptM6} (W : DagWiring F)
    (hruns : ∀ k tr, F[k]? = some tr → RunsM6 b tr) :
    HasBlake3CollisionM6 F ∨
    ∃ (ms : Nat → Nat → InputId → Meaning)
      (importRen : Model.DagSite → Model.Renaming)
      (kAt : Nat → Nat → InputId → Model.KM),
      ReadableDag F W ms ∧
      (∀ (k i : Nat) (tr : TranscriptM6) (iid : InputId),
        F[k]? = some tr → i ≤ tr.length →
        Model.KM.Inv (kAt k i iid) ∧
        QuotEqNameM6 (kAt k i iid) ∧
        Model.ArtifactsCertified (Model.secOfHashFrom blake3M6 (emittedSectionsM6 F)) (kAt k i iid) ∧
        AcceptedSyncM6 (kAt k i iid) (acceptedDagState F W ms importRen k i iid) ∧
        (∀ ev, tr[i]? = some ev →
          ModelEventSimM6 ms importRen k i iid ev (kAt k i iid) (kAt k (i + 1) iid)) ∧
        (∀ i₀, i₀ ≤ i → NoRollbackBetweenM6 tr iid i₀ i →
          let sc := settledCount (acceptedDagState F W ms importRen k i₀ iid).decls
          sc ≤ settledCount (acceptedDagState F W ms importRen k i iid).decls ∧
          (kAt k i₀ iid).toK.entries.take sc = (kAt k i iid).toK.entries.take sc)) := by
  sorry

/-! ### 6. M6d per-part consistency & top-level `kernel_sound_dag` -/

private theorem canonicalQuotTypeAt_fam_mem {qk : Model.QuotKind} {fam mkName eqName : Model.Name}
    {ps : List Model.Name} (hne : qk ≠ .type) (hlen : ps.length = Model.quotArity qk) :
    fam ∈ (Model.canonicalQuotTypeAt qk fam mkName eqName ps).mentions := by
  cases qk with
  | type => exact absurd rfl hne
  | ctor =>
    match ps, hlen with
    | [u], _ => simp [Model.canonicalQuotTypeAt, Model.Term.mentions]
  | lift =>
    match ps, hlen with
    | [u, v], _ => simp [Model.canonicalQuotTypeAt, Model.Term.mentions]
  | ind =>
    match ps, hlen with
    | [u], _ => simp [Model.canonicalQuotTypeAt, Model.Term.mentions]

private theorem decl_is_quot_type_of_row {before : List Model.Entry} {d : Model.Decl}
    {rs : List Model.Row} {r : Model.Row} {fam eqName : Model.Name}
    (hrows : Model.RowsOf before d rs) (hr : r ∈ rs)
    (hk : r.kind = .quotient .type fam eqName) :
    ∃ s, d = .quotient s .type := by
  cases d with
  | quotient s qk =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hrs⟩ := hrows
    rw [hrs] at hr; simp only [List.mem_singleton] at hr; subst hr
    simp only [Model.Kind.quotient.injEq] at hk
    exact ⟨s, by rw [hk.1]⟩
  | «inductive» np types =>
    dsimp only [Model.RowsOf] at hrows
    exact absurd hk (Model.BlockRows.not_quotient hrows r hr .type fam eqName)
  | «axiom» s u =>
    cases u
    · obtain ⟨_, _, _, hrs⟩ := hrows; rw [hrs] at hr; simp at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, hrs⟩ := hrows; rw [hrs] at hr; simp at hr; subst hr; cases hk
  | definition s v hs sf =>
    cases sf
    · obtain ⟨_, _, _, hrs⟩ := hrows; rw [hrs] at hr; simp at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, hrs⟩ := hrows; rw [hrs] at hr; simp at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, hrs⟩ := hrows; rw [hrs] at hr; simp at hr; subst hr; cases hk
  | «theorem» s v =>
    obtain ⟨_, _, _, hrs⟩ := hrows; rw [hrs] at hr; simp at hr; subst hr; cases hk
  | «opaque» s v u =>
    cases u
    · obtain ⟨_, _, _, hrs⟩ := hrows; rw [hrs] at hr; simp at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, hrs⟩ := hrows; rw [hrs] at hr; simp at hr; subst hr; cases hk
  | mutualDefs defs sf =>
    obtain ⟨_, _, _, _, hrs⟩ := hrows
    rw [hrs] at hr
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
    cases hk

private theorem decl_is_ind_type_of_former {es : List Model.Entry}
    (h : Model.Inv ⟨es, List.nil, false⟩)
    {P : Model.Pred} (hP : P.rows = Model.logical es)
    (hR : Realizes P.E (Roles.ofModel P.ρ) (es.map (·.decl)))
    {k : Nat} (hk_lt : k < es.length) {r : Model.Row}
    (hrE : r ∈ (es[k]).rows) (hrL : r ∈ Model.logical es)
    {np ni nst : Nat} {ctors all : List Model.Name} {rec refl : Bool} {res idx : Model.ULevel}
    (hkind : r.kind = .former np ni ctors rec refl nst all res idx) :
    ∃ ps types t, (es[k]).decl = .inductive ps types ∧ t ∈ types ∧ t.sig.name = r.name := by
  have hrows := h.rows k _ (List.getElem?_eq_getElem hk_lt)
  have hsafe_r : r.unsafeFlag = false ∧ r.partialFlag = false := by
    have hf := (List.mem_filter.mp hrL).2
    revert hf; cases r.unsafeFlag <;> cases r.partialFlag <;> simp
  have hsafe_e : Decl.safe (es[k]).decl = true :=
    Leap.Statement.entry_safe_of_safe_row hrows hrE hsafe_r
  have hmem_d : (es[k]).decl ∈ es.map (·.decl) := List.mem_map_of_mem (List.getElem_mem hk_lt)
  have hkindOK := hR.kinds _ hmem_d hsafe_e
  generalize hd : (es[k]).decl = d at hrows hsafe_e hkindOK
  cases d with
  | «inductive» ps types =>
    dsimp only [Model.RowsOf] at hrows
    have hnonrec : ∀ p i m mi rules kk T, r.kind ≠ .recursor p i m mi rules kk T := by
      intro _ _ _ _ _ _ _ heq; rw [hkind] at heq; cases heq
    obtain ⟨t, ht, hname⟩ := Model.BlockRows.nonRec_primary hrows r hrE hnonrec
    rcases hname with hname | ⟨c, hc, hname⟩
    · exact ⟨ps, types, t, rfl, ht, hname.symm⟩
    · exfalso
      obtain ⟨ι, η, hs, _, _, htypes, _⟩ := hkindOK
      obtain ⟨ti, hti, rfl⟩ := List.getElem_of_mem ht
      obtain ⟨_, _, _, hclen, hctors⟩ := htypes ⟨ti, hti⟩
      obtain ⟨ci, hci, rfl⟩ := List.getElem_of_mem hc
      have hcoord := (hctors ⟨ci, hci⟩).1
      change P.ρ.coord (types[ti].ctors[ci]).sig.name = some (.ctor η _ _) at hcoord
      rw [← hname] at hcoord
      obtain ⟨_, _, _, hctor⟩ := P.denotes.ctorKind r (hP ▸ hrL) η _ _ hcoord
      rw [hkind] at hctor; cases hctor
  | «axiom» s u =>
    cases u
    · obtain ⟨_, _, _, hrs⟩ := hrows; rw [hrs] at hrE; simp at hrE; subst hrE; cases hkind
    · obtain ⟨_, _, _, _, hrs⟩ := hrows; rw [hrs] at hrE; simp at hrE; subst hrE; cases hkind
  | definition s v hs sf =>
    cases sf
    · obtain ⟨_, _, _, hrs⟩ := hrows; rw [hrs] at hrE; simp at hrE; subst hrE; cases hkind
    · obtain ⟨_, _, _, _, hrs⟩ := hrows; rw [hrs] at hrE; simp at hrE; subst hrE; cases hkind
    · obtain ⟨_, _, _, _, hrs⟩ := hrows; rw [hrs] at hrE; simp at hrE; subst hrE; cases hkind
  | «theorem» s v =>
    obtain ⟨_, _, _, hrs⟩ := hrows; rw [hrs] at hrE; simp at hrE; subst hrE; cases hkind
  | «opaque» s v u =>
    cases u
    · obtain ⟨_, _, _, hrs⟩ := hrows; rw [hrs] at hrE; simp at hrE; subst hrE; cases hkind
    · obtain ⟨_, _, _, _, hrs⟩ := hrows; rw [hrs] at hrE; simp at hrE; subst hrE; cases hkind
  | quotient s qk =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hrs⟩ := hrows
    rw [hrs] at hrE; simp at hrE; subst hrE; cases hkind
  | mutualDefs defs sf =>
    obtain ⟨_, _, _, _, hrs⟩ := hrows
    rw [hrs] at hrE
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrE
    cases hkind

private theorem owner_mem_of_nonInd_ref_m6 {es : List Model.Entry} {ds' : List Model.Decl}
    (h : Model.Inv ⟨es, List.nil, false⟩) (hquotEq : QuotEqName es)
    (hdep : DepClosedM6 (es.map (·.decl)) ds')
    (hsubm : ∀ d ∈ ds', d ∈ es.map (·.decl))
    {P : Model.Pred} (hP : P.rows = Model.logical es)
    (hR : Realizes P.E (Roles.ofModel P.ρ) (es.map (·.decl)))
    {j k : Nat} (hj : j < es.length) (hk : k < es.length)
    (hds₀ : (es[j]).decl ∈ ds') (hsafe₀ : Decl.safe (es[j]).decl = true)
    (hnotInd : ∀ np types, (es[j]).decl ≠ .inductive np types)
    {x row : Model.Row} (hxE : x ∈ (es[j]).rows) (hrowE : row ∈ (es[k]).rows)
    (hrowL : row ∈ Model.logical es) (hn : row.name ∈ x.refs) :
    (es[k]).decl ∈ ds' := by
  have hrows := h.rows j _ (List.getElem?_eq_getElem hj)
  have hment : row.name ∈ (es[j]).decl.mentions → (es[k]).decl ∈ ds' :=
    fun hm => Leap.Statement.owner_mem_of_mention h hdep.1 hsubm hds₀ hsafe₀ hk hrowE hm
  have hkind_eq : ∀ qk fam eqName, x.kind = .quotient qk fam eqName → IsEqName eqName :=
    fun qk fam eqName hqk => hquotEq _ (List.getElem_mem hj) x hxE qk fam eqName hqk
  generalize hd : (es[j]).decl = d at hrows hsafe₀ hnotInd hds₀ hment
  simp only [Model.Row.refs, List.mem_append] at hn
  cases d with
  | «axiom» sig u =>
    cases u
    · obtain ⟨_, _, _, hrs⟩ := hrows
      rw [hrs] at hxE; simp only [List.mem_singleton] at hxE; subst hxE
      exact hment (by simpa [Model.Decl.mentions, Model.Kind.refs] using hn)
    · simp [Decl.safe] at hsafe₀
  | definition sig v hs sf =>
    cases sf
    · obtain ⟨_, _, _, hrs⟩ := hrows
      rw [hrs] at hxE; simp only [List.mem_singleton] at hxE; subst hxE
      exact hment (by simpa [Model.Decl.mentions, Model.Kind.refs] using hn)
    · simp [Decl.safe] at hsafe₀
    · simp [Decl.safe] at hsafe₀
  | «theorem» sig v =>
    obtain ⟨_, _, _, hrs⟩ := hrows
    rw [hrs] at hxE; simp only [List.mem_singleton] at hxE; subst hxE
    simp only [Model.Kind.refs, List.not_mem_nil, or_false] at hn
    exact hment (by simp [Model.Decl.mentions, hn])
  | «opaque» sig v u =>
    cases u
    · obtain ⟨_, _, _, hrs⟩ := hrows
      rw [hrs] at hxE; simp only [List.mem_singleton] at hxE; subst hxE
      simp only [Model.Kind.refs, List.not_mem_nil, or_false] at hn
      exact hment (by simp [Model.Decl.mentions, hn])
    · simp [Decl.safe] at hsafe₀
  | quotient sig qk =>
    obtain ⟨fam, mkName, eqName, hlen, _, _, _, hcanEq, _, htypeFam, hnonType, _, hsigTy, hrs⟩ := hrows
    rw [hrs] at hxE; simp only [List.mem_singleton] at hxE; subst hxE
    rcases hn with hty | href
    · exact hment (by simpa [Model.Decl.mentions] using hty)
    · simp only [Model.Kind.refs, List.mem_cons, List.not_mem_nil, or_false] at href
      rcases href with hfam | heqName
      · by_cases hqt : qk = .type
        · have hfameq : fam = sig.name := htypeFam hqt
          have heqkj : k = j := Leap.Statement.entry_eq_of_shared_name h hk hj
            (List.mem_map_of_mem hrowE)
            (List.mem_map.mpr ⟨_, by rw [hrs]; exact List.mem_singleton_self _, by simp [hfam, hfameq]⟩)
          subst heqkj; rw [hd]; exact hds₀
        · have hfamMem : fam ∈ sig.type.mentions := by
            rw [hsigTy]; exact canonicalQuotTypeAt_fam_mem hqt hlen
          exact hment (by simpa [Model.Decl.mentions, hfam] using hfamMem)
      · have hexQT : ∃ s, Model.Decl.quotient s .type ∈ ds' := by
          by_cases hqt : qk = .type
          · subst hqt; exact ⟨sig, hds₀⟩
          · obtain ⟨⟨rQ, hrQ, hrQn, hrQk⟩, _⟩ := hnonType hqt
            obtain ⟨hrQa, _⟩ := List.mem_filter.mp hrQ
            obtain ⟨EQ, hEQ, hrQE⟩ := List.mem_flatMap.mp hrQa
            obtain ⟨kQ, hkQ, rfl⟩ := List.getElem_of_mem hEQ
            have hkQ' : kQ < j ∧ kQ < es.length := by simp only [List.length_take] at hkQ; omega
            rw [List.getElem_take] at hrQE
            have hfamMem : fam ∈ sig.type.mentions := by
              rw [hsigTy]; exact canonicalQuotTypeAt_fam_mem hqt hlen
            have hdsQ : (es[kQ]).decl ∈ ds' :=
              Leap.Statement.owner_mem_of_mention h hdep.1 hsubm (hd ▸ hds₀) (hd ▸ hsafe₀) hkQ'.2 hrQE
                (by rw [hd, hrQn]; simpa [Model.Decl.mentions] using hfamMem)
            obtain ⟨sQ, hsQ⟩ := decl_is_quot_type_of_row (h.rows kQ _ (List.getElem?_eq_getElem hkQ'.2)) hrQE hrQk
            exact ⟨sQ, hsQ ▸ hdsQ⟩
        obtain ⟨rEq, rRefl, hrEqL, _, hrEqName, _, ⟨rec_, refl_, res_, idx_, hrEqKind⟩, _, _, _, _⟩ := hcanEq
        have hrEqAll : rEq ∈ Model.allRows es := by
          obtain ⟨ha, _⟩ := List.mem_filter.mp hrEqL
          obtain ⟨E', hE', hx'⟩ := List.mem_flatMap.mp ha
          exact List.mem_flatMap.mpr ⟨E', List.mem_of_mem_take hE', hx'⟩
        have hrowAll : row ∈ Model.allRows es :=
          List.mem_flatMap.mpr ⟨_, List.getElem_mem hk, hrowE⟩
        have hrowEq : rEq = row :=
          List.inj_on_of_nodup_map (Leap.Statement.allRows_names_nodup h) hrEqAll hrowAll
            (hrEqName.trans heqName.symm)
        subst hrowEq
        obtain ⟨ps, types, t, hind_k, ht_mem, ht_name⟩ :=
          decl_is_ind_type_of_former h hP hR hk hrowE hrowL hrEqKind
        have hisEq : IsEqName t.sig.name := by
          rw [ht_name, hrEqName]
          exact hkind_eq qk fam eqName rfl
        exact hdep.2 hexQT (es[k]).decl (List.mem_map_of_mem (List.getElem_mem hk))
          ⟨ps, types, t, hind_k, ht_mem, hisEq⟩
  | «inductive» np types => exact absurd rfl (hnotInd np types)
  | mutualDefs defs sf => simp [Decl.safe] at hsafe₀

private theorem coneStep_closed_in_safe_m6 {es esSafe : List Model.Entry} {ds' : List Model.Decl}
    (h : Model.Inv ⟨es, List.nil, false⟩) (hquotEq : QuotEqName es)
    (hdep : DepClosedM6 (es.map (·.decl)) ds') (hsub : ds'.Sublist (es.map (·.decl)))
    {P : Model.Pred} (hP : P.rows = Model.logical es)
    (hR : Realizes P.E (Roles.ofModel P.ρ) (es.map (·.decl)))
    (idx : Fin esSafe.length → Fin es.length) (hmono : StrictMono idx)
    (heq : ∀ r : Fin esSafe.length, esSafe[r] = es[idx r])
    (hmap : esSafe.map (·.decl) = ds'.filter Decl.safe)
    (r : Fin esSafe.length)
    (hprev : ∀ r₀ : Fin esSafe.length, r₀ < r →
      let e₀ := esSafe[r₀]
      ∀ row ∈ Model.cone e₀.spelled (es.take (idx r₀).val) e₀.decl e₀.rows,
        row ∈ Model.logical (esSafe.take r₀.val))
    {cur : List Model.Name}
    (hcur : ∀ row ∈ Model.logical (es.take (idx r).val),
      row.name ∈ cur → row ∈ Model.logical (esSafe.take r.val)) :
    ∀ row ∈ Model.logical (es.take (idx r).val),
      row.name ∈ Model.coneStep (es.take (idx r).val) (Model.logical (es.take (idx r).val)) cur →
      row ∈ Model.logical (esSafe.take r.val) := by
  intro row hrow hstep
  have hsubm : ∀ d ∈ ds', d ∈ es.map (·.decl) := fun d hd => hsub.subset hd
  obtain ⟨hra, hrs⟩ := List.mem_filter.mp hrow
  obtain ⟨E, hE, hrowE⟩ := List.mem_flatMap.mp hra
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hE
  have hk' : k < (idx r).val ∧ k < es.length := by simp only [List.length_take] at hk; omega
  rw [List.getElem_take] at hrowE
  have hrsafe : row.unsafeFlag = false ∧ row.partialFlag = false := by
    revert hrs; cases row.unsafeFlag <;> cases row.partialFlag <;> simp
  have hrowL : row ∈ Model.logical es :=
    List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_, List.getElem_mem hk'.2, hrowE⟩, hrs⟩
  have finish : (es[k]).decl ∈ ds' → row ∈ Model.logical (esSafe.take r.val) :=
    Leap.Statement.mem_logical_safe_of_owner h idx hmono heq hmap hk'.2 hk'.1 hrowE hrsafe
  simp only [Model.coneStep, List.mem_append, List.mem_flatMap] at hstep
  rcases hstep with hc | ⟨x, hx, hxn⟩
  · exact hcur row hrow hc
  split at hxn
  swap
  · cases hxn
  rename_i hxc
  have hxS := hcur x hx (List.contains_iff_mem.mp hxc)
  obtain ⟨hxa, _⟩ := List.mem_filter.mp hxS
  obtain ⟨E₀, hE₀, hxE₀⟩ := List.mem_flatMap.mp hxa
  obtain ⟨r₀, hr₀, rfl⟩ := List.getElem_of_mem hE₀
  have hr₀' : r₀ < r.val ∧ r₀ < esSafe.length := by simp only [List.length_take] at hr₀; omega
  rw [List.getElem_take] at hxE₀
  let R₀ : Fin esSafe.length := ⟨r₀, hr₀'.2⟩
  have hR₀ : R₀ < r := hr₀'.1
  have he₀ : esSafe[r₀] = es[(idx R₀).val] := heq R₀
  have hi₀ : (idx R₀).val < es.length := (idx R₀).isLt
  have hxE : x ∈ (es[(idx R₀).val]).rows := he₀ ▸ hxE₀
  have hdecl₀ : (es[(idx R₀).val]).decl ∈ ds'.filter Decl.safe := by
    rw [← hmap, ← he₀]; exact List.mem_map_of_mem (List.getElem_mem _)
  have hds₀ := (List.mem_filter.mp hdecl₀).1
  have hsafe₀ := (List.mem_filter.mp hdecl₀).2
  have hown_of_shared : row.name ∈ (es[(idx R₀).val]).rows.map (·.name) → (es[k]).decl ∈ ds' := by
    intro hsh
    have := Leap.Statement.entry_eq_of_shared_name h hk'.2 hi₀ (List.mem_map_of_mem hrowE) hsh
    subst this; exact hds₀
  rcases List.mem_append.mp hxn with hn | hn
  · by_cases hind : ∃ np types, (es[(idx R₀).val]).decl = .inductive np types
    · obtain ⟨np, types, hd⟩ := hind
      rcases Leap.Statement.blockRows_refs_closed (b := ⟨np, types⟩) h (List.getElem?_eq_getElem hi₀) hd hsafe₀
          x hxE row.name hn with h1 | h2 | h3 | ⟨row', hrow', hrn'⟩
      · exact finish (hown_of_shared h1)
      · exact finish (Leap.Statement.owner_mem_of_mention h hdep.1 hsubm hds₀ hsafe₀ hk'.2 hrowE h2)
      · exact finish (Leap.Statement.owner_mem_of_spelled h hdep.1 hk'.2 hrowE
          (h.spelled _ _ (List.getElem?_eq_getElem hi₀) h3))
      · have hcone := hprev R₀ hR₀ row' (by rw [heq R₀]; exact Leap.Statement.cone_nil_subset row' hrow')
        have hrow'a : row' ∈ Model.allRows es := by
          have := (Model.cone_sublist _ _ _ _).subset hrow'
          obtain ⟨hh, -⟩ := List.mem_filter.mp this
          obtain ⟨E', hE', hx'⟩ := List.mem_flatMap.mp hh
          exact List.mem_flatMap.mpr ⟨E', List.mem_of_mem_take hE', hx'⟩
        have hrowa : row ∈ Model.allRows es := List.mem_flatMap.mpr ⟨_, List.getElem_mem hk'.2, hrowE⟩
        have := List.inj_on_of_nodup_map (Leap.Statement.allRows_names_nodup h) hrow'a hrowa hrn'
        subst this
        obtain ⟨hh, hsafe'⟩ := List.mem_filter.mp hcone
        obtain ⟨E', hE', hx'⟩ := List.mem_flatMap.mp hh
        exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨E', List.take_subset_take_left _ (by omega) hE', hx'⟩, hsafe'⟩
    · have hnot : ∀ np types, (es[(idx R₀).val]).decl ≠ .inductive np types :=
        fun np types hd => hind ⟨np, types, hd⟩
      exact finish (owner_mem_of_nonInd_ref_m6 h hquotEq hdep hsubm hP hR hi₀ hk'.2 hds₀ hsafe₀ hnot hxE hrowE hrowL hn)
  · simp only [Model.indBlockSiblings, List.mem_flatMap] at hn
    obtain ⟨E', hE', hnE'⟩ := hn
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hE'
    have hp' : p < es.length := by simp only [List.length_take] at hp; omega
    rw [List.getElem_take] at hnE'
    split at hnE'
    · split at hnE'
      · rename_i hany
        obtain ⟨y, hy, hyn⟩ := List.any_eq_true.mp hany
        have hpx : p = (idx R₀).val := Leap.Statement.entry_eq_of_shared_name h hp' hi₀
          (List.mem_map.mpr ⟨y, hy, beq_iff_eq.mp hyn⟩) (List.mem_map_of_mem hxE)
        subst hpx
        exact finish (hown_of_shared hnE')
      · cases hnE'
    · cases hnE'

private theorem depClosedSublist_of_depClosed_m6 {es : List Model.Entry}
    (h : Model.Inv ⟨es, List.nil, false⟩) (hquotEq : QuotEqName es)
    {P : Model.Pred} (hP : P.rows = Model.logical es)
    (hR : Realizes P.E (Roles.ofModel P.ρ) (es.map (·.decl)))
    {ds' : List Model.Decl} (hsub : ds'.Sublist (es.map (·.decl)))
    (hdep : DepClosedM6 (es.map (·.decl)) ds') :
    ∃ (esSafe : List Model.Entry),
      Nonempty (Model.DepClosedSublist es esSafe) ∧
      esSafe.map (·.decl) = ds'.filter Decl.safe ∧
      ((∀ e ∈ es, e.checked = true) → ∀ e' ∈ esSafe, e'.checked = true) := by
  have hsub0 := hsub
  obtain ⟨es', hsub', rfl⟩ := List.sublist_map_iff.mp hsub
  have hsubm : ∀ d ∈ es'.map (·.decl), d ∈ es.map (·.decl) := fun d hd => hsub0.subset hd
  let esSafe := es'.filter (fun e => Decl.safe e.decl)
  have hsubS : esSafe.Sublist es := (List.filter_sublist).trans hsub'
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsubS
  have heq : ∀ r : Fin esSafe.length, esSafe[r] = es[f r] := fun r => by simpa using hf r
  have hmap : esSafe.map (·.decl) = (es'.map (·.decl)).filter Decl.safe := by
    simp [esSafe, List.filter_map, Function.comp_def]
  have hmono : StrictMono f := f.strictMono
  have main : ∀ n (hn : n < esSafe.length), ∀ row ∈ Model.cone (esSafe[n]).spelled
      (es.take (f ⟨n, hn⟩).val) (esSafe[n]).decl (esSafe[n]).rows,
      row ∈ Model.logical (esSafe.take n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      let r : Fin esSafe.length := ⟨n, hn⟩
      let e := esSafe[n]
      let before := es.take (f r).val
      have hprev : ∀ r₀ : Fin esSafe.length, r₀ < r →
          let e₀ := esSafe[r₀]
          ∀ row ∈ Model.cone e₀.spelled (es.take (f r₀).val) e₀.decl e₀.rows,
            row ∈ Model.logical (esSafe.take r₀.val) :=
        fun r₀ hr₀ => ih r₀.val hr₀ r₀.isLt
      have iter : ∀ m (cur : List Model.Name), (∀ row ∈ Model.logical before, row.name ∈ cur →
          row ∈ Model.logical (esSafe.take n)) → ∀ row ∈ Model.logical before,
          row.name ∈ Model.coneIter before (Model.logical before) m cur → row ∈ Model.logical (esSafe.take n) := by
        intro m
        induction m with
        | zero => intro cur hcur; exact hcur
        | succ m ihm =>
          intro cur hcur
          exact ihm _ (coneStep_closed_in_safe_m6 h hquotEq hdep hsub0 hP hR f hmono heq hmap r hprev hcur)
      have he : e = es[(f r).val] := heq r
      have hfi : (f r).val < es.length := (f r).isLt
      have hdeclE : e.decl ∈ (es'.map (·.decl)).filter Decl.safe := by
        rw [← hmap]; exact List.mem_map_of_mem (List.getElem_mem hn)
      have hds : e.decl ∈ es'.map (·.decl) := (List.mem_filter.mp hdeclE).1
      have hsafeE : Decl.safe e.decl = true := (List.mem_filter.mp hdeclE).2
      have ownerOK : ∀ row ∈ Model.logical before,
          (∀ k (hk : k < es.length), row ∈ (es[k]).rows → k < (f r).val → (es[k]).decl ∈ es'.map (·.decl)) →
          row ∈ Model.logical (esSafe.take n) := by
        intro row hrow hown
        obtain ⟨hra, hrs⟩ := List.mem_filter.mp hrow
        obtain ⟨E, hE, hrowE⟩ := List.mem_flatMap.mp hra
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hE
        have hk' : k < (f r).val ∧ k < es.length := by simp only [before, List.length_take] at hk; omega
        rw [List.getElem_take] at hrowE
        have hrsafe : row.unsafeFlag = false ∧ row.partialFlag = false := by
          revert hrs; cases row.unsafeFlag <;> cases row.partialFlag <;> simp
        exact Leap.Statement.mem_logical_safe_of_owner h f hmono heq hmap hk'.2 hk'.1 hrowE hrsafe
          (hown k hk'.2 hrowE hk'.1)
      have seed0 : ∀ row ∈ Model.logical before, row.name ∈ e.decl.mentions ++ e.spelled →
          row ∈ Model.logical (esSafe.take n) := by
        intro row hrow hn'
        refine ownerOK row hrow fun k hk hrowE _ => ?_
        rcases List.mem_append.mp hn' with h1 | h2
        · exact Leap.Statement.owner_mem_of_mention h hdep.1 hsubm hds hsafeE hk hrowE h1
        · exact Leap.Statement.owner_mem_of_spelled h hdep.1 hk hrowE
            (h.spelled _ _ (List.getElem?_eq_getElem hfi) (by rw [← he]; exact h2))
      have hcone0 : ∀ row' ∈ Model.cone e.spelled before e.decl List.nil,
          row' ∈ Model.logical (esSafe.take n) := by
        intro row' h'
        obtain ⟨hL, hC⟩ := Model.mem_cone_iff.mp h'
        rw [← Model.coneIter_eq] at hC
        exact iter _ _ (fun row hrow hn' => seed0 row hrow (by simpa using hn')) row' hL hC
      have seed : ∀ row ∈ Model.logical before,
          row.name ∈ e.decl.mentions ++ e.spelled ++ e.rows.flatMap Model.Row.refs →
          row ∈ Model.logical (esSafe.take n) := by
        intro row hrow hn'
        rcases List.mem_append.mp hn' with h1 | h2
        · exact seed0 row hrow h1
        obtain ⟨x, hx, hxn⟩ := List.mem_flatMap.mp h2
        have hxE : x ∈ (es[(f r).val]).rows := he ▸ hx
        have hdE : Decl.safe (es[(f r).val]).decl = true := he ▸ hsafeE
        by_cases hind : ∃ np types, (es[(f r).val]).decl = .inductive np types
        · obtain ⟨np, types, hd⟩ := hind
          rcases Leap.Statement.blockRows_refs_closed (b := ⟨np, types⟩) h (List.getElem?_eq_getElem hfi) hd hdE
              x hxE row.name hxn with h1 | h2 | h3 | ⟨row', hrow', hrn'⟩
          · exfalso
            obtain ⟨hra, -⟩ := List.mem_filter.mp hrow
            obtain ⟨E, hE, hrowE⟩ := List.mem_flatMap.mp hra
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hE
            have hk' : k < (f r).val ∧ k < es.length := by simp only [before, List.length_take] at hk; omega
            rw [List.getElem_take] at hrowE
            have := Leap.Statement.entry_eq_of_shared_name h hk'.2 hfi (List.mem_map_of_mem hrowE) h1
            omega
          · exact seed0 row hrow (List.mem_append_left _ (by rw [he]; exact h2))
          · exact seed0 row hrow (List.mem_append_right _ (by rw [he]; exact h3))
          · have h0 := hcone0 row' (by rw [he]; exact hrow')
            have hrow'a : row' ∈ Model.allRows es := by
              have := (Model.cone_sublist _ _ _ _).subset hrow'
              obtain ⟨hh, -⟩ := List.mem_filter.mp this
              obtain ⟨E', hE', hx'⟩ := List.mem_flatMap.mp hh
              exact List.mem_flatMap.mpr ⟨E', List.mem_of_mem_take hE', hx'⟩
            have hrowa : row ∈ Model.allRows es := by
              obtain ⟨hh, -⟩ := List.mem_filter.mp hrow
              obtain ⟨E', hE', hx'⟩ := List.mem_flatMap.mp hh
              exact List.mem_flatMap.mpr ⟨E', List.mem_of_mem_take hE', hx'⟩
            have := List.inj_on_of_nodup_map (Leap.Statement.allRows_names_nodup h) hrow'a hrowa hrn'
            subst this
            exact h0
        · have hnot : ∀ np types, (es[(f r).val]).decl ≠ .inductive np types :=
            fun np types hd => hind ⟨np, types, hd⟩
          have hrowL : row ∈ Model.logical es := by
            obtain ⟨hh, hrs⟩ := List.mem_filter.mp hrow
            obtain ⟨E', hE', hx'⟩ := List.mem_flatMap.mp hh
            exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨E', List.mem_of_mem_take hE', hx'⟩, hrs⟩
          refine ownerOK row hrow fun k hk hrowE _ => ?_
          exact owner_mem_of_nonInd_ref_m6 h hquotEq hdep hsubm hP hR hfi hk (he ▸ hds) hdE hnot hxE hrowE hrowL hxn
      intro row hrow
      obtain ⟨hL, hC⟩ := Model.mem_cone_iff.mp hrow
      rw [← Model.coneIter_eq] at hC
      exact iter _ _ seed row hL hC
  refine ⟨esSafe, ⟨⟨f, hmono, heq, fun r => main r.val r.isLt⟩⟩, hmap,
    fun hck e he => hck e (hsubS.subset he)⟩

/-- Clause 4 lifted to `DepClosedM6`: any `DepClosedM6` sublist `ds'` of `acceptedDagP` with
`StandardAxioms ds'` admits a consistent well-formed `Metalean.Env` realizing `ds'`. -/
theorem m6_depClosed_consistent {k : Model.KM} (hinv : Model.KM.Inv k)
    (hquotEq : QuotEqNameM6 k)
    {ds' : List Model.Decl}
    (hsub : ds'.Sublist ((Model.checkedPrefix k.toK.entries).map (·.decl)))
    (hdep : DepClosedM6 ((Model.checkedPrefix k.toK.entries).map (·.decl)) ds')
    (hstd : StandardAxioms ds') :
    ∃ (ζ' : Metalean.Sigs) (E' : Metalean.Env ζ') (ρ' : Roles E'),
      Metalean.EnvWF E' ∧ Realizes E' ρ' ds' ∧ Consistent E' := by
  let es := Model.checkedPrefix k.toK.entries
  have hinv_full : Model.Inv ⟨k.toK.entries, List.nil, false⟩ :=
    ⟨hinv.base.rows, hinv.base.checks, hinv.base.spelled, hinv.base.refsInCone,
      ⟨List.Pairwise.nil, fun _ hm => by cases hm⟩⟩
  have htake : es = k.toK.entries.take es.length := by
    have hpre : es <+: k.toK.entries := List.takeWhile_prefix _
    obtain ⟨t, ht⟩ := hpre
    rw [← ht, List.take_left]
  have h : Model.Inv ⟨es, List.nil, false⟩ := by
    rw [htake]; exact Leap.Statement.inv_take hinv_full es.length
  have hck : ∀ e ∈ es, e.checked = true :=
    fun e he => Leap.Statement.pred_of_mem_takeWhile he
  have hsubAll : Model.DepClosedSublist es es :=
    { idx := id
      strictMono := strictMono_id
      entryEq := fun _ => rfl
      coneIn := fun _ _ hr => (Model.cone_sublist _ _ _ _).subset hr }
  obtain ⟨P_all, hP_all, hR_all⟩ := Leap.Statement.realizes_fold_depClosedSublist h hsubAll hck
  obtain ⟨esSafe, ⟨hsub'⟩, hmap, hck'⟩ := depClosedSublist_of_depClosed_m6 h hquotEq.toQuotEqName hP_all hR_all hsub hdep
  obtain ⟨P, hP, hR⟩ := Leap.Statement.realizes_fold_depClosedSublist h hsub' (hck' hck)
  have hinv' := Model.inv_of_depClosedSublist h hsub'
  refine ⟨P.ζ, P.E, Roles.ofModel P.ρ, P.wf, ?_, ?_⟩
  · rw [hmap] at hR
    refine Realizes.of_filter_safe hR fun d hd hflag s hs => ?_
    cases hc : P.ρ.coord s.name with
    | none => exact hc
    | some rc =>
      have hmem := (P.denotes.dom s.name).mp ⟨rc, hc⟩
      rw [hP] at hmem
      obtain ⟨r, hr, hrn⟩ := List.mem_map.mp hmem
      obtain ⟨hra, hrs⟩ := List.mem_filter.mp hr
      obtain ⟨E, hE, hrE⟩ := List.mem_flatMap.mp hra
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hE
      have hrE' : r ∈ (es[(hsub'.idx ⟨j, hj⟩).val]).rows := by
        have h0 : esSafe[j] = es[(hsub'.idx ⟨j, hj⟩).val] := hsub'.entryEq ⟨j, hj⟩
        rw [← h0]; exact hrE
      have hr' : r ∈ Model.logical es :=
        List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_, List.getElem_mem _, hrE'⟩, hrs⟩
      exact absurd hrn (Leap.Statement.flagged_disjoint_logical h (hsub.subset hd) hflag s hs r hr')
  · have hcp : Model.checkedPrefix esSafe = esSafe := by
      unfold Model.checkedPrefix
      exact Leap.Statement.takeWhile_eq_self_of_all fun e he => hck' hck e he
    have hstd' : Model.StandardAxioms P := by
      refine Leap.Statement.standardAxioms_to_pred hinv' hP fun s hs => hstd s ?_
      rw [hmap] at hs
      exact (List.mem_filter.mp hs).1
    exact Model.K_consistent hinv' P (by rw [hcp]; exact hP) hstd'

/-- Conclusion of the unconditional multi-process DAG soundness theorem over rank-based
`DagWiring` (`stateful-layer-m6.md` §4.1). -/
def KernelSoundDagConclusion (b : BuildIdentity) : Prop :=
  NonVacuous b ∧
  ∀ (F : List TranscriptM6) (W : DagWiring F),
    (∀ k tr, F[k]? = some tr → RunsM6 b tr) →
    HasBlake3CollisionM6 F ∨
    ∃ (ms : Nat → Nat → InputId → Meaning)
      (importRen : Model.DagSite → Model.Renaming),
      ReadableDag F W ms ∧
      ∀ (k : Nat) (tr : TranscriptM6), F[k]? = some tr →
        ∃ (envAt : (i : Nat) → i ≤ tr.length → InputId →
            Σ ζ : Metalean.Sigs, Σ E : Metalean.Env ζ, Roles E),
          (∀ i (hi : i ≤ tr.length) iid,
            let E := (envAt i hi iid).2.1
            let ρ := (envAt i hi iid).2.2
            Metalean.EnvWF E ∧
            Realizes E ρ (acceptedDag F W ms importRen k i iid) ∧
            (∀ j ev, j < i → tr[j]? = some ev → ev.input? = some iid →
              SinceLastRollbackM6 tr iid j i →
              AnswerHoldsM6 E ρ (acceptedDag F W ms importRen k i iid)
                (ms k (j + 1) iid) ev) ∧
            (∀ ds', ds'.Sublist (acceptedDag F W ms importRen k i iid) →
              DepClosedM6 (acceptedDag F W ms importRen k i iid) ds' →
              StandardAxioms ds' →
              ∃ (ζ' : Metalean.Sigs) (E' : Metalean.Env ζ') (ρ' : Roles E'),
                Metalean.EnvWF E' ∧ Realizes E' ρ' ds' ∧ Consistent E')) ∧
          (∀ i₀ i (hi₀ : i₀ ≤ tr.length) (hi : i ≤ tr.length) iid,
            i₀ ≤ i → NoRollbackBetweenM6 tr iid i₀ i →
            EnvExtends (envAt i₀ hi₀ iid).2.1 (envAt i₀ hi₀ iid).2.2
              (envAt i hi iid).2.1 (envAt i hi iid).2.2)

/-- Unconditional multi-process DAG soundness theorem (`stateful-layer-m6.md` §4.1) over rank-based
`DagWiring`. -/
theorem kernel_sound_dag (b : BuildIdentity) (host : ExtractionAndHostPremises b) :
    KernelSoundDagConclusion b := by
  sorry

end Layered.Stateful
