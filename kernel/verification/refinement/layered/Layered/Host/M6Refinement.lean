import Layered.Stateful.DagTypes
import Layered.Stateful.DagHost
import Layered.Host.PureProgramM6
import LeapRefinement.Host.RunBridge
import LeapRefinement.Host.SessionRefinement
import LeapRefinement.Host.EntrySameHistories
import LeapRefinement.Host.EntryReadsWithin
import LeapRefinement.Host.FineReplies
import LeapRefinement.Host.SessionDraws
import LeapRefinement.Host.SessionPoolBody
import LeapRefinement.Host.SessionPoolHandles
import LeapRefinement.Host.SameCores
import LeapRefinement.Host.ReadsCores

/-!
# Multi-process host refinement (`Layered.Host.M6Refinement`)

Layer (B) refinement for the multi-process M6 call surface (`stateful-layer-m6.md` §8):
connects `RunsM6 b relied tr` to `SimpleHost.RunsM6Of pureM6Program relied tr`
(`runsM6_to_simpleHost`, consumed by `DagSim.runsM6_to_simpleSystem` → `kernel_sound_dag`).

Components:
- Public-state, argument, writeback, leave-state, and caller-drop bridge (`HostStateM6.toSimple`,
  `hostObsM6_apply_afterCallerOps`, `m6ArgsAt_toSimple`, `m6LeaveState_toSimple`).
- Coarse M6 entry bodies (`m6CoarseBody`), `SameHistories` across all 13 `CallM6` arms
  (`m6Entry_sameHistories`), non-file and no-draw read-site bounds (`m6CoarseBody_nonFile`,
  `m6CoarseBody_noTarget_noDraw`, `writeBootstrap_coarseSites`, `writeBootstrap_noAtomicUpdate`),
  and the `write_bootstrap` quiescence guard (`writeBootstrap_ok_quiescent`).
- Replayed `ConcurrentRuntimeM6` states, activation history, realized coarse cursor, `FineRowOK`,
  mutex-cell monotonicity (`m6Handle_cells_ne`), and live-handle provenance (`M6LiveHandle`,
  `m6CheckersRun_replyOK`).
- Trace fold (`execToConcurrentM6_runsOf_of_steps`), unrelied/error `writeBootstrap` step
  (`SimpleStepM6.writeBootstrapUnrelied`), stateless reply rules (`fineOp_replyOK_stateless`),
  and the per-call lockstep cursor walk (`execToConcurrentM6_simpleStep`).
- Open obligations called directly by the walk: `m6_pagesGet_replyOK` (§8.1),
  `m6_writeBootstrap_relied_replies` (§4.1), `m6_writeBootstrap_noDraws`,
  `m6_fineDraws_cursorFor`, `m6_callDraws_fresh`, `m6_catchWorker_replyOK`,
  `m6_coarseEntry_handlesBalanced`, and `m6_handleWait_replyOK`.
-/

set_option autoImplicit false

namespace Layered.Host.M6Refinement

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Generated Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Layered.Host Layered.Stateful

/-! ### 1. Public-state, argument, writeback, leave-state, and caller-drop bridge -/

/-- Forget the internal `nextOwner` counter and thread limits of `HostStateM6`. -/
def _root_.Layered.Stateful.HostStateM6.toSimple (st : HostStateM6) : SimpleStateM6 where
  inputs := st.inputs
  nextInputId := st.nextInputId
  tokens := st.tokens
  nextTokenEvent := st.nextTokenEvent
  modTokens := st.modTokens
  nextModToken := st.nextModToken
  frozens := st.frozens
  nextFrozenId := st.nextFrozenId

theorem hostStateM6_empty_toSimple : HostStateM6.empty.toSimple = SimpleStateM6.empty := rfl

/-- Applying caller drops and limit updates between M6 calls satisfies `SimpleStateM6.AfterCallerOps`. -/
theorem hostObsM6_apply_afterCallerOps (obs : HostObsM6) (st : HostStateM6) :
    SimpleStateM6.AfterCallerOps st.toSimple (obs.apply st).toSimple := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro i inp hi
    simp only [HostStateM6.toSimple, HostObsM6.apply] at hi
    split at hi
    · cases hi
    · exact hi
  · intro t cp ht
    simp only [HostStateM6.toSimple, HostObsM6.apply] at ht
    split at ht
    · cases ht
    · exact ht
  · intro m mcp hm
    simp only [HostStateM6.toSimple, HostObsM6.apply] at hm
    split at hm
    · cases hm
    · exact hm
  · intro f fr hf
    simp only [HostStateM6.toSimple, HostObsM6.apply] at hf
    split at hf
    · cases hf
    · exact hf

/-- `MappedBytes` coincides with `BackingBytes` by unfolding `Kernel.flat.mapped_bytes`. -/
theorem mappedBytes_to_backingBytes {backing : Backing} {bytes : List UInt8}
    (h : MappedBytes backing bytes) : BackingBytes backing bytes := by
  rcases h with ⟨s, hs, hb⟩
  exact ⟨s, hs, hb⟩

/-- Convert fine M6 entry arguments to simple-host M6 entry arguments. -/
def argsM6ToSimple : (c : CallM6) → ArgsM6 c → SimpleArgsM6 c
  | .session c, a => PLift.up (SessionArgs.toSimple c a.down)
  | .newRoot _, _ => PUnit.unit
  | .nameNativeModule .., a => PLift.up a.down
  | .enterRootView .., a => PLift.up a.down
  | .beginModuleArtifact .., a => PLift.up a.down
  | .commitModuleArtifact .., a => PLift.up a.down
  | .rollbackModuleArtifact .., a => PLift.up a.down
  | .importModuleArtifact .., a => PLift.up a.down
  | .writeBootstrap .., a => PLift.up a.down
  | .loadBootstrapMapped .., a => (⟨a.1.val, mappedBytes_to_backingBytes a.1.property⟩, a.2)
  | .loadBootstrapMappedRoot .., a => (⟨a.1.val, mappedBytes_to_backingBytes a.1.property⟩, a.2)
  | .freeze _, a => PLift.up a.down
  | .thaw .., a => PLift.up a.down

/-- Convert fine M6 writebacks to simple-host M6 writebacks. -/
def writebackM6ToSimple : (c : CallM6) → (a : ArgsM6 c) → (ret : CallReturnM6 c) →
    WritebackM6 c a ret → SimpleWritebackM6 c (argsM6ToSimple c a) ret
  | .session c, a, ret, w => SessionWriteback.toSimple c a.down ret w
  | .newRoot _, _, _, w => w
  | .nameNativeModule .., _, _, w => w
  | .enterRootView .., _, _, w => w
  | .beginModuleArtifact .., _, _, w => w
  | .commitModuleArtifact .., _, _, w => w
  | .rollbackModuleArtifact .., _, _, w => w
  | .importModuleArtifact .., _, _, w => w
  | .writeBootstrap .., _, _, w => w
  | .loadBootstrapMapped .., _, _, w => w
  | .loadBootstrapMappedRoot .., _, _, w => w
  | .freeze _, _, _, w => w
  | .thaw .., _, _, w => w

/-- Fine M6 argument resolution maps directly to `simpleArgsAtM6` on `st.toSimple`. -/
theorem m6ArgsAt_toSimple {st : HostStateM6} {c : CallM6} {a : ArgsM6 c}
    (h : m6ArgsAt st c a) : simpleArgsAtM6 st.toSimple c (argsM6ToSimple c a) := by
  cases c with
  | session sc =>
    cases sc <;>
      simp only [m6ArgsAt, sessionArgsAtM6, simpleArgsAtM6, simpleArgsAt,
        HostStateM6.toSimple, SimpleStateM6.toSession, argsM6ToSimple, SessionArgs.toSimple] at h ⊢ <;>
      exact h
  | _ => exact h

private theorem m6SessionLeaveState_toSimple {st st' : HostStateM6} {c : Call} {a : SessionArgs c}
    {ret : CallReturn c} {out : SessionWriteback c a ret}
    (h : m6SessionLeaveState st c a ret out = some st') :
    (simpleLeaveState st.toSimple.toSession c (SessionArgs.toSimple c a) ret
      (SessionWriteback.toSimple c a ret out)).map st.toSimple.withSession = some st'.toSimple := by
  cases c with
  | inspect _ _ =>
    simp only [m6SessionLeaveState] at h
    cases h
    rfl
  | _ =>
    simp only [m6SessionLeaveState] at h
    repeat' split at h
    all_goals try cases h
    all_goals simp_all [simpleLeaveState, HostStateM6.toSimple, HostStateM6.allocInput,
      HostStateM6.updateInput, HostStateM6.allocToken, HostStateM6.dropToken,
      SimpleStateM6.toSession, SimpleStateM6.withSession, SimpleState.allocInput,
      SimpleState.updateInput, SimpleState.allocToken, SimpleState.dropToken,
      SessionArgs.toSimple, SessionWriteback.toSimple]
    all_goals first | rfl | exact ⟨rfl, rfl⟩

/-- Fine M6 leave state updates `st.toSimple` identically to `simpleLeaveStateM6`. -/
theorem m6LeaveState_toSimple {st st' : HostStateM6} {c : CallM6} {a : ArgsM6 c}
    {ret : CallReturnM6 c} {out : WritebackM6 c a ret}
    (h : m6LeaveState st c a ret out = some st') :
    simpleLeaveStateM6 st.toSimple c (argsM6ToSimple c a) ret (writebackM6ToSimple c a ret out) =
      some st'.toSimple := by
  cases c with
  | session sc => exact m6SessionLeaveState_toSimple h
  | loadBootstrapMapped _ _ _ _ =>
    simp only [m6LeaveState, loadLeaveState] at h
    cases ret <;> cases out <;> simp only at h <;> (try cases h)
    · split at h
      · cases h
        simp_all [simpleLeaveStateM6, simpleLoadLeaveState, HostStateM6.toSimple,
          HostStateM6.allocInput, SimpleStateM6.allocInput, writebackM6ToSimple]
      · cases h
    · split at h
      · cases h
        simp_all [simpleLeaveStateM6, simpleLoadLeaveState, writebackM6ToSimple]
      · cases h
  | loadBootstrapMappedRoot _ _ _ _ =>
    simp only [m6LeaveState, loadLeaveState] at h
    cases ret <;> cases out <;> simp only at h <;> (try cases h)
    · split at h
      · cases h
        simp_all [simpleLeaveStateM6, simpleLoadLeaveState, HostStateM6.toSimple,
          HostStateM6.allocInput, SimpleStateM6.allocInput, writebackM6ToSimple]
      · cases h
    · split at h
      · cases h
        simp_all [simpleLeaveStateM6, simpleLoadLeaveState, writebackM6ToSimple]
      · cases h
  | _ =>
    simp only [m6LeaveState] at h
    repeat' split at h
    all_goals try cases h
    all_goals simp_all [simpleLeaveStateM6, HostStateM6.toSimple, HostStateM6.allocInput,
      HostStateM6.updateInput, HostStateM6.dropInput, HostStateM6.allocModToken,
      HostStateM6.dropModToken, HostStateM6.allocFrozen, SimpleStateM6.allocInput,
      SimpleStateM6.updateInput, SimpleStateM6.dropInput, SimpleStateM6.allocModToken,
      SimpleStateM6.dropModToken, SimpleStateM6.allocFrozen, argsM6ToSimple, writebackM6ToSimple]

/-! ### 2. Coarse M6 entries, `SameHistories`, `ReadsWithin`, and `writeBootstrap` quiescence -/

/-- The coarse (`pureSignature`) body for each M6 call arm. -/
noncomputable def m6CoarseBody (c : CallM6) (args : ArgsM6 c) :
    Body pureSignature (m6EntryCode c args).Output :=
  match c, args with
  | .session c, args => (coarseEntry c args.down).body
  | .newRoot threads, _ => Leap.Host.Twin.Body.Kernel.parse.Input.new_root threads
  | .nameNativeModule _ idx nm, args =>
      Leap.Host.Twin.Body.Kernel.parse.views.Input.name_native_module args.down.val idx
        (stringToStr nm args.down.property)
  | .enterRootView _ idx nm imports mask, args =>
      Leap.Host.Twin.Body.Kernel.parse.views.Input.enter_root_view args.down.val idx
        (stringToStr nm args.down.property.1)
        (Layered.Stateful.abiSlice imports args.down.property.2.1)
        (Layered.Stateful.abiSlice mask args.down.property.2.2)
  | .beginModuleArtifact _ _, args =>
      Leap.Host.Twin.Body.Kernel.parse.artifact.Input.begin_module_artifact args.down.1 args.down.2.val
  | .commitModuleArtifact _ _ _ prov, args =>
      Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.commit_module_artifact
        args.down.1 args.down.2.1 args.down.2.2.val (abiProvenance prov)
  | .rollbackModuleArtifact _ _, args =>
      Leap.Host.Twin.Body.Kernel.parse.artifact.Input.rollback_module_artifact args.down.1 args.down.2
  | .importModuleArtifact _ _ bytes hash, args =>
      Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.import_module_artifact
        args.down.1 args.down.2.1.val
        (Layered.Stateful.abiBytes bytes args.down.2.2.down)
        (Layered.Stateful.abiDigest hash)
  | .writeBootstrap _ path secs tc, args =>
      Leap.Host.Twin.Body.Kernel.snapshot.write_bootstrap args.down.1 (pathOfString path)
        (abiSections secs args.down.2.down) (Layered.Stateful.abiDigest tc)
  | .loadBootstrapMapped _ secs tc threads, args =>
      Leap.Host.Twin.Body.Kernel.snapshot.load_bootstrap_mapped args.1.val
        (abiSections secs args.2.down) (Layered.Stateful.abiDigest tc) threads
  | .loadBootstrapMappedRoot _ secs tc threads, args =>
      Leap.Host.Twin.Body.Kernel.snapshot.load_bootstrap_mapped_root args.1.val
        (abiSections secs args.2.down) (Layered.Stateful.abiDigest tc) threads
  | .freeze _, args =>
      Leap.Host.Twin.Body.Kernel.snapshot.thaw.freeze args.down
  | .thaw _ threads, args =>
      Leap.Host.Twin.Body.Kernel.snapshot.thaw.thaw args.down threads

set_option maxHeartbeats 2000000 in
-- Unfolding `pureM6Program.entry` across all 13 `CallM6` arms mirrors `CoarseEntry.lean`.
/-- Evaluating `m6CoarseBody` yields an evaluation of `pureM6Program.entry`. -/
theorem m6CoarseBody_pure (c : CallM6) (args : ArgsM6 c) (cs : Cursor pureSignature)
    (ret : CallReturnM6 c) (out : WritebackM6 c args ret)
    (h : (m6CoarseBody c args).eval (m6CoarseBody c args).entry cs =
      .ok ((m6EntryCode c args).pack ⟨ret, out⟩, List.nil)) :
    pureM6Program.entry c (argsM6ToSimple c args) cs =
      .ok (simplePackM6 c (argsM6ToSimple c args) ret (writebackM6ToSimple c args ret out), List.nil) := by
  cases c with
  | session sc => exact (coarseEntry sc args.down).pure cs ret out h
  | newRoot _ => exact h
  | nameNativeModule _ _ _ => exact h
  | enterRootView _ _ _ _ _ => exact h
  | beginModuleArtifact _ _ => exact h
  | commitModuleArtifact _ _ _ _ => exact h
  | rollbackModuleArtifact _ _ => exact h
  | importModuleArtifact _ _ _ _ => exact h
  | writeBootstrap _ _ _ _ => exact h
  | loadBootstrapMapped _ _ _ _ => exact h
  | loadBootstrapMappedRoot _ _ _ _ => exact h
  | freeze _ => exact h
  | thaw _ _ => exact h

/-- Every M6 entry body admits the same histories as its expanded coarse body. -/
theorem m6Entry_sameHistories (c : CallM6) (args : ArgsM6 c) :
    Body.SameHistories (m6EntryCode c args).body ((m6CoarseBody c args).expand Twin.fineOp) := by
  cases c with
  | session sc => exact sessionEntry_sameHistories sc args.down
  | _ => same_histories

/-- Pure sites reachable outside `writeBootstrap` (no file-staging or rename sites). -/
def m6NonFileSite : PureSite → Bool
  | .stagedCreate | .bufWriteAll | .bufStreamPosition | .bufSeek | .bufFlush
  | .bufIntoInner | .fileSyncAll | .fsRename | .fsRemoveFile => false
  | _ => true

/-- Pure sites reachable in `writeBootstrap` (no checkpoint draws, worker pool, or catch closures). -/
def m6WriteBootstrapSite : PureSite → Bool
  | .nextCheckpoint | .checkersRun | .handleWait | .catchWorker _ => false
  | _ => true

/-- Every M6 entry other than `writeBootstrap` reads no file-staging or rename sites. -/
theorem m6CoarseBody_nonFile (c : CallM6) (args : ArgsM6 c)
    (h : ∀ iid p secs tc, c ≠ .writeBootstrap iid p secs tc) :
    (m6CoarseBody c args).ReadsWithin (fun s => m6NonFileSite s = true) := by
  cases c with
  | session sc =>
    cases sc with
    | inspect _ op => cases op <;> reads_within
    | viewOp _ op => cases op <;> reads_within
    | _ => reads_within
  | writeBootstrap iid p secs tc => exact (h iid p secs tc rfl).elim
  | _ => reads_within

/-- Every M6 entry with `CallM6.targetInput c = none` reads no `.nextCheckpoint` site. -/
theorem m6CoarseBody_noTarget_noDraw (c : CallM6) (args : ArgsM6 c)
    (h : CallM6.targetInput c = none) :
    (m6CoarseBody c args).ReadsWithin (fun (s : PureSite) => s ≠ .nextCheckpoint) := by
  cases c with
  | session sc =>
    cases sc <;> simp only [CallM6.targetInput, Leap.Statement.Call.targetInput] at h <;>
      try cases h
    reads_within
  | newRoot _ => reads_within
  | loadBootstrapMapped _ _ _ _ => reads_within
  | loadBootstrapMappedRoot _ _ _ _ => reads_within
  | thaw _ _ => reads_within
  | _ => simp [CallM6.targetInput] at h

/-- `write_bootstrap`'s coarse body reads no draw, pool, or catch sites. -/
theorem writeBootstrap_coarseSites (inp : parse.Input) (dest : std.path.Path)
    (secs : Slice (Std.U32 × Array Std.U8 32#usize)) (tc : Array Std.U8 32#usize) :
    (Leap.Host.Twin.Body.Kernel.snapshot.write_bootstrap inp dest secs tc).ReadsWithin
      (fun s => m6WriteBootstrapSite s = true) := by
  reads_within

/-- `write_bootstrap`'s fine body reads no `.atomicUpdate` site. -/
theorem writeBootstrap_noAtomicUpdate (inp : parse.Input) (dest : std.path.Path)
    (secs : Slice (Std.U32 × Array Std.U8 32#usize)) (tc : Array Std.U8 32#usize) :
    (Leap.Host.Generated.Body.Kernel.snapshot.write_bootstrap inp dest secs tc).ReadsWithin
      (fun (s : Generated.Site) => s ≠ .atomicUpdate) := by
  reads_within

/-- Any returning `.Ok ()` run of `snapshot::write_bootstrap` passed `ensure_quiescent`,
establishing `inp.transaction_failed = false ∧ inp.jobs.val = []` even when the write is unrelied. -/
theorem writeBootstrap_ok_quiescent {inp : parse.Input} {dest : std.path.Path}
    {secs : Slice (Std.U32 × Array Std.U8 32#usize)} {tc : Array Std.U8 32#usize}
    {cs : Cursor pureSignature}
    (h : (Leap.Host.Twin.Body.Kernel.snapshot.write_bootstrap inp dest secs tc).eval
      (Leap.Host.Twin.Body.Kernel.snapshot.write_bootstrap inp dest secs tc).entry cs =
      .ok (.Ok (), [])) :
    inp.transaction_failed = false ∧ inp.jobs.val = [] := by
  rw [Leap.Host.Twin.Body.Kernel.snapshot.write_bootstrap.eq_body] at h
  obtain ⟨r, hr, hcont⟩ := body_bind_lift_ok h
  cases r with
  | Err e =>
    dsimp only at hcont
    obtain ⟨heq, _⟩ := body_lift_ok hcont
    cases Result.ok_injective heq
  | Ok u =>
    unfold parse.Input.ensure_quiescent at hr
    obtain ⟨r0, _, hr⟩ := bind_eq_ok hr
    cases r0 with
    | Err _ =>
      obtain ⟨_, _, hr⟩ := bind_eq_ok hr
      obtain ⟨_, _, hr⟩ := bind_eq_ok hr
      obtain ⟨_, _, hr⟩ := bind_eq_ok hr
      cases Result.ok_injective hr
    | Ok _ =>
      obtain ⟨b, hb, hr⟩ := bind_eq_ok hr
      cases b with
      | false =>
        dsimp only at hr
        obtain ⟨_, _, hr⟩ := bind_eq_ok hr
        cases Result.ok_injective hr
      | true =>
        have hjobs : inp.jobs.val = [] := by
          simp [alloc.vec.Vec.is_empty, List.isEmpty_iff] at hb
          exact hb
        dsimp only at hr
        split at hr
        · split at hr
          · split at hr
            · split at hr
              · obtain ⟨_, _, hr⟩ := bind_eq_ok hr
                cases Result.ok_injective hr
              · rename_i hnf
                exact ⟨Bool.eq_false_iff.mpr hnf, hjobs⟩
            · obtain ⟨_, _, hr⟩ := bind_eq_ok hr
              cases Result.ok_injective hr
          · obtain ⟨_, _, hr⟩ := bind_eq_ok hr
            cases Result.ok_injective hr
        · obtain ⟨_, _, hr⟩ := bind_eq_ok hr
          cases Result.ok_injective hr

/-! ### 3. Replayed `ConcurrentRuntimeM6` states, realized coarse cursor, and `FineRowOK` -/

/-- The sequence of `Resources` along a `ConcurrentRuntimeM6`'s boundary replay. -/
noncomputable def m6States (σ : ConcurrentRuntimeM6) : Nat → Resources σ.code σ.p :=
  Classical.choose σ.replay.states

theorem m6States_zero (σ : ConcurrentRuntimeM6) : m6States σ 0 = σ.base :=
  (Classical.choose_spec σ.replay.states).1

theorem m6States_step (σ : ConcurrentRuntimeM6) {j : Nat} (hj : j < σ.log.length) :
    BoundaryStep (m6PublicOps σ.p) σ.atom (σ.log.take j) (m6States σ j) σ.log[j] (m6States σ (j + 1)) := by
  unfold m6States
  simpa using (Classical.choose_spec σ.replay.states).2 j hj

/-- Activation stack history along `σ.log.take j`. -/
theorem m6History (σ : ConcurrentRuntimeM6) : ∀ j, j ≤ σ.log.length →
    ActivationHistory (σ.log.take j) (m6States σ j).activations := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [List.take_zero, m6States_zero, σ.start.act]
    exact ActivationHistory.empty σ.code
  | succ j ih =>
    intro hj
    rw [List.take_succ_eq_append_getElem (by omega)]
    exact (ih (by omega)).step (m6States_step σ (by omega)).stack

/-- At a `leaveABI` label `σ.log[j]`, the returning activation's `.abi` frame sits on its lane stack. -/
theorem m6AbiMemAtLeave (σ : ConcurrentRuntimeM6) {j : Nat} (hj : j < σ.log.length)
    {owner : Activation σ.p} {c : CallM6} {a : ArgsM6 c} {ret : CallReturnM6 c} {out : WritebackM6 c a ret}
    (hl : σ.log[j] = ⟨owner, .leaveABI c a ret out⟩) :
    ∃ anc f u drops, ⟨owner, anc, .abi c a, f, u, drops⟩ ∈ (m6States σ j).activations.stack owner.lane := by
  have hstep := (m6States_step σ hj).stack
  rw [hl] at hstep
  have hcur := hstep.current
  change BracketStep σ.code owner _ _ (some (.leave c a ret out)) _ _ at hcur
  generalize (m6States σ j).activations.stack owner.lane = st at hcur
  generalize (m6States σ (j + 1)).activations.stack owner.lane = af at hcur
  generalize (m6States σ (j + 1)).activations.nextTicket = nx at hcur
  generalize hop : (some (.leave c a ret out) : Option (Bracket m6ABI σ.p)) = op at hcur
  cases hcur with
  | leave _ =>
    cases hop
    exact ⟨none, _, _, _, List.mem_singleton_self _⟩
  | _ => cases hop

/-- At a `leaveABI` label `σ.log[j]`, the pinned M6 entry code finished on `owner`'s binds before `j`. -/
theorem m6FinishedAtLeave (σ : ConcurrentRuntimeM6) {j : Nat} (hj : j < σ.log.length)
    {owner : Activation σ.p} {c : CallM6} {a : ArgsM6 c} {ret : CallReturnM6 c} {out : WritebackM6 c a ret}
    (hl : σ.log[j] = ⟨owner, .leaveABI c a ret out⟩) :
    (m6EntryCode c a).body.finished (bindEvents owner (σ.log.take j))
      ((m6EntryCode c a).pack ⟨ret, out⟩) := by
  have step := (m6States_step σ hj).stack
  rw [hl] at step
  have h := step.finished_abi (m6History σ j (Nat.le_of_lt hj))
  unfold FinishedAt at h
  rw [σ.pinned.abi c a] at h
  simpa [Entry.events, Entry.resourceLeaf] using h

/-- Realized coarse cursor of a returning M6 call at `σ.log[j]`. -/
theorem m6CoarseCursor (σ : ConcurrentRuntimeM6) {j : Nat} (hj : j < σ.log.length)
    {owner : Activation σ.p} {c : CallM6} {a : ArgsM6 c} {ret : CallReturnM6 c} {out : WritebackM6 c a ret}
    (hl : σ.log[j] = ⟨owner, .leaveABI c a ret out⟩) :
    ∃ cs, (m6CoarseBody c a).eval (m6CoarseBody c a).entry cs = .ok ((m6EntryCode c a).pack ⟨ret, out⟩, List.nil) ∧
      RealizedBy Twin.fineOp (cursorFor owner (σ.log.take j)) cs List.nil := by
  have hfin := (m6Entry_sameHistories c a).finished_iff.1 (m6FinishedAtLeave σ hj hl)
  have hev := Body.finished_eval hfin List.nil
  rw [List.append_nil] at hev
  rw [← bindEvents_replies]
  exact Body.expand_split hev

/-- Every fine reply in `cursorFor owner (σ.log.take j)` satisfies `FineRowOK`. -/
theorem m6Cursor_fineRowOK (σ : ConcurrentRuntimeM6) {j : Nat} (hj : j ≤ σ.log.length)
    (owner : Activation σ.p) : AllReplies FineRowOK (cursorFor owner (σ.log.take j)) := by
  intro rep hmem
  unfold cursorFor at hmem
  obtain ⟨l, hlmem, hfilt⟩ := List.mem_filterMap.mp hmem
  obtain ⟨i, hi, hli⟩ := List.mem_iff_getElem.mp hlmem
  have hil : i < σ.log.length := by
    have : (σ.log.take j).length ≤ j := List.length_take_le j σ.log
    omega
  have hget : σ.log[i] = l := by
    rw [← hli, List.getElem_take]
  have hcells := (m6States_step σ hil).cells
  rw [hget] at hcells
  cases l with
  | mk act obs =>
    cases obs with
    | returnSite r =>
      by_cases heq : act = owner
      · simp [directReply, heq] at hfilt
        subst hfilt
        obtain ⟨-, ⟨preds, heff, -⟩, -⟩ := hcells
        obtain ⟨tls, -, hse⟩ := heff
        exact siteEffect_fineRowOK hse
      · simp [directReply, heq] at hfilt
    | _ => cases hfilt

/-! ### 4. M6 leave/enter positions, checkpoint draws, and `SimpleStepsM6` fold -/

/-- Whether a label is an M6 `leaveABI`. -/
def isLeaveM6 {p : Nat} : Option (Label m6ABI p) → Bool
  | some ⟨_, .leaveABI ..⟩ => true
  | _ => false

/-- Position in `σ.log` of the `k`-th `leaveABI` label. -/
def m6LeavePos (σ : ConcurrentRuntimeM6) (k : Nat) : Nat :=
  ((List.range σ.log.length).filter fun j => isLeaveM6 σ.log[j]?).getD k 0

/-- Position of the matching `enterABI` for the M6 call leaving at `j`. -/
def m6EnterPos (σ : ConcurrentRuntimeM6) (j : Nat) : Nat :=
  ((List.range j).filter fun e =>
    match σ.log[e]?, σ.log[j]? with
    | some l, some l' =>
      match l.observation, l'.observation with
      | .enterABI .., .leaveABI .. => decide (l.activation = l'.activation)
      | _, _ => false
    | _, _ => false).getLastD 0

/-- Successful checkpoint draws of the M6 call leaving at position `j`, in log order. -/
def m6CallDraws (σ : ConcurrentRuntimeM6) (j : Nat) : Draws :=
  match σ.log[j]? with
  | some ⟨owner, .leaveABI c _ _ _⟩ =>
    match CallM6.targetInput c with
    | some iid =>
      ((σ.log.take j).drop (m6EnterPos σ j + 1)).filterMap fun l =>
        match l.drawEvent with
        | some (.returned rec) =>
            if rec.call.lane = owner.lane then rec.answer.map fun o => (iid, (⟨o.toBitVec⟩ : U64)) else none
        | _ => none
    | none => []
  | _ => []

/-- Draws of all M6 calls returning before the `k`-th, newest first. -/
def m6DrawsBefore (σ : ConcurrentRuntimeM6) : Nat → Draws
  | 0 => []
  | k + 1 => (m6CallDraws σ (m6LeavePos σ k)).reverse ++ m6DrawsBefore σ k

/-- `projectLeaveReturnsM6` splits additively over append. -/
private theorem projectLeaveReturnsM6_append {p : Nat} (xs ys : List (Label m6ABI p)) :
    projectLeaveReturnsM6 (xs ++ ys) = projectLeaveReturnsM6 xs ++ projectLeaveReturnsM6 ys := by
  unfold projectLeaveReturnsM6
  exact List.filterMap_append

private theorem projectLeaveReturnsM6_length {p : Nat} (log : List (Label m6ABI p)) :
    (projectLeaveReturnsM6 log).length = ((List.range log.length).filter fun j => isLeaveM6 log[j]?).length := by
  induction log using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append]
    have hcongr : ((List.range l.length).filter fun j => isLeaveM6 (l ++ [x])[j]?) =
        ((List.range l.length).filter fun j => isLeaveM6 l[j]?) := by
      apply List.filter_congr
      intro j hj
      rw [List.getElem?_append_left (List.mem_range.mp hj)]
    rw [hcongr, List.length_append, ← ih, projectLeaveReturnsM6_append, List.length_append]
    congr 1
    obtain ⟨act, obs⟩ := x
    cases obs <;> simp [isLeaveM6, projectLeaveReturnsM6]

/-- If `σ.log = pre ++ [l] ++ post` with `isLeaveM6 (some l) = true` and `(projectLeaveReturnsM6 pre).length = k`,
then `m6LeavePos σ k = pre.length`. -/
private theorem m6LeavePos_of_split (σ : ConcurrentRuntimeM6) {pre post : List (Label m6ABI σ.p)}
    {l : Label m6ABI σ.p} {k : Nat}
    (hsplit : σ.log = pre ++ l :: post) (hl : isLeaveM6 (some l) = true)
    (hk : (projectLeaveReturnsM6 pre).length = k) :
    m6LeavePos σ k = pre.length := by
  unfold m6LeavePos
  have hlen : σ.log.length = pre.length + 1 + post.length := by
    rw [hsplit]; simp; omega
  have hrange : List.range σ.log.length =
      List.range pre.length ++ [pre.length] ++ (List.range post.length).map (· + (pre.length + 1)) := by
    rw [hlen, List.range_add, List.range_add, List.range_one]
    simp [List.append_assoc, Nat.add_comm]
  rw [hrange, List.filter_append, List.filter_append]
  have hpre_congr : ((List.range pre.length).filter fun j => isLeaveM6 σ.log[j]?) =
      ((List.range pre.length).filter fun j => isLeaveM6 pre[j]?) := by
    apply List.filter_congr
    intro j hj
    rw [hsplit, List.getElem?_append_left (List.mem_range.mp hj)]
  have hmid : ([pre.length].filter fun j => isLeaveM6 σ.log[j]?) = [pre.length] := by
    have hat : σ.log[pre.length]? = some l := by
      rw [hsplit, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    simp [hat, hl]
  rw [hpre_congr, hmid]
  have hk_eq : ((List.range pre.length).filter fun j => isLeaveM6 pre[j]?).length = k := by
    rw [← projectLeaveReturnsM6_length, hk]
  have hlt : k < (((List.range pre.length).filter fun j => isLeaveM6 pre[j]?) ++ [pre.length] ++
      ((List.range post.length).map (· + (pre.length + 1))).filter fun j => isLeaveM6 σ.log[j]?).length := by
    simp [hk_eq]
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_left (by simp [hk_eq]),
    List.getElem_append_right (by omega)]
  simp [hk_eq]

/-- `endStateM6 (pref.take (k + 1)) = pref[k].post`. -/
private theorem endStateM6_take_succ {pref : List CallEventM6} {k : Nat} (hk : k < pref.length) :
    endStateM6 (pref.take (k + 1)) = (pref[k]'hk).post := by
  unfold endStateM6
  rw [List.take_succ_eq_append_getElem hk, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  rfl

/-- Fold per-event `SimpleStepM6` proofs along `pref` into `SimpleHost.RunsM6Of pureM6Program relied`. -/
theorem execToConcurrentM6_runsOf_of_steps {b : BuildIdentity} {relied : Nat → Prop}
    {pref : List CallEventM6} {σ : ConcurrentRuntimeM6}
    (hconc : ExecToConcurrentM6 b relied pref σ)
    (hstep : ∀ (k : Nat) (hk : k < pref.length),
      SimpleStepM6 pureM6Program (relied k)
        (m6DrawsBefore σ k) (pref[k]'hk).pre.toSimple
        ⟨(pref[k]'hk).call, (pref[k]'hk).ret⟩
        (pref[k]'hk).post.toSimple (m6DrawsBefore σ (k + 1))) :
    SimpleHost.RunsM6Of pureM6Program relied (pref.map fun ev => ⟨ev.call, ev.ret⟩) := by
  have suffix : ∀ m k, k + m = pref.length →
      SimpleStepsM6 pureM6Program relied k (endStateM6 (pref.take k)).toSimple (m6DrawsBefore σ k)
        ((pref.map fun ev => (⟨ev.call, ev.ret⟩ : EventM6)).drop k) := by
    intro m
    induction m with
    | zero =>
      intro k hk
      rw [List.drop_of_length_le (by simp; omega)]
      exact .nil
    | succ m ih =>
      intro k hk
      have hlt : k < pref.length := by omega
      have hdrop : (pref.map fun ev => (⟨ev.call, ev.ret⟩ : EventM6)).drop k =
          ⟨(pref[k]'hlt).call, (pref[k]'hlt).ret⟩ ::
          ((pref.map fun ev => (⟨ev.call, ev.ret⟩ : EventM6)).drop (k + 1)) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        simp
      rw [hdrop]
      have hpre_eq : (pref[k]'hlt).pre = (pref[k]'hlt).hostObs.apply (endStateM6 (pref.take k)) :=
        (hconc.2.2 k hlt).1
      have hops : SimpleStateM6.AfterCallerOps (endStateM6 (pref.take k)).toSimple (pref[k]'hlt).pre.toSimple := by
        rw [hpre_eq]
        exact hostObsM6_apply_afterCallerOps _ _
      refine .cons hops (hstep k hlt) ?_
      have htail := ih (k + 1) (by omega)
      rwa [endStateM6_take_succ hlt] at htail
  have h0 := suffix pref.length 0 (by omega)
  simp only [List.take_zero, endStateM6, List.getLast?_nil, hostStateM6_empty_toSimple,
    m6DrawsBefore, List.drop_zero] at h0
  exact h0

/-! ### 5. Lockstep coarse/expanded stepping helpers (reused for M6 cursor walk) -/

private theorem m6StepsTo_split_head_read {σ : Signature} {α : Type} {b : Body σ α}
    {f f_end : b.Frame} {rep : ReplyAt σ} {rest : Cursor σ}
    (h : StepsTo b.step f (rep :: rest) f_end List.nil) :
    ∃ (f_r : b.Frame) (res : σ.Reply rep.site → b.Frame),
      StepsTo b.step f List.nil f_r List.nil ∧
      b.next f_r = .read rep.site rep.arg res ∧
      StepsTo b.step (res rep.val) rest f_end List.nil := by
  generalize hq : rep :: rest = q at h
  generalize hsuf : (List.nil : Cursor σ) = suf at h
  induction h with
  | refl _ _ => rw [← hsuf] at hq; cases hq
  | @step f g f_end q q' suf hst htail ih =>
    unfold Body.step at hst
    cases hnf : b.next f with
    | reduce next =>
      simp only [hnf, pureCore] at hst
      obtain ⟨hg, hqq'⟩ := Prod.mk.inj (Result.ok_injective hst)
      cases Sum.inr.inj hg; subst hqq'
      obtain ⟨f_r, res, hpre, hread, hrem⟩ := ih hq hsuf
      subst hsuf
      have h1 : StepsTo b.step f List.nil g List.nil := by
        refine .step ?_ (.refl _ _)
        unfold Body.step; simp [hnf, pureCore]
      exact ⟨f_r, res, h1.trans hpre, hread, hrem⟩
    | read k a res =>
      simp only [hnf, bindCore] at hst
      obtain ⟨⟨v, r'⟩, htr, hpc⟩ := bind_eq_ok hst
      obtain ⟨hg, hqq'⟩ := Prod.mk.inj (Result.ok_injective hpc)
      cases Sum.inr.inj hg; subst hqq'
      obtain ⟨t, hq_eq⟩ := (takeReply_ok_iff ..).1 htr
      rw [← hq] at hq_eq
      obtain ⟨rfl, rfl⟩ := List.cons.inj hq_eq
      subst hsuf
      exact ⟨f, res, .refl _ _, hnf, htail⟩
    | done _ =>
      simp only [hnf, pureCore] at hst
      cases (Prod.mk.inj (Result.ok_injective hst)).1
    | fail _ | diverge | unwind _ | abort _ => simp [hnf] at hst

private theorem m6StepsTo_lift_expand_pure {σ τ : Signature} {α : Type} {b : Body σ α}
    {op : (k : σ.Site) → σ.Arg k → Body τ (σ.Reply k)} {f f' : b.Frame}
    (h : StepsTo b.step f List.nil f' List.nil) :
    StepsTo (b.expand op).step (.caller f) List.nil (.caller f') List.nil := by
  have aux : ∀ {f f' : b.Frame} {q suf : Cursor σ},
      StepsTo b.step f q f' suf → q = List.nil → suf = List.nil →
      StepsTo (b.expand op).step (.caller f) List.nil (.caller f') List.nil := by
    intro f f' q suf h
    induction h with
    | refl _ _ => intro _ _; exact .refl _ _
    | @step f g f' q q' suf hst htail ih =>
      intro hq hsuf; subst hq
      unfold Body.step at hst
      cases hnf : b.next f with
      | reduce next =>
        simp only [hnf, pureCore] at hst
        obtain ⟨hg, hqq'⟩ := Prod.mk.inj (Result.ok_injective hst)
        cases Sum.inr.inj hg; subst hqq'
        refine .step ?_ (ih rfl hsuf)
        unfold Body.step; simp [Body.expand, hnf, pureCore]
      | read k a res =>
        simp only [hnf, bindCore] at hst
        obtain ⟨⟨v, r'⟩, htr, _⟩ := bind_eq_ok hst
        obtain ⟨_, hcontra⟩ := (takeReply_ok_iff ..).1 htr
        cases hcontra
      | done _ =>
        simp only [hnf, pureCore] at hst
        cases (Prod.mk.inj (Result.ok_injective hst)).1
      | fail _ | diverge | unwind _ | abort _ => simp [hnf] at hst
  exact aux h rfl rfl

private theorem m6StepsTo_lift_expand_inOp {σ τ : Signature} {α : Type} {b : Body σ α}
    {op : (k : σ.Site) → σ.Arg k → Body τ (σ.Reply k)}
    {k : σ.Site} {arg : σ.Arg k} {res : σ.Reply k → b.Frame}
    {g₁ g₂ : (op k arg).Frame} {q suf : Cursor τ}
    (h : StepsTo (op k arg).step g₁ q g₂ suf) :
    StepsTo (b.expand op).step (.inOp k arg res g₁) q (.inOp k arg res g₂) suf := by
  induction h with
  | refl _ _ => exact .refl _ _
  | @step g₁ g_mid g₂ q q' suf hst htail ih =>
    unfold Body.step at hst
    cases hnf : (op k arg).next g₁ with
    | reduce next =>
      simp only [hnf, pureCore] at hst
      obtain ⟨hg, hqq'⟩ := Prod.mk.inj (Result.ok_injective hst)
      cases Sum.inr.inj hg; subst hqq'
      refine .step ?_ ih
      unfold Body.step; simp [Body.expand, hnf, pureCore]
    | read k' a' res' =>
      simp only [hnf, bindCore] at hst
      obtain ⟨⟨v, r'⟩, htr, hpc⟩ := bind_eq_ok hst
      obtain ⟨hg, hqq'⟩ := Prod.mk.inj (Result.ok_injective hpc)
      cases Sum.inr.inj hg; subst hqq'
      refine .step ?_ ih
      unfold Body.step; simp only [Body.expand, hnf, bindCore]
      rw [htr]; simp [pureCore]
    | done _ =>
      simp only [hnf, pureCore] at hst
      cases (Prod.mk.inj (Result.ok_injective hst)).1
    | fail _ | diverge | unwind _ | abort _ => simp [hnf] at hst

private theorem m6StepsTo_expand_op_done {σ τ : Signature} {α : Type} {b : Body σ α}
    {op : (k : σ.Site) → σ.Arg k → Body τ (σ.Reply k)}
    {k : σ.Site} {arg : σ.Arg k} {res : σ.Reply k → b.Frame}
    {pre : Cursor τ} {val : σ.Reply k}
    (hev : (op k arg).eval (op k arg).entry pre = .ok (val, List.nil)) :
    StepsTo (b.expand op).step (.inOp k arg res (op k arg).entry) pre (.caller (res val)) List.nil := by
  obtain ⟨g_done, hst, hdone⟩ := Body.eval_to_stepsTo (op k arg) _ _ _ _ hev
  have h1 := m6StepsTo_lift_expand_inOp (b := b) (op := op) (k := k) (arg := arg) (res := res) hst
  refine h1.trans (.step ?_ (.refl _ _))
  unfold Body.step; simp [Body.expand, hdone, pureCore]

/-! ### 6. Live worker-handle provenance (`M6LiveHandle`) and `.checkersRun` -/

/-- The mutex cell counter never decreases along a `ConcurrentRuntimeM6` replay. -/
theorem m6MutexNext_mono (σ : ConcurrentRuntimeM6) {i j : Nat} (hij : i ≤ j) (hj : j ≤ σ.log.length) :
    (m6States σ i).cells.stdMutexes.nextId ≤ (m6States σ j).cells.stdMutexes.nextId := by
  induction j, hij using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ j _ ih =>
    obtain ⟨-, ⟨preds, heff, -⟩, -⟩ := (m6States_step σ (j := j) (by omega)).cells
    exact Nat.le_trans (ih (by omega)) (cellEffect_mutexNext_le heff)

private theorem cellStep_mutexNew_handle {A : ABI} {p : Nat} {atom : AtomicExecution p}
    {pos : Nat} {s t : CellState p} {act : Activation p}
    {a : Arg (.mutexNew .handle)} {m : Reply (.mutexNew .handle)} {tk : Nat}
    (h : CellStep (A := A) atom pos s ⟨act, .returnSite ⟨.mutexNew .handle, a, m, tk⟩⟩ t) :
    m.cell = s.stdMutexes.nextId ∧ t.stdMutexes.nextId = s.stdMutexes.nextId + 1 := by
  obtain ⟨-, ⟨preds, heff, -⟩, -⟩ := h
  obtain ⟨tls, -, hse⟩ := heff
  unfold SiteEffect at hse
  obtain ⟨hm, ht, -⟩ := hse
  refine ⟨by rw [hm], ?_⟩
  have := congrArg (fun c : CellState p => c.stdMutexes.nextId) ht
  simpa [StdMutexState.alloc, StdMutexState.set] using this

/-- Two pool handles created at different log positions in `σ` hold distinct mutex cells. -/
theorem m6Handle_cells_ne (σ : ConcurrentRuntimeM6) {i j : Nat} (hij : i < j)
    {act₁ act₂ : Activation σ.p} {a₁ a₂ : Arg (.mutexNew .handle)}
    {m₁ m₂ : Reply (.mutexNew .handle)} {tk₁ tk₂ : Nat}
    (h₁ : σ.log[i]? = some ⟨act₁, .returnSite ⟨.mutexNew .handle, a₁, m₁, tk₁⟩⟩)
    (h₂ : σ.log[j]? = some ⟨act₂, .returnSite ⟨.mutexNew .handle, a₂, m₂, tk₂⟩⟩) :
    m₁.cell ≠ m₂.cell := by
  obtain ⟨hi, hl₁⟩ := List.getElem?_eq_some_iff.mp h₁
  obtain ⟨hjl, hl₂⟩ := List.getElem?_eq_some_iff.mp h₂
  have s₁ := (m6States_step σ hi).cells
  rw [hl₁] at s₁
  have s₂ := (m6States_step σ hjl).cells
  rw [hl₂] at s₂
  obtain ⟨c₁, n₁⟩ := cellStep_mutexNew_handle s₁
  obtain ⟨c₂, -⟩ := cellStep_mutexNew_handle s₂
  have mono := m6MutexNext_mono σ (show i + 1 ≤ j by omega) (by omega)
  omega

/-- Provenance witness for a live worker handle `(h, work)` created by `owner`'s `.checkersRun`
inside `(m6CoarseBody c0 a0).expand Twin.fineOp`. -/
structure M6LiveHandle (σ : ConcurrentRuntimeM6) (owner : Activation σ.p) (c0 : CallM6) (a0 : ArgsM6 c0)
    (h : WorkHandle) (work : parse.Work) where
  channelPos : Nat
  mutexPos : Nat
  channelPos_lt_mutexPos : channelPos < mutexPos
  mutexPos_lt_log : mutexPos < σ.log.length
  resultTx : std.sync.mpsc.Sender WorkerValue
  resultRx : std.sync.mpsc.Receiver WorkerValue
  channelTicket : Nat
  mutexTicket : Nat
  log_channelNew :
    σ.log[channelPos]'(by omega) =
      ⟨owner, .returnSite ⟨.channelNew .result, (), (resultTx, resultRx), channelTicket⟩⟩
  log_mutexNew :
    σ.log[mutexPos]'mutexPos_lt_log =
      ⟨owner, .returnSite ⟨.mutexNew .handle, resultRx, h, mutexTicket⟩⟩
  checkers : parse.checkers.Checkers
  cont : PureSite.Reply .checkersRun → (m6CoarseBody c0 a0).Frame
  stepsTo_checkersRun : StepsTo ((m6CoarseBody c0 a0).expand Twin.fineOp).step
    (.caller (m6CoarseBody c0 a0).entry)
    (cursorFor owner (σ.log.take channelPos))
    (.inOp .checkersRun (checkers, work) cont (Twin.fineOp .checkersRun (checkers, work)).entry) List.nil

/-- Construct an `M6LiveHandle` witness and advance `p_cur` at a `.checkersRun` returning `.Ok h`. -/
theorem m6CheckersRun_liveHandle (σ : ConcurrentRuntimeM6)
    {j p_cur : Nat} (hpj : p_cur ≤ j) (hj : j ≤ σ.log.length)
    {owner : Activation σ.p} {c0 : CallM6} {a0 : ArgsM6 c0}
    {c : parse.checkers.Checkers} {work : parse.Work}
    {res : PureSite.Reply .checkersRun → (m6CoarseBody c0 a0).Frame}
    (hsteps_cur : StepsTo ((m6CoarseBody c0 a0).expand Twin.fineOp).step
      (.caller (m6CoarseBody c0 a0).entry)
      (cursorFor owner (σ.log.take p_cur))
      (.inOp .checkersRun (c, work) res (Twin.fineOp .checkersRun (c, work)).entry) List.nil)
    {q mid : Cursor Generated.signature} {h : WorkHandle}
    (hrun : (Twin.fineOp .checkersRun (c, work)).eval (Twin.fineOp .checkersRun (c, work)).entry q = .ok (.Ok h, mid))
    (hcur : cursorFor owner (σ.log.take j) = cursorFor owner (σ.log.take p_cur) ++ q) :
    ∃ (p_next : Nat) (lh : M6LiveHandle σ owner c0 a0 h work),
      p_cur ≤ lh.mutexPos ∧ lh.mutexPos < p_next ∧ p_next ≤ j ∧
      cursorFor owner (σ.log.take j) = cursorFor owner (σ.log.take p_next) ++ mid := by
  obtain ⟨tx, rx, t_ch, q1, startRes, q2, rfl, hstart, hcases⟩ := checkersRun_fine hrun
  rcases hcases with ⟨_, _, hcontra, _⟩ | ⟨rfl, h', t_mx, rfl, hh⟩
  · cases hcontra
  cases hh
  obtain ⟨p_ch, hpch_ge, hpch_lt, hlog_ch, hcur_ch, hrem_ch⟩ := cursorFor_split_head owner σ.log hpj hj hcur
  obtain ⟨pre_st, hq1_eq, -⟩ := Body.eval_truncate _ hstart
  rw [hq1_eq] at hrem_ch
  obtain ⟨p_st, hpst_ge, hpst_le, -, hrem_st⟩ := cursorFor_advance owner σ.log pre_st (by omega) hj hrem_ch
  obtain ⟨p_mx, hpmx_ge, hpmx_lt, hlog_mx, -, hrem_mx⟩ := cursorFor_split_head owner σ.log hpst_le hj hrem_st
  refine ⟨p_mx + 1,
    ⟨p_ch, p_mx, by omega, by omega, tx, rx, t_ch, t_mx, hlog_ch, hlog_mx, c, res, by rw [hcur_ch]; exact hsteps_cur⟩,
    show p_cur ≤ p_mx by omega, Nat.lt_succ_self p_mx, by omega, hrem_mx⟩

/-- M6 `(B)` at `.checkersRun`: `ReplyOK.runOk` (handle freshness via `m6Handle_cells_ne`) and `ReplyOK.runErr`. -/
theorem m6CheckersRun_replyOK (σ : ConcurrentRuntimeM6)
    {j p_cur : Nat} (hpj : p_cur ≤ j) (hj : j ≤ σ.log.length)
    {owner : Activation σ.p} {c0 : CallM6} {a0 : ArgsM6 c0}
    {c : parse.checkers.Checkers} {work : parse.Work}
    {res : PureSite.Reply .checkersRun → (m6CoarseBody c0 a0).Frame}
    (hsteps_cur : StepsTo ((m6CoarseBody c0 a0).expand Twin.fineOp).step
      (.caller (m6CoarseBody c0 a0).entry)
      (cursorFor owner (σ.log.take p_cur))
      (.inOp .checkersRun (c, work) res (Twin.fineOp .checkersRun (c, work)).entry) List.nil)
    {q mid : Cursor Generated.signature} {ret : PureSite.Reply .checkersRun}
    (hrun : (Twin.fineOp .checkersRun (c, work)).eval (Twin.fineOp .checkersRun (c, work)).entry q = .ok (ret, mid))
    (hcur : cursorFor owner (σ.log.take j) = cursorFor owner (σ.log.take p_cur) ++ q)
    (own : Option InputId) (s : ReplyState)
    (hlives : ∀ hw ∈ s.handles, ∃ lh : M6LiveHandle σ owner c0 a0 hw.1 hw.2, lh.mutexPos < p_cur) (tk : Nat) :
    match ret with
    | .Ok h =>
        ∃ (p_next : Nat) (lh : M6LiveHandle σ owner c0 a0 h work),
          p_cur ≤ p_next ∧ p_next ≤ j ∧ lh.mutexPos < p_next ∧
          cursorFor owner (σ.log.take j) = cursorFor owner (σ.log.take p_next) ++ mid ∧
          ReplyOK pureM6Program.closures own s ⟨.checkersRun, (c, work), .Ok h, tk⟩
            { s with handles := (h, work) :: s.handles }
    | .Err e =>
        ∃ p_next, p_cur ≤ p_next ∧ p_next ≤ j ∧
          cursorFor owner (σ.log.take j) = cursorFor owner (σ.log.take p_next) ++ mid ∧
          ReplyOK pureM6Program.closures own s ⟨.checkersRun, (c, work), .Err e, tk⟩ s := by
  cases ret with
  | Err e =>
    obtain ⟨pre, hq_eq, -⟩ := Body.eval_truncate _ hrun
    rw [hq_eq] at hcur
    obtain ⟨p_next, h1, h2, -, hrem⟩ := cursorFor_advance owner σ.log pre hpj hj hcur
    exact ⟨p_next, h1, h2, hrem, .runErr⟩
  | Ok h =>
    obtain ⟨p_next, lh, hpmx_ge, hpmx_lt, hpnext_le, hrem⟩ :=
      m6CheckersRun_liveHandle σ hpj hj hsteps_cur hrun hcur
    have hfresh : ∀ hw ∈ s.handles, hw.1 ≠ h := by
      intro hw hhw_mem hhw_eq
      obtain ⟨lh', hlh'_lt⟩ := hlives hw hhw_mem
      have hne := m6Handle_cells_ne σ (show lh'.mutexPos < lh.mutexPos by omega)
        (by rw [List.getElem?_eq_getElem lh'.mutexPos_lt_log]; exact congrArg some lh'.log_mutexNew)
        (by rw [List.getElem?_eq_getElem lh.mutexPos_lt_log]; exact congrArg some lh.log_mutexNew)
      exact hne (by rw [hhw_eq])
    exact ⟨p_next, lh, by omega, hpnext_le, hpmx_lt, hrem, .runOk hfresh⟩

/-! ### 7. Open M6 Layer (B) obligations called directly by the spine -/

/-- M6 §8.1 page-cache reply rule (`stateful-layer-m6.md` §8.1): at any realized `.pagesGet k` step
along a returning M6 ABI activation `owner` running `m6CoarseBody c0 a0` at log prefix
`σ.log.take p_start .. σ.log.take p_end` (including any suspended workers in the concurrent prefix),
the returned value satisfies `ReplyOK pureM6Program.closures own s ⟨.pagesGet k, arg, reply, tk⟩ s`. -/
theorem m6_pagesGet_replyOK (σ : ConcurrentRuntimeM6) {p_start p_end j : Nat}
    (hle : p_start ≤ p_end) (hp : p_end ≤ j) (hj : j < σ.log.length)
    {owner : Activation σ.p} {c0 : CallM6} {a0 : ArgsM6 c0}
    (habi : ∃ anc f u drops, ⟨owner, anc, .abi c0 a0, f, u, drops⟩ ∈ (m6States σ j).activations.stack owner.lane)
    {k : PageRecordKind}
    {arg : PureSite.Arg (.pagesGet k)} {res : PureSite.Reply (.pagesGet k) → (m6CoarseBody c0 a0).Frame}
    {reply : PureSite.Reply (.pagesGet k)} {tk : Nat} {pre_op : Cursor Generated.signature}
    (hexp : StepsTo ((m6CoarseBody c0 a0).expand Twin.fineOp).step (.caller (m6CoarseBody c0 a0).entry)
      (cursorFor owner (σ.log.take p_start))
      (.inOp (.pagesGet k) arg res (Twin.fineOp (.pagesGet k) arg).entry) List.nil)
    (hcur : cursorFor owner (σ.log.take p_end) = cursorFor owner (σ.log.take p_start) ++ pre_op)
    (hrun : (Twin.fineOp (.pagesGet k) arg).eval (Twin.fineOp (.pagesGet k) arg).entry pre_op = .ok (reply, List.nil))
    (own : Option InputId) (s : ReplyState) :
    ReplyOK pureM6Program.closures own s ⟨.pagesGet k, arg, reply, tk⟩ s := by
  sorry

/-- M6 §4.1 relied `writeBootstrap` publication (`stateful-layer-m6.md` §4.1):
given the coarse evaluation `hcs`, fine realization `hreal`, site bound `hsites`, and
`RenamedContentM6` for a relied `.Ok bytes` `writeBootstrap` call, its coarse cursor obeys
`SimpleReplies` from `⟨draws, [], none, none⟩` to a state with `published = some (bytes.map u8OfUInt8)`. -/
theorem m6_writeBootstrap_relied_replies (σ : ConcurrentRuntimeM6)
    {owner : Activation σ.p} {prior inner later : List (Label m6ABI σ.p)}
    {iid : InputId} {path : String} {secs : List (U32 × Model.Digest)} {tc : Model.Digest}
    {bytes : List UInt8}
    {args : ArgsM6 (.writeBootstrap iid path secs tc)}
    {out : WritebackM6 (.writeBootstrap iid path secs tc) args (.Ok bytes)}
    {cs : Cursor pureSignature} (draws : Draws)
    (hsplit : σ.log = prior ++ ⟨owner, .enterABI (.writeBootstrap iid path secs tc) args⟩ ::
      (inner ++ ⟨owner, .leaveABI (.writeBootstrap iid path secs tc) args (.Ok bytes) out⟩ :: later))
    (hcs : (m6CoarseBody (.writeBootstrap iid path secs tc) args).eval
      (m6CoarseBody (.writeBootstrap iid path secs tc) args).entry cs =
      .ok ((m6EntryCode (.writeBootstrap iid path secs tc) args).pack ⟨.Ok bytes, out⟩, List.nil))
    (hreal : RealizedBy Twin.fineOp
      (cursorFor owner (σ.log.take (prior.length + 1 + inner.length))) cs List.nil)
    (hsites : AllReplies (fun x => m6WriteBootstrapSite x.site = true) cs)
    (hrenamed : RenamedContentM6 σ owner (prior ++ [⟨owner, .enterABI (.writeBootstrap iid path secs tc) args⟩])
      inner (⟨owner, .leaveABI (.writeBootstrap iid path secs tc) args (.Ok bytes) out⟩ :: later)
      (pathOfString path) bytes True) :
    ∃ staged',
      SimpleReplies pureM6Program.closures (some iid) ⟨draws, [], none, none⟩ cs
        ⟨draws, [], staged', some (bytes.map u8OfUInt8)⟩ := by
  sorry

/-- A `writeBootstrap` call performs no `.atomicUpdate` (`writeBootstrap_noAtomicUpdate`),
so its `m6CallDraws` is empty. -/
theorem m6_writeBootstrap_noDraws (σ : ConcurrentRuntimeM6) {j : Nat} (hj : j < σ.log.length)
    {owner : Activation σ.p} {iid : InputId} {path : String} {secs : List (U32 × Model.Digest)}
    {tc : Model.Digest} {args : ArgsM6 (.writeBootstrap iid path secs tc)}
    {ret : CallReturnM6 (.writeBootstrap iid path secs tc)}
    {out : WritebackM6 (.writeBootstrap iid path secs tc) args ret}
    (hl : σ.log[j] = ⟨owner, .leaveABI (.writeBootstrap iid path secs tc) args ret out⟩) :
    m6CallDraws σ j = [] := by
  sorry

/-- M6 counterpart of `Run.fineDraws_cursorFor` (`Host/SessionDraws.lean`): the draws recorded in
`owner`'s fine cursor up to `leaveABI` equal `m6CallDraws σ j`. -/
theorem m6_fineDraws_cursorFor (σ : ConcurrentRuntimeM6) {j : Nat} (hj : j < σ.log.length)
    {owner : Activation σ.p} {c : CallM6} {a : ArgsM6 c} {ret : CallReturnM6 c} {out : WritebackM6 c a ret}
    {iid : InputId}
    (hl : σ.log[j] = ⟨owner, .leaveABI c a ret out⟩)
    (hti : CallM6.targetInput c = some iid) :
    fineDraws iid (cursorFor owner (σ.log.take j)) = m6CallDraws σ j := by
  sorry

/-- M6 counterpart of `Run.callDraws_fresh` (`Host/SessionDraws.lean`): every draw in `m6CallDraws`
at leave `k` is fresh against earlier draws of this call and all draws of calls returning before `k`. -/
theorem m6_callDraws_fresh (σ : ConcurrentRuntimeM6) {k : Nat}
    {j : Nat} (hj : j < σ.log.length) (hjk : j = m6LeavePos σ k)
    {owner : Activation σ.p} {c : CallM6} {a : ArgsM6 c} {ret : CallReturnM6 c} {out : WritebackM6 c a ret}
    {iid : InputId}
    (hl : σ.log[j] = ⟨owner, .leaveABI c a ret out⟩)
    (hti : CallM6.targetInput c = some iid)
    {m : Nat} {o : U64} (hm : (m6CallDraws σ j)[m]? = some (iid, o)) :
    FreshDraw (((m6CallDraws σ j).take m).reverse ++ m6DrawsBefore σ k) iid o := by
  sorry

/-- M6 counterpart of `Run.catchWorker_replyOK` (`Host/SessionCatch.lean`): a realized
`.catchWorker ck` step obeys `ReplyOK.catchOk` or `ReplyOK.catchErr`, preserving `s`. -/
theorem m6_catchWorker_replyOK (σ : ConcurrentRuntimeM6) {p_start p_end j : Nat}
    (hle : p_start ≤ p_end) (hp : p_end ≤ j) (hj : j < σ.log.length)
    {owner : Activation σ.p} {ck : CatchKind}
    {arg : PureSite.Arg (.catchWorker ck)} {reply : PureSite.Reply (.catchWorker ck)} {tk : Nat}
    {pre_op : Cursor Generated.signature}
    (hcur : cursorFor owner (σ.log.take p_end) = cursorFor owner (σ.log.take p_start) ++ pre_op)
    (hrun : (Twin.fineOp (.catchWorker ck) arg).eval (Twin.fineOp (.catchWorker ck) arg).entry pre_op =
      .ok (reply, []))
    (own : Option InputId) (s : ReplyState) :
    ReplyOK pureM6Program.closures own s ⟨.catchWorker ck, arg, reply, tk⟩ s := by
  sorry

/-- M6 counterpart of `coarseEntry_handlesBalanced` (`Host/SessionPoolHandles.lean`):
every non-`writeBootstrap` M6 coarse entry balances its worker-pool handles. -/
theorem m6_coarseEntry_handlesBalanced (c : CallM6) (a : ArgsM6 c)
    (h : ∀ iid p secs tc, c ≠ .writeBootstrap iid p secs tc) :
    HandlesBalanced (m6CoarseBody c a) := by
  cases c with
  | session sc => exact coarseEntry_handlesBalanced sc a.down
  | writeBootstrap iid p secs tc => exact (h iid p secs tc rfl).elim
  | _ => sorry

/-- M6 counterpart of `Run.handleWait_replyOK` (`Host/SessionPoolBody.lean`): both `waitOk` and
`waitLost` at a realized `.handleWait` step whose handle `(h, work)` carries an `M6LiveHandle`
registered strictly before `p_cur`. -/
theorem m6_handleWait_replyOK (σ : ConcurrentRuntimeM6) {p_cur j : Nat}
    (hpj : p_cur ≤ j) (hj : j < σ.log.length)
    {owner : Activation σ.p} {c0 : CallM6} {a0 : ArgsM6 c0}
    (habi : ∃ anc f u drops, ⟨owner, anc, .abi c0 a0, f, u, drops⟩ ∈ (m6States σ j).activations.stack owner.lane)
    {h : WorkHandle} {work : parse.Work}
    (lh : M6LiveHandle σ owner c0 a0 h work) (hlh_lt : lh.mutexPos < p_cur)
    {q mid : Cursor Generated.signature} {ret : PureSite.Reply .handleWait}
    (hrun : (Twin.fineOp .handleWait h).eval (Twin.fineOp .handleWait h).entry q = .ok (ret, mid))
    (hcur : cursorFor owner (σ.log.take j) = cursorFor owner (σ.log.take p_cur) ++ q)
    (own : Option InputId) {s : ReplyState} {hs' : List (WorkHandle × parse.Work)}
    (hperm : List.Perm s.handles ((h, work) :: hs')) (tk : Nat) :
    ReplyOK pureM6Program.closures own s ⟨.handleWait, h, ret, tk⟩ { s with handles := hs' } := by
  sorry

/-! ### 8. Per-step non-draw dispatch and cursor walk -/

/-- One non-draw, non-file coarse reply along a non-`writeBootstrap` M6 entry satisfies `ReplyOK`,
advancing the log prefix `p_cur → p_next`, the pool-handle list `hs → hs'`, and the live-handle
provenance invariant. -/
private theorem m6NonDraw_step (σ : ConcurrentRuntimeM6) {p_cur j : Nat} (hpj : p_cur ≤ j)
    (hj : j < σ.log.length) {owner : Activation σ.p} {c0 : CallM6} {a0 : ArgsM6 c0}
    (habi : ∃ anc f u drops, ⟨owner, anc, .abi c0 a0, f, u, drops⟩ ∈ (m6States σ j).activations.stack owner.lane)
    {key : PureSite} (hne : key ≠ .nextCheckpoint) (hsite : m6NonFileSite key = true)
    {arg : PureSite.Arg key} {reply : PureSite.Reply key} {tk : Nat}
    {res : PureSite.Reply key → (m6CoarseBody c0 a0).Frame}
    {q mid : Cursor Generated.signature}
    (hexp : StepsTo ((m6CoarseBody c0 a0).expand Twin.fineOp).step (.caller (m6CoarseBody c0 a0).entry)
      (cursorFor owner (σ.log.take p_cur))
      (.inOp key arg res (Twin.fineOp key arg).entry) List.nil)
    (hrun : (Twin.fineOp key arg).eval (Twin.fineOp key arg).entry q = .ok (reply, mid))
    (hcur : cursorFor owner (σ.log.take j) = cursorFor owner (σ.log.take p_cur) ++ q)
    {hs hs' : List (WorkHandle × parse.Work)}
    (hps : PoolStep hs ⟨key, arg, reply, tk⟩ hs')
    (hlives : ∀ hw ∈ hs, ∃ lh : M6LiveHandle σ owner c0 a0 hw.1 hw.2, lh.mutexPos < p_cur)
    (own : Option InputId) :
    ∃ p_next, p_cur ≤ p_next ∧ p_next ≤ j ∧
      cursorFor owner (σ.log.take j) = cursorFor owner (σ.log.take p_next) ++ mid ∧
      (∀ hw ∈ hs', ∃ lh : M6LiveHandle σ owner c0 a0 hw.1 hw.2, lh.mutexPos < p_next) ∧
      ∀ base, ReplyOK pureM6Program.closures own ⟨base, hs, none, none⟩ ⟨key, arg, reply, tk⟩
        ⟨base, hs', none, none⟩ := by
  obtain ⟨pre_op, hq_eq, hrun_pre⟩ := Body.eval_truncate _ hrun
  obtain ⟨p_adv, h1, h2, -, hrem_adv⟩ :=
    cursorFor_advance owner σ.log pre_op hpj (Nat.le_of_lt hj) (hq_eq ▸ hcur)
  have hcur_adv : cursorFor owner (σ.log.take p_adv) = cursorFor owner (σ.log.take p_cur) ++ pre_op := by
    have hEq : cursorFor owner (σ.log.take p_adv) ++ mid =
        (cursorFor owner (σ.log.take p_cur) ++ pre_op) ++ mid := by
      rw [← hrem_adv, hcur, hq_eq, List.append_assoc]
    exact List.append_cancel_right hEq
  have hpre_ok : AllReplies FineRowOK pre_op := by
    have hall := m6Cursor_fineRowOK σ (Nat.le_of_lt hj) owner
    rw [hcur, hq_eq] at hall
    intro r hr
    exact hall r (List.mem_append_right _ (List.mem_append_left _ hr))
  cases hks : keepsReplyState key with
  | true =>
    have hhs : hs' = hs := by
      cases hps with
      | runOk => cases hks
      | runErr => cases hks
      | wait _ => cases hks
      | other _ => rfl
    subst hs'
    refine ⟨p_adv, h1, h2, hrem_adv, ?_, fun base =>
      fineOp_replyOK_stateless pureM6Program.closures own hks hrun_pre hpre_ok ⟨base, hs, none, none⟩ tk⟩
    intro hw hhw
    obtain ⟨lh, hlt⟩ := hlives hw hhw
    exact ⟨lh, by omega⟩
  | false =>
    cases key with
    | nextCheckpoint => exact absurd rfl hne
    | stagedCreate | bufWriteAll | bufStreamPosition | bufSeek | bufFlush
    | bufIntoInner | fileSyncAll | fsRename | fsRemoveFile =>
      simp [m6NonFileSite] at hsite
    | pagesGet rk =>
      have hhs : hs' = hs := by cases hps; rfl
      subst hs'
      refine ⟨p_adv, h1, h2, hrem_adv, ?_, fun base =>
        m6_pagesGet_replyOK σ h1 h2 hj habi hexp hcur_adv hrun_pre own ⟨base, hs, none, none⟩⟩
      intro hw hhw
      obtain ⟨lh, hlt⟩ := hlives hw hhw
      exact ⟨lh, by omega⟩
    | catchWorker ck =>
      have hhs : hs' = hs := by cases hps; rfl
      subst hs'
      refine ⟨p_adv, h1, h2, hrem_adv, ?_, fun base =>
        m6_catchWorker_replyOK σ h1 h2 hj hcur_adv hrun_pre own ⟨base, hs, none, none⟩⟩
      intro hw hhw
      obtain ⟨lh, hlt⟩ := hlives hw hhw
      exact ⟨lh, by omega⟩
    | checkersRun =>
      obtain ⟨c_ch, work⟩ := arg
      have hcr := m6CheckersRun_replyOK σ hpj (Nat.le_of_lt hj) hexp hrun hcur own ⟨[], hs, none, none⟩ hlives tk
      cases reply with
      | Ok h =>
        obtain ⟨p_next, lh, hp1, hp2, hpmx_lt, hrem, hrok⟩ := hcr
        have hhs : hs' = (h, work) :: hs := by
          cases hps with
          | runOk => rfl
          | other hnp => simp [noPoolSite] at hnp
        subst hhs
        have hfresh : ∀ p ∈ hs, p.1 ≠ h := by
          cases hrok with
          | runOk hf => exact hf
        refine ⟨p_next, hp1, hp2, hrem, ?_, fun base => .runOk hfresh⟩
        intro hw hhw
        rcases List.mem_cons.mp hhw with rfl | htail
        · exact ⟨lh, hpmx_lt⟩
        · obtain ⟨lh', hlt'⟩ := hlives hw htail
          exact ⟨lh', by omega⟩
      | Err e =>
        obtain ⟨p_next, hp1, hp2, hrem, -⟩ := hcr
        have hhs : hs' = hs := by
          cases hps with
          | runErr => rfl
          | other hnp => simp [noPoolSite] at hnp
        subst hhs
        refine ⟨p_next, hp1, hp2, hrem, ?_, fun base => .runErr⟩
        intro hw hhw
        obtain ⟨lh', hlt'⟩ := hlives hw hhw
        exact ⟨lh', by omega⟩
    | handleWait =>
      cases hps with
      | other hnp => simp [noPoolSite] at hnp
      | wait hperm =>
        obtain ⟨lh, hlh_lt⟩ := hlives _ (hperm.symm.subset List.mem_cons_self)
        refine ⟨p_adv, h1, h2, hrem_adv, ?_, fun base =>
          m6_handleWait_replyOK σ hpj hj habi lh hlh_lt hrun hcur own hperm tk⟩
        intro hw hhw
        obtain ⟨lh', hlt'⟩ := hlives hw (hperm.symm.subset (List.mem_cons_of_mem _ hhw))
        exact ⟨lh', by omega⟩
    | _ => simp [keepsReplyState] at hks

/-- Cursor walk for non-`writeBootstrap` calls with no target input (hence no `.nextCheckpoint` reads). -/
private theorem m6SimpleReplies_of_noTarget (σ : ConcurrentRuntimeM6) {j : Nat} (hj : j < σ.log.length)
    {owner : Activation σ.p} {c0 : CallM6} {a0 : ArgsM6 c0}
    (habi : ∃ anc f u drops, ⟨owner, anc, .abi c0 a0, f, u, drops⟩ ∈ (m6States σ j).activations.stack owner.lane)
    {q : Cursor Generated.signature} {cs : Cursor pureSignature}
    (hreal : RealizedBy Twin.fineOp q cs List.nil)
    (hsites : AllReplies (fun x => m6NonFileSite x.site = true) cs)
    (hnodraw : AllReplies (fun (x : ReplyAt pureSignature) => x.site ≠ .nextCheckpoint) cs)
    (base : Draws)
    {p_cur : Nat} (hpj : p_cur ≤ j)
    (hcur : cursorFor owner (σ.log.take j) = cursorFor owner (σ.log.take p_cur) ++ q)
    {f f_end : (m6CoarseBody c0 a0).Frame}
    (hcoarse : StepsTo (m6CoarseBody c0 a0).step f cs f_end List.nil)
    (hexp : StepsTo ((m6CoarseBody c0 a0).expand Twin.fineOp).step (.caller (m6CoarseBody c0 a0).entry)
      (cursorFor owner (σ.log.take p_cur)) (.caller f) List.nil)
    {hs : List (WorkHandle × parse.Work)} (hpool : PoolSteps hs cs List.nil)
    (hlives : ∀ hw ∈ hs, ∃ lh : M6LiveHandle σ owner c0 a0 hw.1 hw.2, lh.mutexPos < p_cur) :
    SimpleReplies pureM6Program.closures none ⟨base, hs, none, none⟩ cs ⟨base, List.nil, none, none⟩ := by
  generalize hrest : (List.nil : Cursor Generated.signature) = rest at hreal
  induction hreal generalizing p_cur f hs with
  | nil _ =>
    cases hpool
    exact .nil
  | @cons key arg reply tk q' mid rest' cs' run tail ih =>
    subst hrest
    obtain ⟨pre_op, hq_eq, hrun_pre⟩ := Body.eval_truncate _ run
    obtain ⟨f_r, res, hpure, hread, hcoarse_next⟩ := m6StepsTo_split_head_read hcoarse
    have hexp_r : StepsTo ((m6CoarseBody c0 a0).expand Twin.fineOp).step
        (.caller (m6CoarseBody c0 a0).entry) (cursorFor owner (σ.log.take p_cur)) (.caller f_r) List.nil :=
      hexp.trans (m6StepsTo_lift_expand_pure hpure)
    have hexp_inOp : StepsTo ((m6CoarseBody c0 a0).expand Twin.fineOp).step
        (.caller (m6CoarseBody c0 a0).entry) (cursorFor owner (σ.log.take p_cur))
        (.inOp key arg res (Twin.fineOp key arg).entry) List.nil := by
      refine hexp_r.trans (.step ?_ (.refl _ _))
      unfold Body.step; simp [Body.expand, hread, pureCore]
    cases hpool with
    | @cons _ hs₁ _ _ _ hps hpool_tail =>
      obtain ⟨p_next, _, h2, hrem, hlives_next, hrok⟩ :=
        m6NonDraw_step σ hpj hj habi (hnodraw _ List.mem_cons_self) (hsites _ List.mem_cons_self)
          hexp_inOp run hcur hps hlives none
      have hcur_next : cursorFor owner (σ.log.take p_next) = cursorFor owner (σ.log.take p_cur) ++ pre_op := by
        have hEq : cursorFor owner (σ.log.take p_next) ++ mid =
            (cursorFor owner (σ.log.take p_cur) ++ pre_op) ++ mid := by
          rw [← hrem, hcur, hq_eq, List.append_assoc]
        exact List.append_cancel_right hEq
      have hexp_next : StepsTo ((m6CoarseBody c0 a0).expand Twin.fineOp).step
          (.caller (m6CoarseBody c0 a0).entry) (cursorFor owner (σ.log.take p_next))
          (.caller (res reply)) List.nil := by
        rw [hcur_next]
        simpa using (hexp_inOp.append_right pre_op).trans (m6StepsTo_expand_op_done hrun_pre)
      exact .cons (hrok base)
        (ih (fun y hy => hsites y (List.mem_cons_of_mem _ hy))
          (fun y hy => hnodraw y (List.mem_cons_of_mem _ hy))
          h2 hrem hcoarse_next hexp_next hpool_tail hlives_next rfl)

/-- Cursor walk for non-`writeBootstrap` calls targeting input `iid` (tracking draws and pool handles). -/
private theorem m6SimpleReplies_of_draws (σ : ConcurrentRuntimeM6) {j : Nat} (hj : j < σ.log.length)
    {owner : Activation σ.p} {c0 : CallM6} {a0 : ArgsM6 c0} {iid : InputId}
    (habi : ∃ anc f u drops, ⟨owner, anc, .abi c0 a0, f, u, drops⟩ ∈ (m6States σ j).activations.stack owner.lane)
    {q : Cursor Generated.signature} {cs : Cursor pureSignature}
    (hreal : RealizedBy Twin.fineOp q cs List.nil)
    (hsites : AllReplies (fun x => m6NonFileSite x.site = true) cs)
    (base : Draws) {draws : Draws} (hfd : fineDraws iid q = draws)
    (hfresh : ∀ m o, draws[m]? = some (iid, o) → FreshDraw ((draws.take m).reverse ++ base) iid o)
    {p_cur : Nat} (hpj : p_cur ≤ j)
    (hcur : cursorFor owner (σ.log.take j) = cursorFor owner (σ.log.take p_cur) ++ q)
    {f f_end : (m6CoarseBody c0 a0).Frame}
    (hcoarse : StepsTo (m6CoarseBody c0 a0).step f cs f_end List.nil)
    (hexp : StepsTo ((m6CoarseBody c0 a0).expand Twin.fineOp).step (.caller (m6CoarseBody c0 a0).entry)
      (cursorFor owner (σ.log.take p_cur)) (.caller f) List.nil)
    {hs : List (WorkHandle × parse.Work)} (hpool : PoolSteps hs cs List.nil)
    (hlives : ∀ hw ∈ hs, ∃ lh : M6LiveHandle σ owner c0 a0 hw.1 hw.2, lh.mutexPos < p_cur) :
    SimpleReplies pureM6Program.closures (some iid) ⟨base, hs, none, none⟩ cs
      ⟨draws.reverse ++ base, List.nil, none, none⟩ := by
  generalize hrest : (List.nil : Cursor Generated.signature) = rest at hreal
  induction hreal generalizing base draws p_cur f hs with
  | nil q' =>
    subst hrest
    cases hpool
    have hdnil : draws = List.nil := by simpa [fineDraws] using hfd.symm
    subst hdnil
    exact .nil
  | @cons key arg reply tk q' mid rest' cs' run tail ih =>
    subst hrest
    obtain ⟨pre_op, hq_eq, hrun_pre⟩ := Body.eval_truncate _ run
    obtain ⟨f_r, res, hpure, hread, hcoarse_next⟩ := m6StepsTo_split_head_read hcoarse
    have hexp_r : StepsTo ((m6CoarseBody c0 a0).expand Twin.fineOp).step
        (.caller (m6CoarseBody c0 a0).entry) (cursorFor owner (σ.log.take p_cur)) (.caller f_r) List.nil :=
      hexp.trans (m6StepsTo_lift_expand_pure hpure)
    have hexp_inOp : StepsTo ((m6CoarseBody c0 a0).expand Twin.fineOp).step
        (.caller (m6CoarseBody c0 a0).entry) (cursorFor owner (σ.log.take p_cur))
        (.inOp key arg res (Twin.fineOp key arg).entry) List.nil := by
      refine hexp_r.trans (.step ?_ (.refl _ _))
      unfold Body.step; simp [Body.expand, hread, pureCore]
    have hexp_step : ∀ {p_next},
        cursorFor owner (σ.log.take j) = cursorFor owner (σ.log.take p_next) ++ mid →
        StepsTo ((m6CoarseBody c0 a0).expand Twin.fineOp).step (.caller (m6CoarseBody c0 a0).entry)
          (cursorFor owner (σ.log.take p_next)) (.caller (res reply)) List.nil := by
      intro p_next hrem
      have hcur_next : cursorFor owner (σ.log.take p_next) = cursorFor owner (σ.log.take p_cur) ++ pre_op := by
        have hEq : cursorFor owner (σ.log.take p_next) ++ mid =
            (cursorFor owner (σ.log.take p_cur) ++ pre_op) ++ mid := by
          rw [← hrem, hcur, hq_eq, List.append_assoc]
        exact List.append_cancel_right hEq
      rw [hcur_next]
      simpa using (hexp_inOp.append_right pre_op).trans (m6StepsTo_expand_op_done hrun_pre)
    cases hpool with
    | @cons _ hs₁ _ _ _ hps hpool_tail =>
      by_cases hk : key = .nextCheckpoint
      · subst hk
        have hhs_eq : hs₁ = hs := by
          cases hps with
          | other _ => rfl
        subst hs₁
        obtain ⟨ans, t', rfl, rfl⟩ := nextCheckpoint_fine run
        obtain ⟨p_next, h1, h2, -, hrem⟩ := cursorFor_advance owner σ.log pre_op hpj (Nat.le_of_lt hj) (hq_eq ▸ hcur)
        have hlives_next : ∀ hw ∈ hs, ∃ lh : M6LiveHandle σ owner c0 a0 hw.1 hw.2, lh.mutexPos < p_next := by
          intro hw hhw
          obtain ⟨lh, hlt⟩ := hlives hw hhw
          exact ⟨lh, by omega⟩
        cases hans : replyDraw ans with
        | none =>
          have hfd' : fineDraws iid mid = draws := by simpa [fineDraws, hans] using hfd
          refine .cons (by simpa [hans] using ReplyOK.drawNone)
            (ih (fun y hy => hsites y (List.mem_cons_of_mem _ hy)) base hfd' hfresh h2 hrem
              hcoarse_next (hexp_step hrem) hpool_tail hlives_next rfl)
        | some o' =>
          have hfd_cons : (iid, (⟨o'.toBitVec⟩ : U64)) :: fineDraws iid mid = draws := by
            simpa [fineDraws, hans] using hfd
          have h0 : FreshDraw base iid ⟨o'.toBitVec⟩ := by
            have := hfresh 0 ⟨o'.toBitVec⟩ (by rw [← hfd_cons]; rfl)
            simpa using this
          have hfresh_tail : ∀ m o, (fineDraws iid mid)[m]? = some (iid, o) →
              FreshDraw (((fineDraws iid mid).take m).reverse ++ ((iid, (⟨o'.toBitVec⟩ : U64)) :: base)) iid o := by
            intro m o hm
            have hsucc := hfresh (m + 1) o (by rw [← hfd_cons]; simpa using hm)
            rw [← hfd_cons, List.take_succ_cons, List.reverse_cons, List.append_assoc, List.singleton_append] at hsucc
            exact hsucc
          have hstep : ReplyOK pureM6Program.closures (some iid) ⟨base, hs, none, none⟩
              ⟨.nextCheckpoint, arg, some (⟨o'.toBitVec⟩ : U64), tk⟩
              ⟨(iid, (⟨o'.toBitVec⟩ : U64)) :: base, hs, none, none⟩ :=
            ReplyOK.drawSome rfl h0
          have htail := ih (fun y hy => hsites y (List.mem_cons_of_mem _ hy))
            ((iid, (⟨o'.toBitVec⟩ : U64)) :: base) rfl hfresh_tail h2 hrem hcoarse_next
            (hexp_step hrem) hpool_tail hlives_next rfl
          rw [← hfd_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
          exact .cons (by simpa [hans] using hstep) htail
      · have hfd' : fineDraws iid mid = draws := (fineOp_preserves_fineDraws hk run iid).symm.trans hfd
        obtain ⟨p_next, _, h2, hrem, hlives_next, hrok⟩ :=
          m6NonDraw_step σ hpj hj habi hk (hsites _ List.mem_cons_self)
            hexp_inOp run hcur hps hlives (some iid)
        exact .cons (hrok base)
          (ih (fun y hy => hsites y (List.mem_cons_of_mem _ hy)) base hfd' hfresh h2 hrem
            hcoarse_next (hexp_step hrem) hpool_tail hlives_next rfl)

/-! ### 9. Per-event M6 simple step and top-level `runsM6_to_simpleHost` -/

/-- Every event `pref[k]` of `ExecToConcurrentM6 b relied pref σ` is a `SimpleStepM6` of `pureM6Program`. -/
theorem execToConcurrentM6_simpleStep {b : BuildIdentity} {relied : Nat → Prop}
    {pref : List CallEventM6} {σ : ConcurrentRuntimeM6}
    (hconc : ExecToConcurrentM6 b relied pref σ)
    {k : Nat} (hk : k < pref.length) :
    SimpleStepM6 pureM6Program (relied k)
      (m6DrawsBefore σ k) (pref[k]'hk).pre.toSimple
      ⟨(pref[k]'hk).call, (pref[k]'hk).ret⟩
      (pref[k]'hk).post.toSimple (m6DrawsBefore σ (k + 1)) := by
  have hk_ev := hconc.2.2 k hk
  dsimp only at hk_ev
  generalize pref[k]'hk = ev at hk_ev ⊢
  obtain ⟨_, owner, prior, inner, later, args, out, hsplit, hlen_k, hframe, hwb⟩ := hk_ev
  set j := prior.length + 1 + inner.length
  have hpre_eq : σ.log = (prior ++ ⟨owner, .enterABI ev.call args⟩ :: inner) ++
      ⟨owner, .leaveABI ev.call args ev.ret out⟩ :: later := by
    simpa [List.append_assoc] using hsplit
  have hj : j < σ.log.length := by
    rw [hpre_eq]; simp [j]; omega
  have hl : σ.log[j] = ⟨owner, .leaveABI ev.call args ev.ret out⟩ := by
    have hat : σ.log[j]? = some ⟨owner, .leaveABI ev.call args ev.ret out⟩ := by
      rw [hpre_eq, List.getElem?_append_right (by simp [j]; omega)]
      have : j - (prior ++ ⟨owner, .enterABI ev.call args⟩ :: inner).length = 0 := by simp [j]; omega
      rw [this]; rfl
    rw [List.getElem?_eq_getElem hj] at hat
    exact Option.some.inj hat
  have hjk : m6LeavePos σ k = j := by
    have := m6LeavePos_of_split σ hpre_eq rfl hlen_k
    simpa [j, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  have hdraws_succ : m6DrawsBefore σ (k + 1) = (m6CallDraws σ j).reverse ++ m6DrawsBefore σ k := by
    simp [m6DrawsBefore, hjk]
  obtain ⟨cs, hcs, hreal⟩ := m6CoarseCursor σ hj hl
  have hargs := m6ArgsAt_toSimple hframe.1
  have hpure := m6CoarseBody_pure ev.call args cs ev.ret out hcs
  have hleave := m6LeaveState_toSimple hframe.2
  by_cases hwbCall : ∃ iid path secs tc, ev.call = .writeBootstrap iid path secs tc
  · rcases hwbCall with ⟨iid, path, secs, tc, hcall⟩
    rcases ev with ⟨c, pre, ret, post, obs⟩
    dsimp only at hcall hargs hpure hleave hframe hcs hreal hl hwb hsplit
    subst hcall
    have hnodraw : m6CallDraws σ j = [] :=
      m6_writeBootstrap_noDraws (owner := owner) (iid := iid) (path := path) (secs := secs) (tc := tc)
        (args := args) (ret := ret) (out := out) σ hj hl
    rw [hdraws_succ, hnodraw, List.reverse_nil, List.nil_append]
    by_cases hrelOk : relied k ∧ ∃ bytes, ret = .Ok bytes
    · rcases hrelOk with ⟨hrel, bytes, rfl⟩
      have hrenamed := hwb iid path secs tc bytes rfl
      have hrenTrue : RenamedContentM6 σ owner
          (prior ++ [⟨owner, .enterABI (.writeBootstrap iid path secs tc) args⟩])
          inner (⟨owner, .leaveABI (.writeBootstrap iid path secs tc) args (.Ok bytes) out⟩ :: later)
          (pathOfString path) bytes True := by
        obtain ⟨bef, aft, src, tk, r, i, cont, h1, h2, h3, h4, h5, h6, h7⟩ := hrenamed
        exact ⟨bef, aft, src, tk, r, i, cont, h1, h2, h3, h4, h5, h6, fun _ => h7 hrel⟩
      have hsites : AllReplies (fun x => m6WriteBootstrapSite x.site = true) cs := by
        obtain ⟨pre_r, hpre_r_eq, hpre_r⟩ := (writeBootstrap_coarseSites args.down.1 (pathOfString path)
          (abiSections secs args.down.2.down) (Layered.Stateful.abiDigest tc)).eval_consumed hcs
        rw [List.append_nil] at hpre_r_eq; subst hpre_r_eq; exact hpre_r
      obtain ⟨staged', hreplies⟩ :=
        m6_writeBootstrap_relied_replies σ (m6DrawsBefore σ k) hsplit hcs hreal hsites hrenTrue
      exact SimpleStepM6.intro (argsM6ToSimple _ args) cs (writebackM6ToSimple _ args _ out)
        staged' (some (bytes.map u8OfUInt8)) hargs hpure hreplies (fun _ => rfl) hleave
    · have hcase : ¬ relied k ∨ (⟨.writeBootstrap iid path secs tc, ret⟩ : EventM6).published = none := by
        cases ret with
        | Err _ => exact Or.inr rfl
        | Ok bytes =>
          exact Or.inl fun hr => hrelOk ⟨hr, bytes, rfl⟩
      have hlive : pre.toSimple.inputs iid ≠ none := by
        have hin : pre.inputs iid = some args.down.1 := hframe.1
        simp [HostStateM6.toSimple, hin]
      have hpostEq : post.toSimple = pre.toSimple := by
        have hl' := hframe.2
        simp only [m6LeaveState] at hl'
        cases ret <;> cases out <;> simp only at hl' <;> (try cases hl')
        · rfl
        · split at hl'
          · cases hl'; rfl
          · cases hl'
      refine SimpleStepM6.writeBootstrapUnrelied iid path secs tc rfl hcase hlive ?_ hpostEq rfl
      intro hpub
      cases ret with
      | Err _ => simp [EventM6.published] at hpub
      | Ok bytes =>
        have houtOk : out = .Ok () := by
          have hl' := hframe.2
          simp only [m6LeaveState] at hl'
          cases out <;> simp at hl'
          rfl
        subst houtOk
        have hq := writeBootstrap_ok_quiescent hcs
        exact ⟨args.down.1, hframe.1, hq.1, hq.2⟩
  · have hneWB : ∀ iid path secs tc, ev.call ≠ .writeBootstrap iid path secs tc :=
      fun iid path secs tc h => hwbCall ⟨iid, path, secs, tc, h⟩
    have hsites : AllReplies (fun x => m6NonFileSite x.site = true) cs := by
      obtain ⟨pre_r, hpre_r_eq, hpre_r⟩ := (m6CoarseBody_nonFile ev.call args hneWB).eval_consumed hcs
      rw [List.append_nil] at hpre_r_eq; subst hpre_r_eq; exact hpre_r
    obtain ⟨pre_bal, hbal_eq, hpool⟩ := m6_coarseEntry_handlesBalanced ev.call args hneWB cs _ List.nil hcs
    rw [List.append_nil] at hbal_eq; subst hbal_eq
    have habi := m6AbiMemAtLeave σ hj hl
    obtain ⟨f_end, hcoarse, -⟩ := Body.eval_to_stepsTo (m6CoarseBody ev.call args) _ _ _ _ hcs
    have hcur0 : cursorFor owner (σ.log.take j) = cursorFor owner (σ.log.take 0) ++ cursorFor owner (σ.log.take j) := by
      simp [cursorFor]
    have hexp0 : StepsTo ((m6CoarseBody ev.call args).expand Twin.fineOp).step
        (.caller (m6CoarseBody ev.call args).entry) (cursorFor owner (σ.log.take 0))
        (.caller (m6CoarseBody ev.call args).entry) List.nil := by
      simp only [List.take_zero, cursorFor, List.filterMap_nil]
      exact .refl _ _
    have hlives0 : ∀ hw ∈ (List.nil : List (WorkHandle × parse.Work)),
        ∃ lh : M6LiveHandle σ owner ev.call args hw.1 hw.2, lh.mutexPos < 0 := fun _ h => by cases h
    have hpubNone : (⟨ev.call, ev.ret⟩ : EventM6).published = none := by
      have : ∀ (c : CallM6) (ret : CallReturnM6 c),
          (∀ iid path secs tc, c ≠ .writeBootstrap iid path secs tc) →
          (⟨c, ret⟩ : EventM6).published = none := by
        intro c ret hne
        cases c <;> simp [EventM6.published]
        case writeBootstrap iid path secs tc => exact (hne iid path secs tc rfl).elim
      exact this ev.call ev.ret hneWB
    refine SimpleStepM6.intro (argsM6ToSimple ev.call args) cs (writebackM6ToSimple ev.call args ev.ret out)
      none none hargs hpure ?_ (fun _ => hpubNone.symm) hleave
    rw [hdraws_succ]
    cases hti : CallM6.targetInput ev.call with
    | none =>
      have hcd_nil : m6CallDraws σ j = [] := by
        unfold m6CallDraws
        rw [List.getElem?_eq_getElem hj, hl]
        simp [hti]
      rw [hcd_nil, List.reverse_nil, List.nil_append]
      have hnodraw : AllReplies (fun (x : ReplyAt pureSignature) => x.site ≠ .nextCheckpoint) cs := by
        obtain ⟨pre_d, hpre_d_eq, hpre_d⟩ := (m6CoarseBody_noTarget_noDraw ev.call args hti).eval_consumed hcs
        rw [List.append_nil] at hpre_d_eq; subst hpre_d_eq; exact hpre_d
      exact m6SimpleReplies_of_noTarget σ hj habi hreal hsites hnodraw (m6DrawsBefore σ k)
        (Nat.zero_le j) hcur0 hcoarse hexp0 hpool hlives0
    | some iid =>
      have hfd := m6_fineDraws_cursorFor σ hj hl hti
      refine m6SimpleReplies_of_draws σ hj habi hreal hsites (m6DrawsBefore σ k) hfd ?_
        (Nat.zero_le j) hcur0 hcoarse hexp0 hpool hlives0
      intro m o hm
      exact m6_callDraws_fresh σ hj hjk.symm hl hti hm

/-- Top-level M6 Layer (B) refinement (`stateful-layer-m6.md` §8):
every concurrent M6 execution `ExecToConcurrentM6 b relied pref σ` refines a simple-host run of
`pureM6Program` (`SimpleHost.RunsM6Of pureM6Program relied (pref.map fun ev => ⟨ev.call, ev.ret⟩)`). -/
theorem execToConcurrentM6_to_simpleHost {b : BuildIdentity} {relied : Nat → Prop}
    {pref : List CallEventM6} {σ : ConcurrentRuntimeM6}
    (hconc : ExecToConcurrentM6 b relied pref σ) :
    SimpleHost.RunsM6Of pureM6Program relied (pref.map fun ev => ⟨ev.call, ev.ret⟩) :=
  execToConcurrentM6_runsOf_of_steps hconc (fun _ hk => execToConcurrentM6_simpleStep hconc hk)

end Layered.Host.M6Refinement
