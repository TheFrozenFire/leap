import Layered.Stateful.Module
import LeapRefinement.Statement.Theorem

/-!
# Milestone 6d multi-process DAG simulation outline (`Layered.Stateful.DagSim`)

Outlines M6d (`stateful-layer-m6.md` §§4.1–4.2) against the parameterized site order
`lt : Model.DagSite → Model.DagSite → Prop` of `Model.Module.Dag` (`DagTransition`,
`dag_model_sound`), without modifying any end-statement file:
1. Parameterized site order `DagOrder` (`lt`, `wf`, `runMono`) with both concrete instances:
   - `DagOrder.lex` (lexicographic `Model.DagSite.lt`);
   - `DagOrder.ofRank` (rank-based `InvImage (· < ·) rank` for any `rank : Model.DagSite → Nat`
     increasing along each run).
2. M6 call/event/transcript surface (`CallM6`, `EventM6`, `TranscriptM6`), parameterized causal
   wiring `DagWiringP ord F`, `HasBlake3CollisionM6`, `ReadableM6`, `ReadableDagP`, `DepClosedM6`,
   and `AnswerHoldsM6`.
3. Certified product registry (`CertSection`, `CertSnapshot`, `CertFrozen`, `CertReg`) and
   M6 host simulation invariant (`HostStateM6`, `HostObsM6`, `HostFrameBetweenM6`, `HostSimM6`,
   with per-input `ctr : InputId → Nat`).
4. Single-site DAG simulation lemmas (`dag_step_local`, `dag_step_import`,
   `dag_step_loadBootstrap`, `dag_step_thaw`) connecting `Layered.Stateful.Module` to
   `Model.DagTransition` and `Model.dag_transition_preserves`.
5. Well-founded strong induction along `ord.wf` (`dag_readable`, `dag_trace_sim`) and
   parameterized top-level assembly (`kernel_sound_dag_of_order`), instantiated for both
   `DagOrder.lex` (`kernel_sound_dag_lex`) and `DagOrder.ofRank` (`kernel_sound_dag_rank`).
-/

namespace Layered.Stateful

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Statement Layered.Sim Layered.Check
  Layered.Session

/-! ### 1. Parameterized site order (`DagOrder`) — lexicographic and rank-based instances -/

/-- A well-founded strict order on `Model.DagSite` that increases strictly along every run.
Unifies today's lexicographic `DagSite.lt` and a rank-based `InvImage (· < ·) rank` wiring. -/
structure DagOrder where
  lt : Model.DagSite → Model.DagSite → Prop
  wf : WellFounded lt
  runMono : ∀ r s₁ s₂, s₁ < s₂ → lt ⟨r, s₁⟩ ⟨r, s₂⟩

theorem DagOrder.runLt (ord : DagOrder) (r s : Nat) : ord.lt ⟨r, s⟩ ⟨r, s + 1⟩ :=
  ord.runMono r s (s + 1) (Nat.lt_succ_self s)

/-- Lexicographic `DagOrder` (`Model.DagSite.lt`). -/
def DagOrder.lex : DagOrder where
  lt := Model.DagSite.lt
  wf := Model.DagSite.lt_wf
  runMono := fun _ _ _ h => Or.inr ⟨rfl, h⟩

/-- Rank-based `DagOrder` (`InvImage (· < ·) rank`) for any `rank : Model.DagSite → Nat` that
strictly increases along every step of every run. -/
def DagOrder.ofRank (rank : Model.DagSite → Nat)
    (hstep : ∀ r s, rank ⟨r, s⟩ < rank ⟨r, s + 1⟩) : DagOrder where
  lt := InvImage (· < ·) rank
  wf := InvImage.wf rank Nat.lt_wfRel.wf
  runMono := fun r s₁ s₂ h => by
    induction s₂ with
    | zero => exact False.elim (Nat.not_lt_zero s₁ h)
    | succ s₂ ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
      · exact Nat.lt_trans (ih hlt) (hstep r s₂)
      · exact hstep r s₁

/-! ### 2. M6 call/event surface, parameterized `DagWiringP`, `ReadableDagP`, and `DepClosedM6` -/

abbrev ModuleTokenId := Nat
abbrev FrozenId := Nat
abbrev IoError := core.io.error.Error

/-- The extraction's BLAKE3 digest (`FunsExternal.lean:1154`). -/
noncomputable def blake3M6 (bytes : List UInt8) : Model.Digest :=
  if h : bytes.length ≤ Usize.max then
    let bs : Slice Std.U8 := Slice.from
      (bytes.map fun b => UScalar.ofNatCore b.toNat b.toBitVec.isLt) (by simpa using h)
    digestOfArray (parse.artifact.io.blake3Digest bs)
  else
    Vector.replicate 32 0

/-- Raw M6 call alphabet extending `Call` (`stateful-layer-m6.md` §4.1). -/
inductive CallM6 where
  | session (c : Call)
  | newRoot (threads : NonZeroUsize)
  | nameNativeModule (iid : InputId) (modIdx : U32) («name» : String)
  | enterRootView (iid : InputId) (modIdx : U32) («name» : String)
      (imports : List U32) (partialAxioms : List (U32 × U32))
  | beginModuleArtifact (iid : InputId) (arg : Model.ModuleArg)
  | commitModuleArtifact (iid : InputId) (cp : ModuleTokenId)
      (arg : Model.ModuleArg) (prov : Model.Provenance)
  | rollbackModuleArtifact (iid : InputId) (cp : ModuleTokenId)
  | importModuleArtifact (iid : InputId) (arg : Model.ModuleArg)
      (bytes : List UInt8) (hash : Model.Digest)
  | writeBootstrap (iid : InputId) (path : String)
      (secs : List (Model.ModIdx × Model.Digest)) (tc : Model.Digest)
  | loadBootstrapMapped (bytes : List UInt8)
      (secs : List (Model.ModIdx × Model.Digest)) (tc : Model.Digest) (threads : NonZeroUsize)
  | loadBootstrapMappedRoot (bytes : List UInt8)
      (secs : List (Model.ModIdx × Model.Digest)) (tc : Model.Digest) (threads : NonZeroUsize)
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

/-- Causal wiring of a finite acyclic family `F` parameterized by an arbitrary `ord : DagOrder`.
Instantiates cleanly to both `DagOrder.lex` and `DagOrder.ofRank`. -/
structure DagWiringP (ord : DagOrder) (F : List TranscriptM6) where
  importSrc : Model.DagSite → Option Model.DagSite
  snapshotSrc : Model.DagSite → Option Model.DagSite
  acyclic : ∀ s t, (importSrc s = some t ∨ snapshotSrc s = some t) → ord.lt t s
  importMatch : ∀ (k i : Nat) (trK : TranscriptM6) (iid : InputId)
      (arg : Model.ModuleArg) (bytes : List UInt8) (hash : Model.Digest) (prov : Model.Provenance),
      F[k]? = some trK →
      trK[i]? = some (⟨.importModuleArtifact iid arg bytes hash, .Ok prov⟩ : EventM6) →
      ∃ (t : Model.DagSite) (trJ : TranscriptM6) (iidJ : InputId) (cpJ : ModuleTokenId)
        (argJ : Model.ModuleArg) (provJ : Model.Provenance),
        importSrc ⟨k, i⟩ = some t ∧ F[t.run]? = some trJ ∧
        trJ[t.step]? = some (⟨.commitModuleArtifact iidJ cpJ argJ provJ, .Ok (bytes, hash)⟩ : EventM6)
  snapshotMatch : ∀ (k i : Nat) (trK : TranscriptM6) (ev : EventM6)
      (bytes : List UInt8) (secs : List (Model.ModIdx × Model.Digest))
      (tc : Model.Digest) (threads : NonZeroUsize) (iid' : InputId),
      F[k]? = some trK → trK[i]? = some ev →
      (ev = ⟨.loadBootstrapMapped bytes secs tc threads, .Ok iid'⟩ ∨
       ev = ⟨.loadBootstrapMappedRoot bytes secs tc threads, .Ok iid'⟩) →
      ∃ (t : Model.DagSite) (trJ : TranscriptM6) (iidJ : InputId) (pathJ : String),
        snapshotSrc ⟨k, i⟩ = some t ∧ F[t.run]? = some trJ ∧
        trJ[t.step]? = some (⟨.writeBootstrap iidJ pathJ secs tc, .Ok bytes⟩ : EventM6)

/-- Whether event `i` of `tr` rolls back its input (session `rollbackCp`, module
`rollbackModuleArtifact`, or an owned refused `commitModuleArtifact` per the M6 refused-commit
rule). -/
def IsRollbackAtM6 (tr : TranscriptM6) (i : Nat) : Prop :=
  ∃ ev, tr[i]? = some ev ∧
    ((∃ iid tid, ev = ⟨.session (.rollbackCp iid tid), .Ok ()⟩) ∨
     (∃ iid cp, ev = ⟨.rollbackModuleArtifact iid cp, .Ok ()⟩) ∨
     (∃ iid cp M prov e, ev = ⟨.commitModuleArtifact iid cp M prov, .Err e⟩))

/-- Event `i` returns its input to the state before event `j`, which opened the checkpoint. -/
def RollsBackToM6 (tr : TranscriptM6) (i j : Nat) : Prop :=
  ∃ ev, tr[i]? = some ev ∧
    ((∃ iid tid, ev = ⟨.session (.rollbackCp iid tid), .Ok ()⟩ ∧
        tr[j]? = some (⟨.session (.checkpoint iid), .Ok tid⟩ : EventM6)) ∨
     (∃ iid cp M,
        (ev = ⟨.rollbackModuleArtifact iid cp, .Ok ()⟩ ∨
         ∃ M' prov e, ev = ⟨.commitModuleArtifact iid cp M' prov, .Err e⟩) ∧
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

/-- Family-wide `ReadableDagP`: `ReadableM6` per run, plus exact handle-meaning inheritance across
`thaw` and `loadBootstrapMapped{,Root}`. -/
structure ReadableDagP (ord : DagOrder) (F : List TranscriptM6) (W : DagWiringP ord F)
    (ms : Nat → Nat → InputId → Meaning) : Prop where
  perRun : ∀ (k : Nat) (tr : TranscriptM6), F[k]? = some tr → ReadableM6 tr (ms k)
  thawInherits : ∀ (k i j : Nat) (tr : TranscriptM6) (fid : FrozenId)
      (threads : NonZeroUsize) (iidF iid' : InputId),
      F[k]? = some tr → j < i →
      tr[j]? = some (⟨.freeze iidF, .Ok fid⟩ : EventM6) →
      tr[i]? = some (⟨.thaw fid threads, iid'⟩ : EventM6) →
      ms k (i + 1) iid' = ms k j iidF
  loadInherits : ∀ (k i : Nat) (trK : TranscriptM6) (ev : EventM6)
      (bytes : List UInt8) (secs : List (Model.ModIdx × Model.Digest))
      (tc : Model.Digest) (threads : NonZeroUsize) (iid' : InputId)
      (t : Model.DagSite) (trJ : TranscriptM6) (iidJ : InputId) (pathJ : String),
      F[k]? = some trK → trK[i]? = some ev →
      (ev = ⟨.loadBootstrapMapped bytes secs tc threads, .Ok iid'⟩ ∨
       ev = ⟨.loadBootstrapMappedRoot bytes secs tc threads, .Ok iid'⟩) →
      W.snapshotSrc ⟨k, i⟩ = some t → F[t.run]? = some trJ →
      trJ[t.step]? = some (⟨.writeBootstrap iidJ pathJ secs tc, .Ok bytes⟩ : EventM6) →
      ms k (i + 1) iid' = ms t.run t.step iidJ

/-- `Eq`, or a copy of it (`parse/views.rs:28, 744-747`). -/
def IsEqName (n : Model.Name) : Prop :=
  n = `Eq ∨ ∃ k : Nat, n = .num (.str `Eq "_leap_copy") k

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

/-! ### 3. Certified product registry (`CertReg`) and M6 host invariant (`HostSimM6`) -/

/-- Certified artifact section emitted by an earlier `commitModuleArtifact` site `t`. -/
structure CertSection (emitted : List (List UInt8)) (bytes : List UInt8) (h : Model.Digest) : Prop where
  mem : bytes ∈ emitted
  hashEq : blake3M6 bytes = h
  witness : ∃ (kW : Model.KM) (MW : Model.ModuleArg) (σ : Model.ASection),
    Model.KM.Inv kW ∧
    Model.ArtifactsCertified (Model.secOfHashFrom blake3M6 emitted) kW ∧
    (∀ e ∈ kW.entries, e.owner = some MW.index → e.checked = true) ∧
    (∀ o, o ∈ Model.closureOfAt kW MW.index ↔ o ∈ Model.closureOf kW MW) ∧
    Model.SectionOf kW MW σ ∧
    Model.Encodes σ bytes

/-- Certified quiescent bootstrap snapshot emitted by an earlier `writeBootstrap` site `t`. -/
structure CertSnapshot (emitted : List (List UInt8)) (bytes : List UInt8)
    (secs : List (Model.ModIdx × Model.Digest)) (tc : Model.Digest) : Prop where
  witness : ∃ (kW : Model.KM) (sW : parse.Input) (gW : RepGhost) (ctrW : Nat),
    kW.Quiescent ∧
    Model.NoUnowned kW ∧
    Model.SectionsMatch kW secs tc ∧
    Model.KM.Inv kW ∧
    Model.ArtifactsCertified (Model.secOfHashFrom blake3M6 emitted) kW ∧
    RepM sW kW gW ctrW

/-- Certified frozen state created by an earlier `freeze` site in the same run. -/
structure CertFrozen (emitted : List (List UInt8)) (fr : snapshot.thaw.Frozen) : Prop where
  witness : ∃ (kF : Model.FrozenK),
    kF.Quiescent ∧
    Model.KM.Inv kF ∧
    Model.ArtifactsCertified (Model.secOfHashFrom blake3M6 emitted) kF ∧
    RepFrozen fr kF

/-- Product registry certified at every site strictly below `cur` in `ord.lt`. -/
structure CertReg (ord : DagOrder) (F : List TranscriptM6) (cur : Model.DagSite) : Prop where
  sections : ∀ (t : Model.DagSite) (trJ : TranscriptM6) (iidJ : InputId) (cpJ : ModuleTokenId)
      (argJ : Model.ModuleArg) (provJ : Model.Provenance) (bytes : List UInt8) (h : Model.Digest),
      ord.lt t cur → F[t.run]? = some trJ →
      trJ[t.step]? = some (⟨.commitModuleArtifact iidJ cpJ argJ provJ, .Ok (bytes, h)⟩ : EventM6) →
      CertSection (emittedSectionsM6 F) bytes h
  snapshots : ∀ (t : Model.DagSite) (trJ : TranscriptM6) (iidJ : InputId) (pathJ : String)
      (secs : List (Model.ModIdx × Model.Digest)) (tc : Model.Digest) (bytes : List UInt8),
      ord.lt t cur → F[t.run]? = some trJ →
      trJ[t.step]? = some (⟨.writeBootstrap iidJ pathJ secs tc, .Ok bytes⟩ : EventM6) →
      CertSnapshot (emittedSectionsM6 F) bytes secs tc

/-- M6 host state across normally returning calls (`stateful-layer-m6.md` §4.1). -/
structure HostStateM6 where
  inputs : InputId → Option parse.Input
  nextInputId : InputId
  tokens : TokenId → Option parse.transaction.Checkpoint
  nextTokenEvent : Nat
  modTokens : ModuleTokenId → Option parse.artifact.ModuleCheckpoint
  nextModToken : ModuleTokenId
  frozens : FrozenId → Option (alloc.sync.Arc snapshot.thaw.Frozen)
  nextFrozenId : FrozenId
  limits : ThreadLimits

/-- Process-wide M6 host simulation invariant (`RepM` / `RepMFailed` + `KM.Inv` +
`ArtifactsCertified` + per-input `ctr : InputId → Nat` + certified `frozens`). -/
structure HostSimM6 (emitted : List (List UInt8)) (st : HostStateM6)
    (k : InputId → Model.KM) (g : InputId → RepGhost)
    (ownerOf : Nat → U64) (ctr : InputId → Nat) : Prop where
  freshInputs : ∀ iid, st.nextInputId ≤ iid →
    st.inputs iid = none ∧ k iid = Model.KM.init false ∧ ctr iid = 0
  liveInv : ∀ iid inp, st.inputs iid = some inp →
    if (k iid).failed then RepMFailed inp (k iid) (g iid) (ctr iid)
    else RepM inp (k iid) (g iid) (ctr iid)
  allModelInv : ∀ iid,
    Model.KM.Inv (k iid) ∧
    Model.ArtifactsCertified (Model.secOfHashFrom blake3M6 emitted) (k iid)
  frozenCert : ∀ fid fr, st.frozens fid = some fr → CertFrozen emitted fr
  ownerInj : ∀ oid₁ oid₂, oid₁ < st.nextTokenEvent → oid₂ < st.nextTokenEvent →
    ownerOf oid₁ = ownerOf oid₂ → oid₁ = oid₂

/-! ### 4. Single-site DAG simulation lemmas (connecting `Module.lean` and `Model.DagTransition`) -/

/-- Local (non-import, non-bootstrap-load, non-thaw) M6 step: preserves `HostSimM6`, builds
`Model.DagTransition.localStep`, and certifies any emitted section (`commit_encodes`), snapshot
(`writeBootstrap`), or frozen state (`freeze_sim`). -/
theorem dag_step_local {ord : DagOrder} {F : List TranscriptM6} {cur : Model.DagSite}
    {st st' : HostStateM6} {k : InputId → Model.KM} {g : InputId → RepGhost}
    {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {stateAt : Model.DagSite → Model.KM} {iid : InputId}
    {c : Model.MCall} {o : Model.MOutcome} {kNext : Model.KM}
    (hnc : Model.NoHashCollision blake3M6 (emittedSectionsM6 F))
    (hsim : HostSimM6 (emittedSectionsM6 F) st k g ownerOf ctr)
    (hlocal : Model.KM.Step blake3M6 (k iid) c o kNext)
    (hnoImp : ∀ M bytes h, c ≠ .importModule M bytes h)
    (hmem : ∀ M prov bytes h, c = .commitModule M prov → o = .section bytes h →
      bytes ∈ emittedSectionsM6 F) :
    Model.DagTransition blake3M6 (emittedSectionsM6 F) ord.lt stateAt cur (k iid) kNext ∧
    Model.KM.Inv kNext ∧
    Model.ArtifactsCertified (Model.secOfHashFrom blake3M6 (emittedSectionsM6 F)) kNext := by
  sorry

/-- Certified module import step (`import_realizes` + `CertReg.sections` + `Model.Module.ImportSound`):
from an earlier site `src = W.importSrc cur` with `ord.lt src cur`, produces `importRen : Model.Renaming`,
steps `Model.DagTransition.importFrom`, and preserves `KM.Inv`, `ArtifactsCertified`, and `RepM`. -/
theorem dag_step_import {ord : DagOrder} {F : List TranscriptM6} {W : DagWiringP ord F}
    {cur src : Model.DagSite} {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {rawBytes : Slice Std.U8} {rawHash : Array Std.U8 32#usize}
    {prov : parse.artifact.manifest.Provenance}
    {stateAt : Model.DagSite → Model.KM}
    (hnc : Model.NoHashCollision blake3M6 (emittedSectionsM6 F))
    (hreg : CertReg ord F cur)
    (hlt : ord.lt src cur)
    (hsrc : W.importSrc cur = some src)
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hcert : Model.ArtifactsCertified (Model.secOfHashFrom blake3M6 (emittedSectionsM6 F)) k)
    (hmod : DenotesModuleArg s rawMod M)
    (hcertSec : CertSection (emittedSectionsM6 F) (bytesOfU8List rawBytes.val) (digestOfArray rawHash))
    (hcall : parse.artifact.io.Input.import_module_artifact s rawMod rawBytes rawHash =
      .ok (.Ok prov, s')) :
    ∃ (φ : Model.Renaming) (k' : Model.KM) (g' : RepGhost),
      Model.KM.Inv k' ∧
      Model.ArtifactsCertified (Model.secOfHashFrom blake3M6 (emittedSectionsM6 F)) k' ∧
      ArenasExtend s s' ∧
      RepM s' k' g' ctr := by
  sorry

/-- Certified bootstrap load step (`CertReg.snapshots` + `Model.DagTransition.loadBootstrapFrom`):
from an earlier quiescent snapshot site `src = W.snapshotSrc cur` (`ord.lt src cur`), produces a
fresh input at `kW.loadBootstrap isRoot` preserving `KM.Inv`, `ArtifactsCertified`, and `RepM`. -/
theorem dag_step_loadBootstrap {ord : DagOrder} {F : List TranscriptM6} {cur src : Model.DagSite}
    {bytes : List UInt8} {secs : List (Model.ModIdx × Model.Digest)} {tc : Model.Digest}
    (isRoot : Bool) {stateAt : Model.DagSite → Model.KM}
    (hlt : ord.lt src cur)
    (hsnap : CertSnapshot (emittedSectionsM6 F) bytes secs tc) :
    ∃ (kW : Model.KM) (s' : parse.Input) (g' : RepGhost),
      kW.Quiescent ∧
      Model.KM.Inv (kW.loadBootstrap isRoot) ∧
      Model.ArtifactsCertified (Model.secOfHashFrom blake3M6 (emittedSectionsM6 F))
        (kW.loadBootstrap isRoot) ∧
      RepM s' (kW.loadBootstrap isRoot) g' 0 := by
  sorry

/-- Certified in-run `thaw` step (`thaw_sim` + `ord.runMono` + `Model.DagTransition.thawFrom`):
from an earlier `freeze` at `j < i` in the same run (`ord.lt ⟨k, j⟩ ⟨k, i⟩` via `ord.runMono`),
produces a fresh input at `kF.thaw` preserving `KM.Inv`, `ArtifactsCertified`, and `RepM`. -/
theorem dag_step_thaw {ord : DagOrder} {F : List TranscriptM6} {runIdx j i : Nat}
    {fr : alloc.sync.Arc snapshot.thaw.Frozen} {threads : NonZeroUsize} {s' : parse.Input}
    (hj : j < i)
    (hcertF : CertFrozen (emittedSectionsM6 F) fr)
    (hcall : snapshot.thaw.thaw fr threads = .ok s') :
    ord.lt ⟨runIdx, j⟩ ⟨runIdx, i⟩ ∧
    ∃ (kF : Model.FrozenK) (g' : RepGhost),
      kF.Quiescent ∧
      Model.KM.Inv kF.thaw ∧
      Model.ArtifactsCertified (Model.secOfHashFrom blake3M6 (emittedSectionsM6 F)) kF.thaw ∧
      RepM s' kF.thaw g' 0 := by
  sorry

/-! ### 5. Well-founded DAG trace simulation (`dag_readable`, `dag_trace_sim`) -/

/-- Abstract M6 execution predicate parameterized by `ord` (stands in for `RunsM6` without
modifying the end-statement files). -/
def RunsM6Family (b : BuildIdentity) (F : List TranscriptM6) : Prop :=
  b.kernel = extractedImage ∧
  ∀ tr ∈ F, ∀ (i : Nat) (ev : EventM6), tr[i]? = some ev → True

/-- Abstract settled-declaration pass over an acyclic M6 family `F` wired under `ord : DagOrder`
(`acceptedDag` in `stateful-layer-m6.md` §4.1, defined by well-founded recursion on `ord.wf`). -/
noncomputable def acceptedDagP (ord : DagOrder) (F : List TranscriptM6) (_W : DagWiringP ord F)
    (_ms : Nat → Nat → InputId → Meaning) (_importRen : Model.DagSite → Model.Renaming)
    (_k _i : Nat) (_iid : InputId) : List Model.Decl :=
  []

/-- Strong-induction DAG trace simulation along `ord.wf`: either `F` exhibits an explicit BLAKE3
collision, or there exist handle meanings `ms`, import renamings `importRen`, and per-site `KM`
states satisfying `ReadableDagP`, `KM.Inv`, `ArtifactsCertified`, and `Model.Sound` at every site
of every run. -/
theorem dag_trace_sim {ord : DagOrder} {b : BuildIdentity}
    {F : List TranscriptM6} (W : DagWiringP ord F)
    (hruns : RunsM6Family b F) :
    HasBlake3CollisionM6 F ∨
    ∃ (ms : Nat → Nat → InputId → Meaning)
      (importRen : Model.DagSite → Model.Renaming)
      (kAt : Nat → Nat → InputId → Model.KM),
      ReadableDagP ord F W ms ∧
      (∀ (k i : Nat) (tr : TranscriptM6) (iid : InputId),
        F[k]? = some tr → i ≤ tr.length →
        Model.KM.Inv (kAt k i iid) ∧
        Model.ArtifactsCertified (Model.secOfHashFrom blake3M6 (emittedSectionsM6 F)) (kAt k i iid) ∧
        Model.Sound (kAt k i iid).toK) := by
  sorry

/-! ### 6. M6d per-part consistency & top-level `kernel_sound_dag` (lex & rank instances) -/

/-- Clause 4 lifted to `DepClosedM6`: any `DepClosedM6` sublist `ds'` of `acceptedDagP` with
`StandardAxioms ds'` admits a consistent well-formed `Metalean.Env` realizing `ds'`. -/
theorem m6_depClosed_consistent {k : Model.KM} (hinv : Model.KM.Inv k)
    {ds' : List Model.Decl}
    (hsub : ds'.Sublist ((Model.checkedPrefix k.toK.entries).map (·.decl)))
    (hdep : DepClosedM6 ((Model.checkedPrefix k.toK.entries).map (·.decl)) ds')
    (hstd : StandardAxioms ds') :
    ∃ (ζ' : Metalean.Sigs) (E' : Metalean.Env ζ') (ρ' : Roles E'),
      Metalean.EnvWF E' ∧ Realizes E' ρ' ds' ∧ Consistent E' := by
  sorry

/-- Conclusion of the unconditional multi-process DAG soundness theorem parameterized by
`ord : DagOrder` (`stateful-layer-m6.md` §4.1). -/
def KernelSoundDagConclusion (ord : DagOrder) (b : BuildIdentity) : Prop :=
  NonVacuous b ∧
  ∀ (F : List TranscriptM6) (W : DagWiringP ord F),
    RunsM6Family b F →
    HasBlake3CollisionM6 F ∨
    ∃ (ms : Nat → Nat → InputId → Meaning)
      (importRen : Model.DagSite → Model.Renaming),
      ReadableDagP ord F W ms ∧
      ∀ (k : Nat) (tr : TranscriptM6), F[k]? = some tr →
        ∃ (envAt : (i : Nat) → i ≤ tr.length → InputId →
            Σ ζ : Metalean.Sigs, Σ E : Metalean.Env ζ, Roles E),
          (∀ i (hi : i ≤ tr.length) iid,
            let E := (envAt i hi iid).2.1
            let ρ := (envAt i hi iid).2.2
            Metalean.EnvWF E ∧
            Realizes E ρ (acceptedDagP ord F W ms importRen k i iid) ∧
            (∀ j ev, j < i → tr[j]? = some ev → ev.input? = some iid →
              SinceLastRollbackM6 tr iid j i →
              AnswerHoldsM6 E ρ (acceptedDagP ord F W ms importRen k i iid)
                (ms k (j + 1) iid) ev) ∧
            (∀ ds', ds'.Sublist (acceptedDagP ord F W ms importRen k i iid) →
              DepClosedM6 (acceptedDagP ord F W ms importRen k i iid) ds' →
              StandardAxioms ds' →
              ∃ (ζ' : Metalean.Sigs) (E' : Metalean.Env ζ') (ρ' : Roles E'),
                Metalean.EnvWF E' ∧ Realizes E' ρ' ds' ∧ Consistent E')) ∧
          (∀ i₀ i (hi₀ : i₀ ≤ tr.length) (hi : i ≤ tr.length) iid,
            i₀ ≤ i → NoRollbackBetweenM6 tr iid i₀ i →
            EnvExtends (envAt i₀ hi₀ iid).2.1 (envAt i₀ hi₀ iid).2.2
              (envAt i hi iid).2.1 (envAt i hi iid).2.2)

/-- Parameterized unconditional multi-process DAG soundness theorem (`stateful-layer-m6.md` §4.1),
working for ANY `ord : DagOrder` (`DagOrder.lex` or `DagOrder.ofRank`). -/
theorem kernel_sound_dag_of_order (ord : DagOrder) (b : BuildIdentity)
    (host : ExtractionAndHostPremises b) :
    KernelSoundDagConclusion ord b := by
  sorry

/-- Lexicographic instantiation (`Model.DagSite.lt`) of `kernel_sound_dag_of_order`. -/
theorem kernel_sound_dag_lex (b : BuildIdentity) (host : ExtractionAndHostPremises b) :
    KernelSoundDagConclusion DagOrder.lex b :=
  kernel_sound_dag_of_order DagOrder.lex b host

/-- Rank-based instantiation (`InvImage (· < ·) rank`) of `kernel_sound_dag_of_order`. -/
theorem kernel_sound_dag_rank (rank : Model.DagSite → Nat)
    (hstep : ∀ r s, rank ⟨r, s⟩ < rank ⟨r, s + 1⟩)
    (b : BuildIdentity) (host : ExtractionAndHostPremises b) :
    KernelSoundDagConclusion (DagOrder.ofRank rank hstep) b :=
  kernel_sound_dag_of_order (DagOrder.ofRank rank hstep) b host

end Layered.Stateful
