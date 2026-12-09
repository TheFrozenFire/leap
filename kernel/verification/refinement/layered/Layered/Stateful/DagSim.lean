import Layered.Stateful.Module
import LeapRefinement.Statement.Theorem
import LeapRefinement.Statement.ConsistencyBridge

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

/-- Every quotient row in `es` resolves its equality to `Eq` or a copy of `Eq`
(`views.rs:745-748`, `stateful-layer-m6.md` §0.2 item 4). -/
def QuotEqName (es : List Model.Entry) : Prop :=
  ∀ e ∈ es, ∀ r ∈ e.rows, ∀ qk fam eqName, r.kind = .quotient qk fam eqName → IsEqName eqName

/-- Exact M6 quotient equality invariant (`quotient.rs:47-50, 59, 245-248`, `views.rs:745-748`):
every quotient row resolves its equality to `Eq` or a copy of `Eq` in a root input, and to
exact `` `Eq `` in a non-root input. Committing writers, `writeBootstrap`, and `freeze` all have
`isRoot = false`, so `` `Eq `` transports across `φ : Model.Renaming` via `φ.fixed `Eq`. -/
def QuotEqNameM6 (k : Model.KM) : Prop :=
  ∀ e ∈ k.entries, ∀ r ∈ e.rows, ∀ qk fam eqName,
    r.kind = .quotient qk fam eqName → if k.isRoot then IsEqName eqName else eqName = `Eq

theorem QuotEqNameM6.init (isRoot : Bool) : QuotEqNameM6 (Model.KM.init isRoot) := by
  intro e he
  cases he

theorem QuotEqNameM6.toQuotEqName {k : Model.KM} (h : QuotEqNameM6 k) :
    QuotEqName (Model.checkedPrefix k.toK.entries) := by
  intro e he r hr qk fam eqName hkind
  have he' : e ∈ k.toK.entries := (List.takeWhile_prefix _).sublist.subset he
  obtain ⟨em, hem, rfl⟩ := List.mem_map.mp he'
  have hq := h em hem r hr qk fam eqName hkind
  by_cases hroot : k.isRoot = true
  · simpa [hroot] using hq
  · simp [hroot] at hq
    exact Or.inl hq

theorem QuotEqNameM6.of_loadBootstrap {kW : Model.KM} (hq : kW.Quiescent)
    (h : QuotEqNameM6 kW) (isRoot : Bool) :
    QuotEqNameM6 (kW.loadBootstrap isRoot) := by
  intro e he r hr qk fam eqName hkind
  have hqW := h e he r hr qk fam eqName hkind
  simp only [hq.2.1, Bool.false_eq_true, ↓reduceIte] at hqW
  cases isRoot
  · simpa [Model.KM.loadBootstrap] using hqW
  · simp only [Model.KM.loadBootstrap, ↓reduceIte]; exact Or.inl hqW

theorem QuotEqNameM6.of_thaw {kF : Model.FrozenK} (hq : kF.Quiescent)
    (h : QuotEqNameM6 kF) :
    QuotEqNameM6 kF.thaw := by
  intro e he r hr qk fam eqName hkind
  have hqF := h e he r hr qk fam eqName hkind
  simp only [hq.2.1, Bool.false_eq_true, ↓reduceIte] at hqF
  simpa [Model.KM.thaw] using hqF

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
    QuotEqNameM6 kW ∧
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
    QuotEqNameM6 kW ∧
    Model.ArtifactsCertified (Model.secOfHashFrom blake3M6 emitted) kW ∧
    RepM sW kW gW ctrW

/-- Certified frozen state created by an earlier `freeze` site in the same run. -/
structure CertFrozen (emitted : List (List UInt8)) (fr : snapshot.thaw.Frozen) : Prop where
  witness : ∃ (kF : Model.FrozenK),
    kF.Quiescent ∧
    Model.KM.Inv kF ∧
    QuotEqNameM6 kF ∧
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
    QuotEqNameM6 (k iid) ∧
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
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k) (hquot : QuotEqNameM6 k)
    (hcert : Model.ArtifactsCertified (Model.secOfHashFrom blake3M6 (emittedSectionsM6 F)) k)
    (hmod : DenotesModuleArg s rawMod M)
    (hcertSec : CertSection (emittedSectionsM6 F) (bytesOfU8List rawBytes.val) (digestOfArray rawHash))
    (hcall : parse.artifact.io.Input.import_module_artifact s rawMod rawBytes rawHash =
      .ok (.Ok prov, s')) :
    ∃ (φ : Model.Renaming) (k' : Model.KM) (g' : RepGhost),
      Model.KM.Inv k' ∧
      QuotEqNameM6 k' ∧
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
      QuotEqNameM6 (kW.loadBootstrap isRoot) ∧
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
      QuotEqNameM6 kF.thaw ∧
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
        QuotEqNameM6 (kAt k i iid) ∧
        Model.ArtifactsCertified (Model.secOfHashFrom blake3M6 (emittedSectionsM6 F)) (kAt k i iid) ∧
        Model.Sound (kAt k i iid).toK) := by
  sorry

/-! ### 6. M6d per-part consistency & top-level `kernel_sound_dag` (lex & rank instances) -/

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
