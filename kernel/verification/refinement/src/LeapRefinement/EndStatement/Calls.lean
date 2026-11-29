module

public import Kernel

/-!
# End statement §1 & §6: Concrete call alphabet, `ExecPinned`, `Live`, and milestones

Transcribes `ideas/kernel-end-statement.md` §§1.1–1.2 and §6 (tiers / alphabets).
All definitions only — no proofs and no `sorry`.
-/

@[expose] public section

namespace Leap.EndStatement

open Aeneas Aeneas.Std

/-- Input creation/acquisition event index; fresh even after rollback. -/
abbrev InputId := Nat

/-- Token return event and slot (two ordered checkpoint slots for a module token). -/
abbrev TokenId := Nat × Nat

/-- Pinned Rust `NonZeroUsize` type from the extracted `Kernel`. -/
abbrev NonZeroUsize :=
  Kernel.core.num.nonzero.NonZero Usize Kernel.core.num.niche_types.NonZeroUsizeInner

/-- Pinned Rust `num_bigint::BigUint` type from the extracted `Kernel`. -/
abbrev BigUint := Kernel.num_bigint.biguint.BigUint

/-- Pinned Rust kernel diagnostic error type. -/
abbrev KernelError := Kernel.error_ast.Error Kernel.error.Diagnostic

/-- Pinned 32-byte digest value (`artifact::Digest = [u8; 32]`). -/
abbrev Digest := ByteArray

/-- Rust `artifact::Provenance` tag. -/
inductive ProvenanceSpec where
  | source
  | checked
  deriving DecidableEq, Repr

/-- Rust `artifact::Module<'_>` call-argument payload. -/
structure ModuleSpec where
  index : U32
  name : String
  imports : List (U32 × Digest)
  partialAxioms : List (U32 × U32)
  toolchain : Digest

/-- Rust `parse::views::ModuleIdentity<'_>` value returned by `declaration_identity`. -/
inductive ModuleIdentityVal where
  | native (name : String)
  | local_ (ordinal : U32)
  deriving DecidableEq, Repr

/-- Rust `parse::views::DeclarationIdentity<'_>` value. -/
structure DeclarationIdentityVal where
  module : ModuleIdentityVal
  row : U32
  deriving DecidableEq, Repr

/-- Rust `artifact::Section` value returned by `commit_module_artifact`. -/
structure SectionVal where
  bytes : ByteArray
  hash : Digest

/-- Rust `std::io::Result<T>` boundary return value. -/
inductive IoResult (α : Type) where
  | ok (val : α)
  | err (msg : String)

/-- Finite sum of the M4 module-view entry points (`parse/views.rs:483-677`). -/
inductive ViewCallOp where
  | nameNativeModule (module : U32) (name : String)
  | declarationIdentity (name : U32)
  | baseModules (modules : List (String × List U32))
  | baseOwner (n : U32) (module : U32)
  | enterModule (module : U32) (name : String) (imports : List U32)
  | visibleConstant (n : U32)
  | declarationName (n : U32)
  | declared (n : U32)
  | displayName (n : U32)
  | repeated (n : U32)
  | viewGeneration

/-- Finite sum of the M4 module-artifact entry points (`artifact/mod.rs:163-215`, `artifact/io.rs:17-40`). -/
inductive ArtifactCallOp where
  | beginModuleArtifact (module : ModuleSpec)
  | rollbackModuleArtifact (tid : TokenId)
  | commitModuleArtifact (tid : TokenId) (module : ModuleSpec) (provenance : ProvenanceSpec)
  | importModuleArtifact (module : ModuleSpec) (bytes : ByteArray) (expectedHash : Digest)

/-- Finite sum of the M4 snapshot entry points (`snapshot.rs:34-41,75-103,139-191`). -/
inductive SnapshotCallOp where
  | path (exportPath : String)
  | create (exportPath : String)
  | write (iid : InputId) (exportPath : String)
  | load (exportPath : String) (threads : NonZeroUsize)
  | loadMapped (exportPath : String) (backing : ByteArray) (threads : NonZeroUsize)
  | writeBootstrap (iid : InputId) (destination : String)
      (sections : List (U32 × Digest)) (toolchain : Digest)
  | loadBootstrapMapped (backing : ByteArray)
      (sections : List (U32 × Digest)) (toolchain : Digest) (threads : NonZeroUsize)

/-- Finite sum of the M4 public row/syntax/count inspections (`parse.rs:355-387`). -/
inductive InspectOp where
  | getDecl (name : U32)
  | nameKey (name : U32)
  | nameText (name : U32)
  | nameCount
  | getLevel (level : U32)
  | getNode (expr : U32)
  | termCounts
  | count

/-- Concrete call alphabet; milestones `M1 ⊆ M2 ⊆ M3 ⊆ M4` are predicates `Allowed m`. -/
inductive Call where
  -- M1: core incremental declaration checking
  | newInput    (threads : NonZeroUsize)
  | strName     (iid : InputId) («prefix» : U32) (s : String)
  | numName     (iid : InputId) («prefix» : U32) (k : BigUint)
  | level       (iid : InputId) (u : Kernel.level_ast.Univ)
  | node        (iid : InputId) (e : Kernel.expr_ast.Node)
  | declare     (iid : InputId) (d : Kernel.declaration.Declaration)
  | flush       (iid : InputId)
  -- M2: transactions
  | checkpoint  (iid : InputId)
  | commitCp    (iid : InputId) (tid : TokenId)
  | rollbackCp  (iid : InputId) (tid : TokenId)
  -- M3: queries
  | whnfUnder   (iid : InputId) (params : List U32) (e : U32) (n : Usize)
  | inferUnder  (iid : InputId) (params : List U32) (e : U32) (n : Usize)
  | defEqUnder  (iid : InputId) (params : List U32) (a b : U32) (n : Usize)
  -- M4: module views, artifacts, snapshots, resource controls
  | viewOp      (iid : InputId) (op : ViewCallOp)
  | artifactOp  (iid : InputId) (op : ArtifactCallOp)
  | snapshotOp  (op : SnapshotCallOp)
  | inspect     (iid : InputId) (op : InspectOp)
  | releaseMem  (iid : InputId)
  | takeRelease (iid : InputId)

/-- ABI return type for each M4 view operation. -/
def ViewCallReturn : ViewCallOp → Type
  | .nameNativeModule _ _   => Kernel.core.result.Result Unit KernelError
  | .declarationIdentity _  => Option DeclarationIdentityVal
  | .baseModules _          => Kernel.core.result.Result Unit KernelError
  | .baseOwner _ _          => Kernel.core.result.Result Unit KernelError
  | .enterModule _ _ _      => Kernel.core.result.Result Unit KernelError
  | .visibleConstant _      => U32
  | .declarationName _      => U32
  | .declared _             => Bool
  | .displayName _          => U32
  | .repeated _             => Bool
  | .viewGeneration         => U64

/-- ABI return type for each M4 artifact operation. -/
def ArtifactCallReturn : ArtifactCallOp → Type
  | .beginModuleArtifact _        => Kernel.core.result.Result TokenId KernelError
  | .rollbackModuleArtifact _     => Kernel.core.result.Result Unit KernelError
  | .commitModuleArtifact _ _ _   => Kernel.core.result.Result SectionVal KernelError
  | .importModuleArtifact _ _ _   => Kernel.core.result.Result ProvenanceSpec KernelError

/-- ABI return type for each M4 snapshot operation. -/
def SnapshotCallReturn : SnapshotCallOp → Type
  | .path _                     => String
  | .create _                   => IoResult String
  | .write _ _                  => IoResult Unit
  | .load _ _                   => IoResult InputId
  | .loadMapped _ _ _           => IoResult InputId
  | .writeBootstrap _ _ _ _     => IoResult Unit
  | .loadBootstrapMapped _ _ _ _ => IoResult InputId

/-- ABI return type for each M4 inspection operation. -/
def InspectReturn : InspectOp → Type
  | .getDecl _   => Kernel.core.result.Result Kernel.env.Decl KernelError
  | .nameKey _   => Kernel.env.NameKey
  | .nameText _  => String
  | .nameCount   => Usize
  | .getLevel _  => Kernel.level_ast.Univ
  | .getNode _   => Kernel.expr_ast.Node
  | .termCounts  => Usize × Usize
  | .count       => Usize

/-- Dependent ABI return type for every `Call` constructor, distinguishing `.Ok` from `.Err`
for fallible entry points and returning fresh `InputId`/`TokenId` handles on creation. -/
def CallReturn : Call → Type
  | .newInput _       => InputId
  | .strName _ _ _    => U32
  | .numName _ _ _    => U32
  | .level _ _        => U32
  | .node _ _         => U32
  | .declare _ _      => Kernel.core.result.Result Unit KernelError
  | .flush _          => Kernel.core.result.Result Unit KernelError
  | .checkpoint _     => Kernel.core.result.Result TokenId KernelError
  | .commitCp _ _     => Kernel.core.result.Result Unit KernelError
  | .rollbackCp _ _   => Kernel.core.result.Result Unit KernelError
  | .whnfUnder _ _ _ _  => Kernel.core.result.Result U32 KernelError
  | .inferUnder _ _ _ _ => Kernel.core.result.Result U32 KernelError
  | .defEqUnder _ _ _ _ _ => Kernel.core.result.Result Bool KernelError
  | .viewOp _ op      => ViewCallReturn op
  | .artifactOp _ op  => ArtifactCallReturn op
  | .snapshotOp op    => SnapshotCallReturn op
  | .inspect _ op     => InspectReturn op
  | .releaseMem _     => Kernel.core.result.Result Unit KernelError
  | .takeRelease _    => Bool

/-- Per-thread declaring limits and cancellation state projected from `with_limits` (`limits.rs:23-45`). -/
structure ThreadLimits where
  maxSteps : Option Nat
  cancelled : Bool
  memoryBudget : Option Nat
  deriving DecidableEq, Repr

/-- Physical atomic destination rename publication observed at a snapshot boundary. -/
structure RenameEvent where
  destination : String
  bytes : ByteArray
  isBootstrap : Bool
  exportPath : Option String
  sections : List (U32 × Digest)
  toolchain : Option Digest

/-- Caller-owned transaction token stored in `HostState`: either a plain `Checkpoint`
or a module-artifact `ModuleCheckpoint` (two ordered checkpoint slots plus toolchain). -/
inductive TokenSlot where
  | plain (cp : Kernel.parse.transaction.Checkpoint)
  | «module» (pubCp modCp : Kernel.parse.transaction.Checkpoint) (toolchain : Digest)

/-- Physical host state across incremental API calls: live `Input` and owned token stores,
active owner identities, thread limits, and immutable cross-process products/files. -/
structure HostState where
  inputs : InputId → Option Kernel.parse.Input
  nextInputId : InputId
  tokens : TokenId → Option TokenSlot
  nextTokenEvent : Nat
  activeOwnerIds : InputId → List Nat
  tokenOwnerIds : TokenId → Option (Nat × Option Nat)
  limits : ThreadLimits
  files : String → Option ByteArray
  immutableMappings : Nat → Option ByteArray
  publishedSections : List SectionVal
  publishedRenames : List RenameEvent

/-- The empty initial host state (`endState []`). -/
def HostState.empty : HostState where
  inputs := fun _ => none
  nextInputId := 0
  tokens := fun _ => none
  nextTokenEvent := 0
  activeOwnerIds := fun _ => []
  tokenOwnerIds := fun _ => none
  limits := { maxSteps := none, cancelled := false, memoryBudget := none }
  files := fun _ => none
  immutableMappings := fun _ => none
  publishedSections := []
  publishedRenames := []

/-- Physical host observations recorded at a call boundary: between-boundary caller drops and
external environment changes, file bytes read, atomic destination renames, and nondeterministic
host choices resolving opaque library calls. No inner-bind instrumentation appears here. -/
structure HostObs (_c : Call) where
  droppedInputs : List InputId
  droppedTokens : List TokenId
  externalFilesBefore : String → Option ByteArray
  limitsBefore : ThreadLimits
  fileBytesRead : Option ByteArray
  publishedRename : Option RenameEvent
  installedDelta : List (U32 × Kernel.env.Decl)
  removedKeys : List U32
  scheduleChoice : Nat
  allocIdentityChoice : Nat

/-- Call-boundary record of one normally returning extracted call: pre-state, return value
(distinguishing `.Ok` from `.Err` for fallible entry points), post-state, and physical host
observations (emitted/acquired immutable byte buffers, file renames, nondeterministic host
choices resolving opaque library calls). No inner-bind instrumentation appears here. -/
structure CallEvent where
  call    : Call
  pre     : HostState
  ret     : CallReturn call
  post    : HostState
  hostObs : HostObs call

/-- A concrete finite prefix of normally returning calls. -/
abbrev RustPrefix := List CallEvent

/-- Final host state of a finite prefix (`endState [] = HostState.empty`,
`endState (p ++ [ev]) = ev.post`). -/
def endState (p : RustPrefix) : HostState :=
  match p.getLast? with
  | none => HostState.empty
  | some ev => ev.post

/-- Drained predicate on an `Input` (`ideas/kernel-end-statement.md` §1.2):
neither poisoned nor holding queued jobs or pending worker handles. -/
def drained (r : Kernel.parse.Input) : Prop :=
  r.transaction_failed = false ∧ r.jobs.val.isEmpty = true ∧ r.pending.val.isEmpty = true

/-- Encode a Lean `String` as an Aeneas UTF-8 byte slice `Str` (when its byte length fits in `Usize`). -/
def stringToStr (s : String) (h : s.toUTF8.size ≤ Usize.max) : Str :=
  ⟨s.toUTF8.toList.map (fun b => U8.ofNat b.toNat), by simp; exact h⟩

/-- Convert a `List U32` into an Aeneas `alloc.vec.Vec U32` (when its length fits in `Usize`). -/
def listToVec (xs : List U32) (h : xs.length ≤ Usize.max) : alloc.vec.Vec U32 :=
  ⟨xs, h⟩

/-- Physical lookup of a declaration row `n` in an `Input`'s `env.decls` map via the
fixed extracted `Kernel.storage.Map.get` function. -/
def lookupDeclInMap (m : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)) (n : U32) :
    Result (Option Kernel.env.Decl) :=
  Kernel.storage.Map.get
    Kernel.U32.Insts.CoreHashHash
    Kernel.core.cmp.EqU32
    Kernel.U32.Insts.Leap_kernelStorageStableHash
    Kernel.U32.Insts.CoreHashHash
    Kernel.core.cmp.EqU32
    Kernel.U32.Insts.Leap_kernelStorageStableHash
    (Kernel.core.borrow.Borrow.Blanket U32)
    m n

/-- Physical declaration-map delta between `preMap` and `postMap` (faithful to any transition,
including buggy deletions or extra insertions, so `ExecPinned` never filters out buggy maps). -/
def MapDeltaMatches
    (preMap postMap : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl))
    (installed : List (U32 × Kernel.env.Decl)) (removed : List U32) : Prop :=
  (installed.map Prod.fst).Nodup ∧
  removed.Nodup ∧
  (∀ p ∈ installed,
    lookupDeclInMap postMap p.1 = Result.ok (some p.2) ∧
    lookupDeclInMap preMap p.1 ≠ Result.ok (some p.2)) ∧
  (∀ k ∈ removed,
    lookupDeclInMap postMap k = Result.ok none ∧
    lookupDeclInMap preMap k ≠ Result.ok none) ∧
  (∀ k : U32,
    lookupDeclInMap postMap k ≠ lookupDeclInMap preMap k →
    (∃ d, lookupDeclInMap postMap k = Result.ok (some d) ∧ (k, d) ∈ installed) ∨
    (lookupDeclInMap postMap k = Result.ok none ∧ k ∈ removed) ∨
    (∀ r, lookupDeclInMap postMap k ≠ Result.ok r))

/-- Physical declaration-map contents of a freshly loaded `Input` (`load`/`loadMapped`/`loadBootstrapMapped`). -/
def LoadedMapMatches
    (postMap : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl))
    (installed : List (U32 × Kernel.env.Decl)) : Prop :=
  (installed.map Prod.fst).Nodup ∧
  (∀ p ∈ installed, lookupDeclInMap postMap p.1 = Result.ok (some p.2)) ∧
  (∀ k d, lookupDeclInMap postMap k = Result.ok (some d) → (k, d) ∈ installed)

/-- Between-boundary host transition: allows caller-owned input/token drops, external file
updates, and thread-limit updates while framing all surviving kernel inputs, surviving owned
tokens, owner identities, immutable mappings, and already published products. -/
def HostFrameBetween {c : Call} (st : HostState) (obs : HostObs c) (pre : HostState) : Prop :=
  (∀ iid, pre.inputs iid = if iid ∈ obs.droppedInputs then none else st.inputs iid) ∧
  pre.nextInputId = st.nextInputId ∧
  (∀ tid, pre.tokens tid = if tid ∈ obs.droppedTokens then none else st.tokens tid) ∧
  pre.nextTokenEvent = st.nextTokenEvent ∧
  (∀ iid, pre.activeOwnerIds iid = if iid ∈ obs.droppedInputs then [] else st.activeOwnerIds iid) ∧
  (∀ tid, pre.tokenOwnerIds tid = if tid ∈ obs.droppedTokens then none else st.tokenOwnerIds tid) ∧
  pre.limits = obs.limitsBefore ∧
  pre.files = obs.externalFilesBefore ∧
  pre.immutableMappings = st.immutableMappings ∧
  pre.publishedSections = st.publishedSections ∧
  pre.publishedRenames = st.publishedRenames

/-- Frame all inputs other than `iid`, and update input `iid` to `inp'`, preserving all tokens,
files, immutable mappings, and publications. -/
def FrameUpdateInput (pre post : HostState) (iid : InputId) (inp' : Kernel.parse.Input) : Prop :=
  (∀ j, post.inputs j = if j = iid then some inp' else pre.inputs j) ∧
  post.nextInputId = pre.nextInputId ∧
  post.tokens = pre.tokens ∧
  post.nextTokenEvent = pre.nextTokenEvent ∧
  post.activeOwnerIds = pre.activeOwnerIds ∧
  post.tokenOwnerIds = pre.tokenOwnerIds ∧
  post.limits = pre.limits ∧
  post.files = pre.files ∧
  post.immutableMappings = pre.immutableMappings ∧
  post.publishedSections = pre.publishedSections ∧
  post.publishedRenames = pre.publishedRenames

/-- Validated manifest prefix for `import_module_artifact` (`artifact/manifest.rs:58-89`, §1.2). -/
structure ValidImportManifest (module : ModuleSpec) (bytes : ByteArray) (expectedHash : Digest) : Prop where
  digestMatches : expectedHash.size = 32
  manifestHeaderValid : bytes.size ≥ 4
  toolchainMatches : module.toolchain.size = 32

/-- Preflight opening predicate `opens(ev)` for artifact begin/import calls
(`ideas/kernel-end-statement.md` §1.2, `artifact/mod.rs:105-262`). -/
def opens (ev : CallEvent) : Prop :=
  match ev.call with
  | .artifactOp iid (.beginModuleArtifact modSpec) =>
    ∃ inp, ev.pre.inputs iid = some inp ∧
      inp.transaction_failed = false ∧
      inp.views.current = none ∧
      modSpec.toolchain.size = 32
  | .artifactOp iid (.importModuleArtifact modSpec bytes expectedHash) =>
    ∃ inp, ev.pre.inputs iid = some inp ∧
      inp.transaction_failed = false ∧
      inp.views.current = none ∧
      ValidImportManifest modSpec bytes expectedHash
  | _ => False

/-- Unextracted M4 call-boundary step relation (open extraction obligation per §1.1 & §5:
M4 roots are not yet in the M1–M3 slice image). Enforces at minimum framing of untouched inputs
and immutable mappings, and records file/section/rename effects. -/
def StepPinnedM4 (ev : CallEvent) : Prop :=
  match ev.call with
  | .viewOp iid _ =>
    ∃ inp inp', ev.pre.inputs iid = some inp ∧ FrameUpdateInput ev.pre ev.post iid inp'
  | .artifactOp iid _ =>
    ∃ inp inp', ev.pre.inputs iid = some inp ∧
      (∀ j, j ≠ iid → ev.post.inputs j = ev.pre.inputs j) ∧
      ev.post.immutableMappings = ev.pre.immutableMappings
  | .snapshotOp _ =>
    (∀ j, j < ev.pre.nextInputId → ev.post.inputs j = ev.pre.inputs j) ∧
    ev.post.immutableMappings = ev.pre.immutableMappings
  | .inspect iid _ =>
    ∃ inp, ev.pre.inputs iid = some inp ∧
      ev.post = ev.pre
  | .releaseMem iid =>
    ∃ inp inp', ev.pre.inputs iid = some inp ∧ FrameUpdateInput ev.pre ev.post iid inp'
  | .takeRelease iid =>
    ∃ inp inp', ev.pre.inputs iid = some inp ∧ FrameUpdateInput ev.pre ev.post iid inp'
  | _ => False

/-- Single-step pinned transition `StepPinned st ev` (`ideas/kernel-end-statement.md` §1.1):
1. `ev.pre` arises from `st` via `HostFrameBetween st ev.hostObs ev.pre`.
2. For every M1–M3 call, `(ev.ret, ev.post)` satisfies the exact graph equation of the
   fixed Aeneas-extracted function in `Kernel.Funs`, framing untouched inputs/tokens and
   applying by-value moves (e.g. `rollbackCp` consumes `tid` even on refusal; `commitCp`
   borrows `tid`).
3. For M4 calls, `StepPinnedM4 ev` applies until M4 roots are extracted into `Kernel.Funs`. -/
def StepPinned (st : HostState) (ev : CallEvent) : Prop :=
  HostFrameBetween st ev.hostObs ev.pre ∧
  match ev with
  | ⟨.newInput threads, pre, ret, post, _⟩ =>
    ∃ inp', Kernel.parse.Input.new threads = Result.ok inp' ∧
      ret = pre.nextInputId ∧
      (∀ j, post.inputs j = if j = ret then some inp' else pre.inputs j) ∧
      post.nextInputId = pre.nextInputId + 1 ∧
      post.tokens = pre.tokens ∧
      post.nextTokenEvent = pre.nextTokenEvent ∧
      post.activeOwnerIds = pre.activeOwnerIds ∧
      post.tokenOwnerIds = pre.tokenOwnerIds ∧
      post.limits = pre.limits ∧
      post.files = pre.files ∧
      post.immutableMappings = pre.immutableMappings ∧
      post.publishedSections = pre.publishedSections ∧
      post.publishedRenames = pre.publishedRenames
  | ⟨.strName iid pfx s, pre, ret, post, _⟩ =>
    ∃ inp inp' (hs : s.toUTF8.size ≤ Usize.max),
      pre.inputs iid = some inp ∧
      Kernel.parse.Input.str_name inp pfx (stringToStr s hs) = Result.ok (ret, inp') ∧
      FrameUpdateInput pre post iid inp'
  | ⟨.numName iid pfx k, pre, ret, post, _⟩ =>
    ∃ inp inp',
      pre.inputs iid = some inp ∧
      Kernel.parse.Input.num_name inp pfx k = Result.ok (ret, inp') ∧
      FrameUpdateInput pre post iid inp'
  | ⟨.level iid u, pre, ret, post, _⟩ =>
    ∃ inp inp',
      pre.inputs iid = some inp ∧
      Kernel.parse.Input.level inp u = Result.ok (ret, inp') ∧
      FrameUpdateInput pre post iid inp'
  | ⟨.node iid e, pre, ret, post, _⟩ =>
    ∃ inp inp',
      pre.inputs iid = some inp ∧
      Kernel.parse.Input.node inp e = Result.ok (ret, inp') ∧
      FrameUpdateInput pre post iid inp'
  | ⟨.declare iid d, pre, ret, post, obs⟩ =>
    ∃ inp inp',
      pre.inputs iid = some inp ∧
      Kernel.declaration.Input.declare inp d = Result.ok (ret, inp') ∧
      MapDeltaMatches inp.env.decls inp'.env.decls obs.installedDelta obs.removedKeys ∧
      FrameUpdateInput pre post iid inp'
  | ⟨.flush iid, pre, ret, post, _⟩ =>
    ∃ inp inp',
      pre.inputs iid = some inp ∧
      Kernel.parse.Input.flush inp = Result.ok (ret, inp') ∧
      FrameUpdateInput pre post iid inp'
  | ⟨.checkpoint iid, pre, ret, post, _⟩ =>
    ∃ inp inp' rawRet,
      pre.inputs iid = some inp ∧
      Kernel.parse.transaction.Input.checkpoint inp = Result.ok (rawRet, inp') ∧
      match rawRet, ret with
      | .Ok cp, .Ok tid =>
        tid = (pre.nextTokenEvent, 0) ∧
        (∀ j, post.inputs j = if j = iid then some inp' else pre.inputs j) ∧
        post.nextInputId = pre.nextInputId ∧
        (∀ t, post.tokens t = if t = tid then some (.plain cp) else pre.tokens t) ∧
        post.nextTokenEvent = pre.nextTokenEvent + 1 ∧
        (∀ j, post.activeOwnerIds j =
          if j = iid then pre.nextTokenEvent :: pre.activeOwnerIds j else pre.activeOwnerIds j) ∧
        (∀ t, post.tokenOwnerIds t =
          if t = tid then some (pre.nextTokenEvent, none) else pre.tokenOwnerIds t) ∧
        post.limits = pre.limits ∧
        post.files = pre.files ∧
        post.immutableMappings = pre.immutableMappings ∧
        post.publishedSections = pre.publishedSections ∧
        post.publishedRenames = pre.publishedRenames
      | .Err e₁, .Err e₂ =>
        e₁ = e₂ ∧ FrameUpdateInput pre post iid inp'
      | _, _ => False
  | ⟨.commitCp iid tid, pre, ret, post, _⟩ =>
    ∃ inp inp' cp,
      pre.inputs iid = some inp ∧
      pre.tokens tid = some (.plain cp) ∧
      Kernel.parse.transaction.Input.commit_checkpoint inp cp = Result.ok (ret, inp') ∧
      -- `commit_checkpoint` borrows its token: caller retains possession of `tid`.
      (∀ j, post.inputs j = if j = iid then some inp' else pre.inputs j) ∧
      post.nextInputId = pre.nextInputId ∧
      post.tokens = pre.tokens ∧
      post.nextTokenEvent = pre.nextTokenEvent ∧
      (∀ j, post.activeOwnerIds j =
        match ret with
        | .Ok () => if j = iid then (pre.activeOwnerIds j).tail else pre.activeOwnerIds j
        | .Err _ => pre.activeOwnerIds j) ∧
      post.tokenOwnerIds = pre.tokenOwnerIds ∧
      post.limits = pre.limits ∧
      post.files = pre.files ∧
      post.immutableMappings = pre.immutableMappings ∧
      post.publishedSections = pre.publishedSections ∧
      post.publishedRenames = pre.publishedRenames
  | ⟨.rollbackCp iid tid, pre, ret, post, _⟩ =>
    ∃ inp inp' cp,
      pre.inputs iid = some inp ∧
      pre.tokens tid = some (.plain cp) ∧
      Kernel.parse.transaction.Input.rollback inp cp = Result.ok (ret, inp') ∧
      -- `rollback` consumes its token by value even on a wrong-owner refusal.
      (∀ j, post.inputs j = if j = iid then some inp' else pre.inputs j) ∧
      post.nextInputId = pre.nextInputId ∧
      (∀ t, post.tokens t = if t = tid then none else pre.tokens t) ∧
      post.nextTokenEvent = pre.nextTokenEvent ∧
      (∀ j, post.activeOwnerIds j =
        match ret with
        | .Ok () => if j = iid then (pre.activeOwnerIds j).tail else pre.activeOwnerIds j
        | .Err _ => pre.activeOwnerIds j) ∧
      (∀ t, post.tokenOwnerIds t = if t = tid then none else pre.tokenOwnerIds t) ∧
      post.limits = pre.limits ∧
      post.files = pre.files ∧
      post.immutableMappings = pre.immutableMappings ∧
      post.publishedSections = pre.publishedSections ∧
      post.publishedRenames = pre.publishedRenames
  | ⟨.whnfUnder iid params e n, pre, ret, post, _⟩ =>
    ∃ inp inp' (hp : params.length ≤ Usize.max),
      pre.inputs iid = some inp ∧
      Kernel.parse.query.Input.whnf_under inp (listToVec params hp) e n = Result.ok (ret, inp') ∧
      FrameUpdateInput pre post iid inp'
  | ⟨.inferUnder iid params e n, pre, ret, post, _⟩ =>
    ∃ inp inp' (hp : params.length ≤ Usize.max),
      pre.inputs iid = some inp ∧
      Kernel.parse.query.Input.infer_under inp (listToVec params hp) e n = Result.ok (ret, inp') ∧
      FrameUpdateInput pre post iid inp'
  | ⟨.defEqUnder iid params a b n, pre, ret, post, _⟩ =>
    ∃ inp inp' (hp : params.length ≤ Usize.max),
      pre.inputs iid = some inp ∧
      Kernel.parse.query.Input.is_def_eq_under inp (listToVec params hp) a b n = Result.ok (ret, inp') ∧
      FrameUpdateInput pre post iid inp'
  | ev@⟨.viewOp _ _, _, _, _, _⟩ => StepPinnedM4 ev
  | ev@⟨.artifactOp _ _, _, _, _, _⟩ => StepPinnedM4 ev
  | ev@⟨.snapshotOp _, _, _, _, _⟩ => StepPinnedM4 ev
  | ev@⟨.inspect _ _, _, _, _, _⟩ => StepPinnedM4 ev
  | ev@⟨.releaseMem _, _, _, _, _⟩ => StepPinnedM4 ev
  | ev@⟨.takeRelease _, _, _, _, _⟩ => StepPinnedM4 ev

/-- `ExecPinned p` holds iff `p` is generated inductively from the empty host state by
applying the fixed Aeneas-extracted Rust function for each `ev.call` to `ev.pre`, obtaining
`Aeneas.Std.Result.ok (ev.ret, ev.post)` at the recorded host choices (§5). -/
inductive ExecPinned : RustPrefix → Prop where
  | nil  : ExecPinned []
  | snoc {p ev} : ExecPinned p → StepPinned (endState p) ev → ExecPinned (p ++ [ev])

/-- Check that every name/level/expression handle embedded in a `Node` lies in-range of the
given arena sizes (`nameCount`, `levelCount`, `nodeCount`). -/
def NodeHandlesLive (nameCount levelCount nodeCount : Nat) : Kernel.expr_ast.Node → Prop
  | .Bound _ => True
  | .Free _ => True
  | .Sort l => l.val < levelCount
  | .Const n us => n.val < nameCount ∧
      match us with
      | none => True
      | some v => ∀ l ∈ v.val, l.val < levelCount
  | .App f a => f.val < nodeCount ∧ a.val < nodeCount
  | .Lam t b => t.val < nodeCount ∧ b.val < nodeCount
  | .Pi t b => t.val < nodeCount ∧ b.val < nodeCount
  | .Let t v b => t.val < nodeCount ∧ v.val < nodeCount ∧ b.val < nodeCount
  | .Proj owner _ s => owner.val < nameCount ∧ s.val < nodeCount
  | .Nat _ => True
  | .Str _ => True

/-- Check that every level/name handle embedded in a `Univ` lies in-range. -/
def UnivHandlesLive (nameCount levelCount : Nat) : Kernel.level_ast.Univ → Prop
  | .Zero => True
  | .Param n => n.val < nameCount
  | .Succ a => a.val < levelCount
  | .Max a b => a.val < levelCount ∧ b.val < levelCount
  | .IMax a b => a.val < levelCount ∧ b.val < levelCount

/-- Check that a `Signature`'s name, parameter names, and type handle are live in the input's arenas. -/
def SigHandlesLive (nameCount nodeCount : Nat) (sig : Kernel.declaration.Signature) : Prop :=
  sig.«name».val < nameCount ∧
  (∀ p ∈ sig.params.val, p.val < nameCount) ∧
  sig.ty.val < nodeCount

/-- Check that all handles embedded in a submitted `Declaration` are live in the input's arenas. -/
def DeclHandlesLive (nameCount nodeCount : Nat) : Kernel.declaration.Declaration → Prop
  | .Axiom sig _ => SigHandlesLive nameCount nodeCount sig
  | .Definition sig val _ _ => SigHandlesLive nameCount nodeCount sig ∧ val.val < nodeCount
  | .Theorem sig val => SigHandlesLive nameCount nodeCount sig ∧ val.val < nodeCount
  | .Opaque sig val _ => SigHandlesLive nameCount nodeCount sig ∧ val.val < nodeCount
  | .Inductive blk =>
    ∀ ind ∈ blk.types.val,
      SigHandlesLive nameCount nodeCount ind.signature ∧
      ∀ ctor ∈ ind.constructors.val, SigHandlesLive nameCount nodeCount ctor.signature
  | .Quotient sig _ => SigHandlesLive nameCount nodeCount sig
  | .MutualDefinitions defs _ =>
    ∀ md ∈ defs.val, SigHandlesLive nameCount nodeCount md.signature ∧ md.value.val < nodeCount

/-- Physical arena extent sizes of an `Input` (names, levels, nodes). -/
structure ArenaSizes where
  nameCount : Nat
  levelCount : Nat
  nodeCount : Nat

/-- Total extent of a `verified_arena.Arena`: frozen base length plus local tail length. -/
def arenaLen {T : Type} (a : Kernel.verified_arena.Arena T) : Nat :=
  a.base.len.val + a.tail.val.length

/-- Physical cell lookup in an in-memory `verified_arena.Arena` (`none` outside extent or in an
unmapped flat base whose decoding is supplied by the fixed byte-format equations of §2/§4.1). -/
def arenaCell {T : Type} (a : Kernel.verified_arena.Arena T) (i : Nat) : Option T :=
  if i < a.base.len.val then
    a.base.values.val[i]?
  else
    a.tail.val[i - a.base.len.val]?

/-- Physical arena extents extracted from a live `Input` (`env.name_keys`, `t.u.levels`, `t.scope.nodes`). -/
def inputArenaSizes (inp : Kernel.parse.Input) : ArenaSizes where
  nameCount := arenaLen inp.env.name_keys
  levelCount := arenaLen inp.t.u.levels
  nodeCount := arenaLen inp.t.scope.nodes

/-- Single-event liveness discipline (`ideas/kernel-end-statement.md` §1.1):
own-arena live argument slots, caller possession of owned inputs/tokens, and immutable mapped backing.
Does not require closed terms, matching top tokens, or successful checks. -/
def LiveEvent (ev : CallEvent) : Prop :=
  match ev.call with
  | .newInput _ => True
  | .strName iid pfx s =>
    ∃ inp, ev.pre.inputs iid = some inp ∧
      pfx.val < (inputArenaSizes inp).nameCount ∧
      s.toUTF8.size ≤ Usize.max
  | .numName iid pfx _ =>
    ∃ inp, ev.pre.inputs iid = some inp ∧
      pfx.val < (inputArenaSizes inp).nameCount
  | .level iid u =>
    ∃ inp, ev.pre.inputs iid = some inp ∧
      UnivHandlesLive (inputArenaSizes inp).nameCount (inputArenaSizes inp).levelCount u
  | .node iid e =>
    ∃ inp, ev.pre.inputs iid = some inp ∧
      NodeHandlesLive (inputArenaSizes inp).nameCount (inputArenaSizes inp).levelCount
        (inputArenaSizes inp).nodeCount e
  | .declare iid d =>
    ∃ inp, ev.pre.inputs iid = some inp ∧
      DeclHandlesLive (inputArenaSizes inp).nameCount (inputArenaSizes inp).nodeCount d
  | .flush iid => ∃ inp, ev.pre.inputs iid = some inp
  | .checkpoint iid => ∃ inp, ev.pre.inputs iid = some inp
  | .commitCp iid tid =>
    (∃ inp, ev.pre.inputs iid = some inp) ∧
    (∃ cp, ev.pre.tokens tid = some (.plain cp))
  | .rollbackCp iid tid =>
    (∃ inp, ev.pre.inputs iid = some inp) ∧
    (∃ cp, ev.pre.tokens tid = some (.plain cp))
  | .whnfUnder iid params e _ =>
    ∃ inp, ev.pre.inputs iid = some inp ∧
      params.length ≤ Usize.max ∧
      (∀ p ∈ params, p.val < (inputArenaSizes inp).nameCount) ∧
      e.val < (inputArenaSizes inp).nodeCount
  | .inferUnder iid params e _ =>
    ∃ inp, ev.pre.inputs iid = some inp ∧
      params.length ≤ Usize.max ∧
      (∀ p ∈ params, p.val < (inputArenaSizes inp).nameCount) ∧
      e.val < (inputArenaSizes inp).nodeCount
  | .defEqUnder iid params a b _ =>
    ∃ inp, ev.pre.inputs iid = some inp ∧
      params.length ≤ Usize.max ∧
      (∀ p ∈ params, p.val < (inputArenaSizes inp).nameCount) ∧
      a.val < (inputArenaSizes inp).nodeCount ∧
      b.val < (inputArenaSizes inp).nodeCount
  | .viewOp iid _ => ∃ inp, ev.pre.inputs iid = some inp
  | .artifactOp iid op =>
    (∃ inp, ev.pre.inputs iid = some inp) ∧
    match op with
    | .rollbackModuleArtifact tid | .commitModuleArtifact tid _ _ =>
      ∃ p m tc, ev.pre.tokens tid = some (.«module» p m tc)
    | _ => True
  | .snapshotOp op =>
    match op with
    | .write iid _ | .writeBootstrap iid _ _ _ => ∃ inp, ev.pre.inputs iid = some inp
    | _ => True
  | .inspect iid op =>
    ∃ inp, ev.pre.inputs iid = some inp ∧
      match op with
      | .getDecl n | .nameKey n | .nameText n => n.val < (inputArenaSizes inp).nameCount
      | .getLevel l => l.val < (inputArenaSizes inp).levelCount
      | .getNode e => e.val < (inputArenaSizes inp).nodeCount
      | .nameCount | .termCounts | .count => True
  | .releaseMem iid => ∃ inp, ev.pre.inputs iid = some inp
  | .takeRelease iid => ∃ inp, ev.pre.inputs iid = some inp

/-- Prefix liveness (`ideas/kernel-end-statement.md` §1.1). -/
def Live (p : RustPrefix) : Prop :=
  ∀ ev ∈ p, LiveEvent ev

/-- Milestone tier assignment (`ideas/kernel-end-statement.md` §6):
1 for M1 (creation/builders/declare/flush), 2 for M2 (transactions), 3 for M3 (queries),
4 for M4 (views/artifacts/snapshots/inspections/memory). -/
def tier : Call → Nat
  | .newInput _       => 1
  | .strName _ _ _    => 1
  | .numName _ _ _    => 1
  | .level _ _        => 1
  | .node _ _         => 1
  | .declare _ _      => 1
  | .flush _          => 1
  | .checkpoint _     => 2
  | .commitCp _ _     => 2
  | .rollbackCp _ _   => 2
  | .whnfUnder _ _ _ _    => 3
  | .inferUnder _ _ _ _   => 3
  | .defEqUnder _ _ _ _ _ => 3
  | .viewOp _ _       => 4
  | .artifactOp _ _   => 4
  | .snapshotOp _     => 4
  | .inspect _ _      => 4
  | .releaseMem _     => 4
  | .takeRelease _    => 4

/-- Milestone call alphabet `Allowed m`: all calls at tier `≤ m`. -/
def Allowed (m : Nat) (c : Call) : Prop := tier c ≤ m

/-- Full API call alphabet (`Allowed 4`). -/
def FullAlphabet : Call → Prop := Allowed 4

end Leap.EndStatement
