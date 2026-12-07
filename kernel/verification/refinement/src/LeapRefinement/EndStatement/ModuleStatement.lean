module

public import LeapRefinement.EndStatement.ModuleJournal
public import LeapRefinement.EndStatement.Statement

/-!
# The physical accounting of module observations

`ideas/kernel-soundness/module-interface.md`, `ModulePhysicalAt` with `sessionPhysicalAtWithModuleFrames`: the session
kinds of module observation. Each clause is M1's `PhysicalAt` clause (`Statement.lean`) with the event's host states
read as module host states, the cut's installed entries read along the module history (`moduleCutEntries`), and the
cases a module call adds:
- a settled cut a begin or import promotes is observed at the opening checkpoint's receiver (`openingArenas`);
- a frame a begin saves is checked against the module marks and the opening checkpoint's receiver;
- view data is the receiver's, a mark's view data the receiver's at the mark.

On a prefix of session calls only, each clause is M1's clause at the session projection.
-/

@[expose] public section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Kernel

/-- One installed row with its occurrence and the arenas it was installed at. -/
abbrev NamedRow := U32 × Occurrence × Kernel.env.Decl × CapturedArenas

/-- The rows a submitted record installed: the step by which `cutNamedRows` extends a cut. -/
def recordRows (r : SubmittedRecord) : List NamedRow :=
  (r.rows.rows.zipIdx).map fun ((k, d), pos) =>
    (k, { epoch := r.epoch, eventIdx := r.captured.eventIdx, rowInBlock := pos }, d, r.rows.postArenas)

theorem cutNamedRows_snoc (h : HistoryCut) (r : SubmittedRecord) :
    cutNamedRows (h.snoc r) = cutNamedRows h ++ recordRows r := rfl

/-- The rows an import's replay installed, at the import event, numbered as M1 numbers a block's rows. -/
def acquisitionRows (a : AcquisitionRecord) : List NamedRow :=
  (a.delta.rows.zipIdx).map fun ((k, d), pos) =>
    (k, { epoch := a.input, eventIdx := a.event, rowInBlock := pos }, d, a.delta.postArenas)

/-- The installed rows of a module history: M1's along a session history, the replay's rows at an import, and M1's
step for each submission settled after it. -/
def moduleCutNamedRows : ModuleHistory → List NamedRow
  | .base h => cutNamedRows h
  | .imported pred a suffix => moduleCutNamedRows pred ++ acquisitionRows a ++ suffix.flatMap recordRows

/-- The settled installed entries of a module history. -/
def moduleCutEntries (H : ModuleHistory) : List InstalledEntry :=
  (moduleCutNamedRows H).map fun (k, o, d, _) => { key := k, occ := o, settled := true, decl := d }

theorem moduleCutEntries_base (h : HistoryCut) : moduleCutEntries (.base h) = cutInstalledEntries h := rfl

/-- `EntryStatusInCut` along a module history. -/
def ModuleEntryStatusInCut (H : ModuleHistory) (Q : List SubmittedRecord) (e : InstalledEntry) : Prop :=
  if e.settled then
    ∃ arenas, (e.key, e.occ, e.decl, arenas) ∈ moduleCutNamedRows H
  else
    ∃ sub ∈ Q, ∃ pos,
      sub.rows.rows[pos]? = some (e.key, e.decl) ∧
      e.occ = { epoch := sub.epoch, eventIdx := sub.captured.eventIdx, rowInBlock := pos }

/-- `DuplicateMatches` along a module history. -/
def ModuleDuplicateMatches (H : ModuleHistory) (Q : List SubmittedRecord) (arenas : CapturedArenas)
    (fpRel : U32 → U128 → Prop) (d : Kernel.declaration.Declaration)
    (existing : List InstalledEntry) : Prop :=
  let ks := submittedPrimaryNames d
  ks ≠ [] ∧
  ks.Nodup ∧
  existing.map InstalledEntry.key = ks ∧
  (∀ e ∈ existing, ModuleEntryStatusInCut H Q e) ∧
  match d with
  | .MutualDefinitions defs s =>
    List.Forall₂ (fun a e =>
      dupSingle arenas fpRel (.Definition a.signature a.value a.hints s) e.decl) defs.val existing
  | .Inductive b =>
    (∀ i ∈ b.types.val,
      ∃ eI ∈ existing, eI.key = i.signature.«name» ∧ dupFormerEq arenas b i eI.decl ∧
      ∀ c ∈ i.constructors.val,
        ∃ eC ∈ existing, eC.key = c.signature.«name» ∧ dupCtorEq arenas b i c eC.decl)
  | _ =>
    ∃ e, existing = [e] ∧ dupSingle arenas fpRel d e.decl

theorem moduleDuplicateMatches_base (h : HistoryCut) (Q : List SubmittedRecord) (arenas : CapturedArenas)
    (fpRel : U32 → U128 → Prop) (d : Kernel.declaration.Declaration) (existing : List InstalledEntry) :
    ModuleDuplicateMatches (.base h) Q arenas fpRel d existing ↔ DuplicateMatches h Q arenas fpRel d existing :=
  Iff.rfl

/-- M1's boundary clause depends on the event alone. -/
theorem physicalAt_boundary_iff (p : RustPrefix) (idx : Nat) (ev : CallEvent) :
    PhysicalAt p (.boundary idx ev) ↔ p[idx]? = some ev ∧ PhysicalAt [ev] (.boundary 0 ev) := by
  simp only [PhysicalAt]
  constructor
  · rintro ⟨h, m⟩; exact ⟨h, rfl, m⟩
  · rintro ⟨h, -, m⟩; exact ⟨h, m⟩

/-- The owners of an input's active marks, as the session projection reads them. -/
def EndHostState.activeOwners (st : EndHostState) (i : InputId) : List Nat := (st.session 0 0).activeOwnerIds i

/-- The owner the session projection gives a token. -/
def EndHostState.tokenOwner (st : EndHostState) (t : TokenId) : Option Nat := (st.session 0 0).tokenOwnerIds t

/-- The event is an artifact begin or import. -/
def EndEvent.opensArtifact {LaterOp : Type → Type} (ev : EndEvent LaterOp) : Prop :=
  (∃ i arg, ev.call = .moduleOp (ModuleOp.beginArtifact i arg)) ∨
  (∃ i arg bytes hash, ev.call = .moduleOp (ModuleOp.importArtifact i arg bytes hash))

/-- The receiver after the first checkpoint an artifact begin or import takes on input `i`. -/
def OpeningAt {LaterOp : Type → Type} (ev : EndEvent LaterOp) (i : InputId) (mid : parse.Input) : Prop :=
  ev.opensArtifact ∧ ∃ preInp verdict, ev.pre.inputs i = some preInp ∧
    parse.transaction.Input.checkpoint preInp = .ok (verdict, mid)

/-- The physical accounting of the session kinds of module observation. The module boundary and product kinds are
not constrained here; `ModulePhysicalAt` adds their clauses. -/
def ModuleSessionPhysicalAt {LaterOp : Type → Type} (p : EndPrefix LaterOp) : ModuleObs LaterOp → Prop
  | .discrepancy _ _ => False
  | .sessionBoundary idx cev =>
    ∃ index call pre ret post obs,
      p[idx]? = some ⟨index, .session call, pre, ret, post, obs⟩ ∧
      cev = sessionEventAt index call ret pre post obs ∧
      PhysicalAt [cev] (.boundary 0 cev)
  | .currentState idx iid H _ failed arenas installedKeys =>
    ∃ ev inp,
      p[idx]? = some ev ∧
      ev.post.inputs iid = some inp ∧
      inp.transaction_failed = failed ∧
      arenas = captureArenas inp ∧
      (if failed then PhysicalCatalogueSub inp (moduleCutEntries H)
       else PhysicalCatalogueEq inp installedKeys)
  | .savedFrame idx iid fr _ =>
    ∃ ev inp saveEv,
      p[idx]? = some ev ∧
      ev.post.inputs iid = some inp ∧
      fr.eventIdx ≤ idx ∧
      p[fr.eventIdx]? = some saveEv ∧
      ((saveEv.opensArtifact ∧
        fr.tokenId ∈ (ev.post.marks iid).map (·.id) ∧
        fr.tokenId ∈ ((saveEv.post.marks iid).take 2).map (·.id) ∧
        ∃ mid, OpeningAt saveEv iid mid ∧ drained mid ∧
          fr.capturedArenas = captureArenas mid ∧ PhysicalCatalogueEq mid fr.capturedEntries) ∨
       (¬ saveEv.opensArtifact ∧
        ∃ saveInp,
          fr.ownerId ∈ ev.post.activeOwners iid ∧
          saveEv.post.inputs iid = some saveInp ∧
          (saveEv.post.activeOwners iid).head? = some fr.ownerId ∧
          saveEv.post.tokenOwner fr.tokenId = some fr.ownerId ∧
          drained saveInp ∧
          fr.capturedArenas = captureArenas saveInp ∧
          PhysicalCatalogueEq saveInp fr.capturedEntries))
  | .settledState idx iid H arenas =>
    ∃ ev,
      p[idx]? = some ev ∧
      ((∃ inp, ev.post.inputs iid = some inp ∧ drained inp ∧ arenas = captureArenas inp ∧
          PhysicalCatalogueEq inp (moduleCutEntries H)) ∨
       (∃ mid, OpeningAt ev iid mid ∧ drained mid ∧ arenas = captureArenas mid ∧
          PhysicalCatalogueEq mid (moduleCutEntries H)))
  | .retainedPrefix idx iid H arenas =>
    ∃ ev inp,
      p[idx]? = some ev ∧
      ev.post.inputs iid = some inp ∧
      arenas = captureArenas inp ∧
      PhysicalCatalogueSub inp (moduleCutEntries H)
  | .freshReceipt idx iid _ _ sub =>
    ∃ ev preInp inp,
      p[idx]? = some ev ∧
      ev.call = .session (.declare iid sub.captured.decl) ∧
      HEq ev.ret (core.result.Result.Ok () : core.result.Result Unit KernelError) ∧
      ev.pre.inputs iid = some preInp ∧
      ev.post.inputs iid = some inp ∧
      (∀ nm ∈ submittedPrimaryNames sub.captured.decl,
        lookupDeclInMap preInp.env.decls nm = Result.ok none) ∧
      ExactFreshRows sub.captured.preArenas (preInputFingerprint preInp) sub.captured.decl sub.rows ∧
      (∀ r ∈ sub.rows.rows, lookupDeclInMap inp.env.decls r.1 = Result.ok (some r.2))
  | .duplicateReceipt idx iid H Q decl preArenas existing delta =>
    ∃ ev preInp inp,
      p[idx]? = some ev ∧
      ev.call = .session (.declare iid decl) ∧
      HEq ev.ret (core.result.Result.Ok () : core.result.Result Unit KernelError) ∧
      ev.pre.inputs iid = some preInp ∧
      ev.post.inputs iid = some inp ∧
      preArenas = captureArenas preInp ∧
      ModuleDuplicateMatches H Q preArenas (preInputFingerprint preInp) decl existing ∧
      delta.rows = [] ∧
      delta.removed = []
  | .queryObs idx iid H _ _ _ _ _ _ preArenas postArenas =>
    ∃ ev preInp postInp,
      p[idx]? = some ev ∧
      ev.pre.inputs iid = some preInp ∧
      ev.post.inputs iid = some postInp ∧
      drained postInp ∧
      PhysicalCatalogueEq postInp (moduleCutEntries H) ∧
      preArenas = captureArenas preInp ∧
      postArenas = captureArenas postInp ∧
      (∀ i n, preArenas.nodes i = some n → postArenas.nodes i = some n) ∧
      (∀ i u, preArenas.levels i = some u → postArenas.levels i = some u) ∧
      (∀ i k, preArenas.keys i = some k → postArenas.keys i = some k)
  | .viewState idx iid views isRoot =>
    ∃ ev inp,
      p[idx]? = some ev ∧
      ev.post.inputs iid = some inp ∧
      inp.views = views ∧ inp.root = isRoot
  | .savedViews _ iid token views =>
    ∃ saveEv,
      p[token.1]? = some saveEv ∧
      ((saveEv.opensArtifact ∧ ∃ inp, saveEv.pre.inputs iid = some inp ∧ inp.views = views) ∨
       (¬ saveEv.opensArtifact ∧ ∃ inp, saveEv.post.inputs iid = some inp ∧ inp.views = views))
  | .moduleBoundary .. | .productObs .. => True

end Leap.EndStatement
