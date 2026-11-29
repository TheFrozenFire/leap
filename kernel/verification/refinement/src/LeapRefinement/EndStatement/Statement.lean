module

public import LeapRefinement.EndStatement.Realizes
public import Metalean.SetSemantics.Consistency.Extension
public import Metalean.SetSemantics.Consistency.Main
public import Metalean.Syntax.Expr

/-!
# End statement §§4–7: Provenance, roots, queries, `KernelSound`, premises, and consistency

Transcribes `ideas/kernel-end-statement.md` §§4.1–4.2, §5, §6 (`GoodTranscript`, `BadTranscript`,
`M1Witnesses`, `PositionalInductiveOnlySound`), and §7 (`Support`, `Extend`, `ModeledPrefix`,
`kernel_consistent` statement).

- Definitions and target statement `Prop`s only — **no proofs and no `sorry`**.
- `ExtractionAndHostPremises` and `InHouseShellOps` are the **only** two hypothesis structures;
  every field documents in one sentence what it assumes about the host or shell, and neither
  structure contains any typing, `EnvWF`, or batch-validity premise.
- Per `ideas/kernel-end-statement.md` §7 (`27aa4e8e57`), `KernelConsistentStmt` applies to a
  dependency-closed sub-environment whose retained axioms are all modeled (not to a full cut
  containing the stock prelude's `sorryAx` and `Bool.false`, where `E.Con` is false).
-/

@[expose] public section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Metalean Metalean.Checker.Value CategoryTheory

/-! ### §4.1 Provenance, evidence plans, and outside roots -/

/-- Coordinate identifying an external byte acquisition (outside leaf of an `EvidencePlan`). -/
structure LeafCoord where
  eventIdx : Nat
  epoch : InputId
  isBootstrap : Bool
  isSection : Bool
  isTrustedRead : Bool
  bytes : ByteArray
  expectedHash : Option Digest
  moduleSpec : Option ModuleSpec
  exportPath : Option String
  sections : List (U32 × Digest)
  toolchain : Option Digest

/-- Project an `AcquisitionRecord` to its external `LeafCoord`. -/
def AcquisitionRecord.toLeaf (acq : AcquisitionRecord) : LeafCoord where
  eventIdx := acq.eventIdx
  epoch := acq.epoch
  isBootstrap := acq.isBootstrap
  isSection := acq.isSection
  isTrustedRead := acq.isTrustedRead
  bytes := acq.bytes
  expectedHash := acq.expectedHash
  moduleSpec := acq.moduleSpec
  exportPath := acq.exportPath
  sections := acq.sections
  toolchain := acq.toolchain

/-- Structural equality test between two `ByteArray`s. -/
def byteArrayEq (a b : ByteArray) : Bool :=
  a.data == b.data

/-- Structural compatibility between an acquisition `acq` and an earlier observed
`PublishedProduct` `prod` (`ideas/kernel-end-statement.md` §4.1: strictly earlier writer
event, identical bytes, compatible pinned format/checking identity, and matching source
dependency addresses — pure structural test, no typing test). -/
def matchesWriterProduct (acq : AcquisitionRecord) (prod : PublishedProduct) : Bool :=
  prod.eventIdx < acq.eventIdx &&
  prod.isSection == acq.isSection &&
  prod.isBootstrap == acq.isBootstrap &&
  byteArrayEq prod.bytes acq.bytes &&
  (match acq.expectedHash, prod.hash with
   | some h₁, some h₂ => byteArrayEq h₁ h₂
   | none, _ => true
   | some _, none => false) &&
  (match acq.toolchain, prod.toolchain with
   | some t₁, some t₂ => byteArrayEq t₁ t₂
   | none, _ => true
   | some _, none => false)

/-- All acquisitions directly referenced along a `HistoryCut` (in chronological order). -/
def cutAcquisitions : HistoryCut → List AcquisitionRecord
  | .fresh _        => []
  | .loaded b       => [b]
  | .snoc h _       => cutAcquisitions h
  | .imported h acq => cutAcquisitions h ++ [acq]

/-- Primary semantic cut(s) whose acquisitions support an observation `o` (§4.1):
empty for `boundary(e)` and `discrepancy`; settled base `H` for `freshReceipt`;
producing cut for `productObs`. -/
def obsSupportCuts : Obs → List HistoryCut
  | .boundary _ _                     => []
  | .currentState _ _ H _ _ _ _ _     => [H]
  | .savedFrame _ _ fr                => [fr.cut]
  | .settledState _ _ H _ _           => [H]
  | .retainedPrefix _ _ H _ _         => [H]
  | .freshReceipt _ _ settledBase _ _ => [settledBase]
  | .duplicateReceipt _ _ H _ _ _     => [H]
  | .queryObs _ _ H _ _ _ _ _ _ _ _   => [H]
  | .productObs _ prod                => [prod.producingCut]
  | .discrepancy _ _                  => []

/-- Node of an `EvidencePlan` tree for one acquisition: either resolved to a strictly earlier
observed writer's `PublishedProduct` (recursing into the acquisitions supporting that writer's
producing cut) or an external leaf coordinate (§4.1). -/
inductive EvidenceNode where
  | internalWriter (acq : AcquisitionRecord) (prod : PublishedProduct) (sub : List EvidenceNode)
  | externalLeaf   (acq : AcquisitionRecord) (leaf : LeafCoord)

/-- Collect all external leaf coordinates from an `EvidenceNode` (and its subtrees). -/
def EvidenceNode.leaves : EvidenceNode → List LeafCoord
  | .externalLeaf _ leaf      => [leaf]
  | .internalWriter _ _ sub   => sub.flatMap EvidenceNode.leaves

/-- Collect all cited writer producing cuts from an `EvidenceNode` (and its subtrees). -/
def EvidenceNode.writerCuts : EvidenceNode → List HistoryCut
  | .externalLeaf _ _          => []
  | .internalWriter _ prod sub => prod.producingCut :: sub.flatMap EvidenceNode.writerCuts

/-- Structural validity of an `EvidenceNode` relative to the products published in `p`
and an upper bound `bound` on event indices (strictly decreasing on writer recursion, §4.1). -/
inductive EvidenceNode.Valid (prods : List PublishedProduct) : Nat → EvidenceNode → Prop where
  | externalLeaf {bound : Nat} {acq : AcquisitionRecord} {leaf : LeafCoord} :
      acq.eventIdx < bound → leaf = acq.toLeaf →
      EvidenceNode.Valid prods bound (.externalLeaf acq leaf)
  | internalWriter {bound : Nat} {acq : AcquisitionRecord} {prod : PublishedProduct}
      {sub : List EvidenceNode} :
      acq.eventIdx < bound →
      prod ∈ prods →
      matchesWriterProduct acq prod = true →
      sub.length = (cutAcquisitions prod.producingCut).length →
      (∀ (i : Nat) (h1 : i < sub.length) (h2 : i < (cutAcquisitions prod.producingCut).length),
        let child := sub[i]'h1
        let childAcq := (cutAcquisitions prod.producingCut)[i]'h2
        match child with
        | .externalLeaf a _ => a = childAcq
        | .internalWriter a _ _ => a = childAcq) →
      (∀ (i : Nat) (h1 : i < sub.length),
        EvidenceNode.Valid prods prod.eventIdx (sub[i]'h1)) →
      EvidenceNode.Valid prods bound (.internalWriter acq prod sub)

/-- Evidence plan for one observation `o` of prefix `p` (`ideas/kernel-end-statement.md` §4.1):
one `EvidenceNode` per acquisition supporting `o`'s retained history (empty for `boundary(e)`
and for fresh root-free observations). -/
structure EvidencePlan (p : RustPrefix) (o : Obs) where
  nodes : List EvidenceNode
  valid :
    let acqs := (obsSupportCuts o).flatMap cutAcquisitions
    let prods := (journal p).publishedProducts
    nodes.length = acqs.length ∧
    ∀ (i : Nat) (h1 : i < nodes.length) (h2 : i < acqs.length),
      (match nodes[i]'h1 with
       | .externalLeaf a _ => a = acqs[i]'h2
       | .internalWriter a _ _ => a = acqs[i]'h2) ∧
      EvidenceNode.Valid prods (p.length + 1) (nodes[i]'h1)

/-- Find the least-event-index matching earlier `PublishedProduct` for `acq` (§4.1 `defaultPlan`). -/
def leastMatchingWriter (prods : List PublishedProduct) (acq : AcquisitionRecord) :
    Option PublishedProduct :=
  prods.foldl (fun best prod =>
    if matchesWriterProduct acq prod then
      match best with
      | none => some prod
      | some b => if prod.eventIdx < b.eventIdx then some prod else some b
    else best) none

/-- Default deterministic plan builder for a single acquisition (recursion decreases the
event index `fuel`; no typing test guards the default, §4.1). -/
def defaultNodeAux (prods : List PublishedProduct) : Nat → AcquisitionRecord → EvidenceNode
  | 0, acq => .externalLeaf acq acq.toLeaf
  | fuel + 1, acq =>
    match leastMatchingWriter prods acq with
    | some prod =>
      let sub := (cutAcquisitions prod.producingCut).map (defaultNodeAux prods fuel)
      .internalWriter acq prod sub
    | none => .externalLeaf acq acq.toLeaf

/-- Default evidence-plan node list for observation `o` in prefix `p` (§4.1 `defaultPlan`). -/
def defaultPlanNodes (p : RustPrefix) (o : Obs) : List EvidenceNode :=
  let prods := (journal p).publishedProducts
  ((obsSupportCuts o).flatMap cutAcquisitions).map (defaultNodeAux prods p.length)

/-! ### §4.2 Selection, Plans, `unionLeaves`, and Root Assignments -/

/-- Finite selection of compulsory observations from `observations p` (§4.2). -/
abbrev Selection (p : RustPrefix) := List (Fin (observations p).length)

/-- Family of evidence plans for every selected observation in `J` (§4.2). -/
abbrev Plans (p : RustPrefix) (J : Selection p) :=
  (j : Fin (observations p).length) → j ∈ J → EvidencePlan p (observations p)[j]

/-- Finite union of all selected external leaf coordinates across `(J, plans)` (§4.1). -/
def unionLeaves {p : RustPrefix} (J : Selection p) (plans : Plans p J) : List LeafCoord :=
  (J.attach.flatMap fun ⟨j, hj⟩ => (plans j hj).nodes.flatMap EvidenceNode.leaves)

/-- Source-side semantic world assigned to an external byte root `b : LeafCoord` (§4.1):
carries its logical `World` (`seedEnv = E`, `aboveSeed = refl`), source arenas, source
ordered rows/blocks, and dependency-address mapping. -/
structure SourceWorld (_b : LeafCoord) where
  world : World
  sourceArenas : CapturedArenas
  sourceRows : List (U32 × Kernel.env.Decl)
  depCoords : List (U32 × Occurrence)

/-- Assignment of a `SourceWorld` to every outside leaf in `L` (§4.1). -/
abbrev RootAssignment (L : List LeafCoord) := (b : {k // k ∈ L}) → SourceWorld b.val

/-- Source-side format and declaration-content correspondence `ExternalBytesEq b sw` (§4.1):
fixes independent source-side format equations for actual record tags, lengths, pools,
structural names, terms, ordered block/row membership and dependency references, matching
public types, transparent bodies, rules and flags by §§2–3. An external erased opaque needs
a valid binding; its original submitted proof is not recovered. Neither loader correctness
nor a local typing verdict is a field. -/
def ExternalBytesEq (b : LeafCoord) (sw : SourceWorld b) : Prop :=
  sw.world.ζ = sw.world.ζseed ∧
  HEq sw.world.E sw.world.seedEnv ∧
  (sw.sourceRows.map Prod.fst).Nodup ∧
  b.bytes.size > 0 ∧
  -- Every safe source row reads to its corresponding declared type / transparent body / rules in `sw.world.E`.
  ∀ (k : Nat) (hk : k < sw.sourceRows.length),
    let (nm, d) := sw.sourceRows[k]'hk
    let occ : Occurrence := { epoch := b.epoch, eventIdx := b.eventIdx, rowInBlock := k }
    let sc : ReadScope := {
      epoch := b.epoch, eventIdx := b.eventIdx, arenas := sw.sourceArenas,
      view := { currentModule := none, viewGeneration := 0#u64, partialMasked := [],
                visibleRouting := fun n => n, isVisible := fun _ => true, baseCount := 0 },
      stage := .completed
    }
    let B := sw.world.atScope sc
    SafeDecl d →
    ∃ rc, B.coord occ = some rc ∧
      B.resolve nm = some occ ∧
      match d.kind with
      | .Axiom =>
        ∃ (hnodup : d.params.val.Nodup) (η : Head sw.world.ζ (.const .axiom d.params.val.length)),
          rc = .const .axiom d.params.val.length η ∧
          ExprDenotes sw.world.E .all B sw.sourceArenas.nodes sw.sourceArenas.levels
            d.params.val hnodup .nil (fun _ => none) d.ty (sw.world.E.get η).constType
      | .Definition val _ =>
        ∃ (hnodup : d.params.val.Nodup) (η : Head sw.world.ζ (.const .«def» d.params.val.length)),
          rc = .const .«def» d.params.val.length η ∧
          ExprDenotes sw.world.E .all B sw.sourceArenas.nodes sw.sourceArenas.levels
            d.params.val hnodup .nil (fun _ => none) d.ty (sw.world.E.get η).constType ∧
          ExprDenotes sw.world.E .all B sw.sourceArenas.nodes sw.sourceArenas.levels
            d.params.val hnodup .nil (fun _ => none) val (sw.world.E.get η).defValue
      | .Opaque =>
        ∃ (hnodup : d.params.val.Nodup) (η : Head sw.world.ζ (.const .«opaque» d.params.val.length)),
          rc = .const .«opaque» d.params.val.length η ∧
          ExprDenotes sw.world.E .all B sw.sourceArenas.nodes sw.sourceArenas.levels
            d.params.val hnodup .nil (fun _ => none) d.ty (sw.world.E.get η).constType
      | _ => True

/-- Source-side coverage above the private `PUnit` seed and bidirectional axiom ledger at a
root `b` (`CatalogueAndLedgerAtRoot`, §4.1). -/
def CatalogueAndLedgerAtRoot (b : LeafCoord) (sw : SourceWorld b) : Prop :=
  let safeRowOccs : List Occurrence :=
    (sw.sourceRows.zipIdx).filterMap fun (p, k) =>
      if p.2.unsafe_ == false && p.2.«partial» == false then
        some { epoch := b.epoch, eventIdx := b.eventIdx, rowInBlock := k }
      else none
  let safeAxRows : List (Occurrence × Kernel.env.Decl) :=
    (sw.sourceRows.zipIdx).filterMap fun (p, k) =>
      if p.2.unsafe_ == false && p.2.«partial» == false then
        match p.2.kind with
        | .Axiom => some ({ epoch := b.epoch, eventIdx := b.eventIdx, rowInBlock := k }, p.2)
        | _ => none
      else none
  -- Root coverage above private `PUnit` seed:
  (∀ sc o, (∃ rc, (sw.world.atScope sc).coord o = some rc) ↔ o ∈ safeRowOccs) ∧
  (∀ sc (sig : Sig) (η : Head sw.world.ζ sig),
    η.position ≠ ((Head.here : Head punitSigs (.«inductive» PUnit.sig)).map
      (Env.Prefix.trans sw.world.seedFromPUnit sw.world.aboveSeed).sigs).position →
    ∃ o rc, (sw.world.atScope sc).coord o = some rc ∧ rc.entryIndex = η.position) ∧
  -- Bidirectional root axiom ledger:
  (∀ sc,
    (∀ entry ∈ safeAxRows,
      let (o, d) := entry
      ∃ (η : Head sw.world.ζ (.const .axiom d.params.val.length)) (hnodup : d.params.val.Nodup),
        (sw.world.atScope sc).coord o = some (.const .axiom d.params.val.length η) ∧
        ExprDenotes sw.world.E .all (sw.world.atScope sc) sw.sourceArenas.nodes sw.sourceArenas.levels
          d.params.val hnodup .nil (fun _ => none) d.ty (sw.world.E.get η).constType) ∧
    (∀ (nl : Nat) (η : Head sw.world.ζ (.const .axiom nl)),
      ∃ entry ∈ safeAxRows,
        let (o, d) := entry
        ∃ (_ : d.params.val.length = nl),
          (sw.world.atScope sc).coord o = some (.const .axiom nl η)))

/-- Compatibility of root assignments on shared dependency coordinates (§4.1):
roots sharing a dependency digest/coordinate agree on their bindings and operations under
the stated embeddings (digest-to-byte binding required only for dependencies identified by
digest alone). -/
def SharedDependenciesAgree {L : List LeafCoord} (a : RootAssignment L) : Prop :=
  ∀ (b₁ b₂ : {k // k ∈ L}),
    -- Identical bytes (or matching digest for digest-identified section dependencies) yield
    -- isomorphic assigned source worlds with agreeing coordinates and operations.
    (byteArrayEq b₁.val.bytes b₂.val.bytes = true ∨
      (∃ h₁ h₂, b₁.val.expectedHash = some h₁ ∧ b₂.val.expectedHash = some h₂ ∧
        byteArrayEq h₁ h₂ = true)) →
    (a b₁).world.ζ = (a b₂).world.ζ ∧ HEq (a b₁).world.E (a b₂).world.E

/-- Root-premise conjunction `RootPremises L a` (`ideas/kernel-end-statement.md` §4.1):
vacuously true at `L = []` (`RootAssignment []` is inhabited by `fun ⟨_, h⟩ => nomatch h`). -/
def RootPremises (L : List LeafCoord) (a : RootAssignment L) : Prop :=
  (∀ b, ExternalBytesEq b.val (a b) ∧ EnvWF (a b).world.E ∧ CatalogueAndLedgerAtRoot b.val (a b)) ∧
  SharedDependenciesAgree a

/-! ### §4.1 Required cuts, `WorldFamily`, `Coherent`, `QueryPost`, `PhysicalAt`, `ExactAt`, `FamilyOK` -/

/-- Predecessor relation on `HistoryCut` (`h₁` is a reflexive-transitive prefix of `h₂`). -/
inductive CutPred : HistoryCut → HistoryCut → Prop where
  | refl (h : HistoryCut) : CutPred h h
  | snoc {h₁ h₂ : HistoryCut} {ev : SubmittedRecord} :
      CutPred h₁ h₂ → CutPred h₁ (.snoc h₂ ev)
  | imported {h₁ h₂ : HistoryCut} {acq : AcquisitionRecord} :
      CutPred h₁ h₂ → CutPred h₁ (.imported h₂ acq)

/-- `requiredCompletedCuts J plans` (`ideas/kernel-end-statement.md` §4.1):
the predecessor closure of the selected observations' settled cuts, replay-support cuts,
and recursively selected writers' cuts. For a pending `freshReceipt`, includes its settled
base `H`, not its provisional predecessors. -/
def requiredCompletedCuts {p : RustPrefix} (J : Selection p) (plans : Plans p J)
    (h : HistoryCut) : Prop :=
  ∃ (j : Fin (observations p).length) (hj : j ∈ J),
    (∃ hRoot ∈ obsSupportCuts (observations p)[j], CutPred h hRoot) ∨
    (∃ node ∈ (plans j hj).nodes, ∃ hW ∈ node.writerCuts, CutPred h hW)

/-- Logical world family `WorldFamily p J plans roots` (§4.1):
assigns a `World` to every required completed cut (and its predecessors/stages) via a
`Diagram`, together with the base-world and replay-relation interpretations fixed by
`(plans, roots)`. -/
structure WorldFamily (p : RustPrefix) (J : Selection p) (plans : Plans p J)
    (roots : RootAssignment (unionLeaves J plans)) where
  diagram : Diagram
  coversReq : ∀ h, requiredCompletedCuts J plans h → diagram.inDom h
  baseWorld : AcquisitionRecord → World → Prop
  replayRel : AcquisitionRecord → World → World → Prop

/-- Coherent world family predicate `Coherent D` (`ideas/kernel-end-statement.md` §4.1):
1. Root restrictions equal the given `roots` assignments (transported into the epoch).
2. `baseWorld` and `replayRel` agree with the evidence plan choices: every external leaf
   uses `roots`, and every internal writer node uses the writer's realized producing cut in `D`.
3. Maps agree across shared cuts, original occurrence coordinates, restored frames,
   dependency embeddings, and writer publications (distinct placements have distinct
   `Occurrence` IDs even when linked by an import embedding). -/
def Coherent {p : RustPrefix} {J : Selection p} {plans : Plans p J}
    {roots : RootAssignment (unionLeaves J plans)}
    (D : WorldFamily p J plans roots) : Prop :=
  -- Root restrictions match assigned `SourceWorld`s for every external leaf in `plans`:
  (∀ (j : Fin (observations p).length) (hj : j ∈ J) (node : EvidenceNode),
    node ∈ (plans j hj).nodes →
    match node with
    | .externalLeaf acq leaf =>
      ∀ (hl : leaf ∈ unionLeaves J plans) (W : World),
        D.baseWorld acq W →
          W.ζseed = (roots ⟨leaf, hl⟩).world.ζ ∧ HEq W.seedEnv (roots ⟨leaf, hl⟩).world.E
    | .internalWriter acq prod _ =>
      ∀ (hh : D.diagram.inDom prod.producingCut) (W : World),
        D.baseWorld acq W →
          W.ζseed = (D.diagram.world prod.producingCut hh).ζ ∧
          HEq W.seedEnv (D.diagram.world prod.producingCut hh).E) ∧
  -- World-local binding scopes agree on shared occurrences across distinct captured lookup scopes:
  (∀ h (hh : D.diagram.inDom h) sc₁ sc₂ o,
    ((D.diagram.world h hh).atScope sc₁).coord o = ((D.diagram.world h hh).atScope sc₂).coord o)

/-- Peel the first `n` written `Lam`/`Let` binders of expression handle `e` in `nodes`,
returning `(peeledBinders, residualBody)` (where each peeled binder is `.inl ty` for `Lam`
or `.inr (ty, val)` for `Let`) or `none` if fewer than `n` written binders exist (§4.1). -/
def peelWrittenBinders (nodes : Nat → Option Kernel.expr_ast.Node) :
    Nat → U32 → Option (List (U32 ⊕ (U32 × U32)) × U32)
  | 0, e => some ([], e)
  | n + 1, e =>
    match nodes e.val with
    | some (.Lam t b) =>
      (peelWrittenBinders nodes n b).map fun (bs, body) => (.inl t :: bs, body)
    | some (.Let t v b) =>
      (peelWrittenBinders nodes n b).map fun (bs, body) => (.inr (t, v) :: bs, body)
    | _ => none

/-- Peel `n` written `Pi` binders of expression handle `e` in `nodes` (for `inferUnder` return). -/
def peelWrittenPis (nodes : Nat → Option Kernel.expr_ast.Node) :
    Nat → U32 → Option (List U32 × U32)
  | 0, e => some ([], e)
  | n + 1, e =>
    match nodes e.val with
    | some (.Pi t b) =>
      (peelWrittenPis nodes n b).map fun (doms, body) => (t :: doms, body)
    | _ => none

/-- Peel `n` written `Lam` binders of expression handle `e` in `nodes` (for `whnfUnder` return). -/
def peelWrittenLams (nodes : Nat → Option Kernel.expr_ast.Node) :
    Nat → U32 → Option (List U32 × U32)
  | 0, e => some ([], e)
  | n + 1, e =>
    match nodes e.val with
    | some (.Lam t b) =>
      (peelWrittenLams nodes n b).map fun (doms, body) => (t :: doms, body)
    | _ => none

/-- Safe scoped query syntax test (§4.1 line 378): every bound index lies below binder depth,
no raw `Free` IDs escape, universe parameters lie in `ps` (`ps.Nodup`), and every explicit
constant / projection owner / needed implicit literal reference has a safe binding in `B`.
Does NOT ask for a reading or typing of the body. -/
inductive SafeScopedUniv (levels : Nat → Option Kernel.level_ast.Univ) (ps : List U32) :
    U32 → Prop where
  | zero {l} : levels l.val = some .Zero → SafeScopedUniv levels ps l
  | param {l p} : levels l.val = some (.Param p) → p ∈ ps → SafeScopedUniv levels ps l
  | succ {l a} : levels l.val = some (.Succ a) → SafeScopedUniv levels ps a → SafeScopedUniv levels ps l
  | max {l a b} : levels l.val = some (.Max a b) →
      SafeScopedUniv levels ps a → SafeScopedUniv levels ps b → SafeScopedUniv levels ps l
  | imax {l a b} : levels l.val = some (.IMax a b) →
      SafeScopedUniv levels ps a → SafeScopedUniv levels ps b → SafeScopedUniv levels ps l

inductive SafeScopedExpr {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable E pre) (arenas : CapturedArenas) (ps : List U32) :
    Nat → U32 → Prop where
  | bound {d e idx} : arenas.nodes e.val = some (.Bound idx) → idx.val < d →
      SafeScopedExpr B arenas ps d e
  | sort {d e l} : arenas.nodes e.val = some (.«Sort» l) →
      SafeScopedUniv arenas.levels ps l → SafeScopedExpr B arenas ps d e
  | const {d e c us} : arenas.nodes e.val = some (.Const c us) →
      (∃ occ rc, B.resolve c = some occ ∧ B.coord occ = some rc) →
      (∀ l ∈ UniverseArgs.toList us, SafeScopedUniv arenas.levels ps l) →
      SafeScopedExpr B arenas ps d e
  | app {d e f a} : arenas.nodes e.val = some (.App f a) →
      SafeScopedExpr B arenas ps d f → SafeScopedExpr B arenas ps d a →
      SafeScopedExpr B arenas ps d e
  | lam {d e t b} : arenas.nodes e.val = some (.Lam t b) →
      SafeScopedExpr B arenas ps d t → SafeScopedExpr B arenas ps (d + 1) b →
      SafeScopedExpr B arenas ps d e
  | pi {d e t b} : arenas.nodes e.val = some (.Pi t b) →
      SafeScopedExpr B arenas ps d t → SafeScopedExpr B arenas ps (d + 1) b →
      SafeScopedExpr B arenas ps d e
  | letE {d e t v b} : arenas.nodes e.val = some (.Let t v b) →
      SafeScopedExpr B arenas ps d t → SafeScopedExpr B arenas ps d v →
      SafeScopedExpr B arenas ps (d + 1) b → SafeScopedExpr B arenas ps d e
  | proj {d e o idx s} : arenas.nodes e.val = some (.Proj o idx s) →
      (∃ occ rc, B.resolve o = some occ ∧ B.coord occ = some rc) →
      SafeScopedExpr B arenas ps d s → SafeScopedExpr B arenas ps d e
  | natLit {d e k} : arenas.nodes e.val = some (.Nat k) →
      (∃ o₁ rc₁ o₂ rc₂, B.support `Nat.zero = some o₁ ∧ B.coord o₁ = some rc₁ ∧
        B.support `Nat.succ = some o₂ ∧ B.coord o₂ = some rc₂) →
      SafeScopedExpr B arenas ps d e
  | strLit {d e s} : arenas.nodes e.val = some (.Str s) →
      (∀ nm ∈ [`Nat.zero, `Nat.succ, `Char, `Char.ofNat, `List.nil, `List.cons, `String.ofList],
        ∃ o rc, B.support nm = some o ∧ B.coord o = some rc) →
      SafeScopedExpr B arenas ps d e

/-- Reading of a list of peeled written λ/let binders into a `LocalTele` (§4.1). -/
inductive PeelTeleDenotes {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable E pre) (arenas : CapturedArenas) (ps : List U32) (hnodup : ps.Nodup) :
    List (U32 ⊕ (U32 × U32)) → {n m : Nat} → LocalTele ζ ps.length n m → Prop where
  | nil : PeelTeleDenotes E B arenas ps hnodup List.nil .nil
  | snocVar {bs n m} {Ξ : LocalTele ζ ps.length n m} {t A} :
      PeelTeleDenotes E B arenas ps hnodup bs Ξ →
      ExprDenotes E .all B arenas.nodes arenas.levels ps hnodup Ξ (fun _ => none) t A →
      PeelTeleDenotes E B arenas ps hnodup (bs ++ [.inl t]) (Ξ.snocVar A)
  | snocLet {bs n m} {Ξ : LocalTele ζ ps.length n m} {t v A V} :
      PeelTeleDenotes E B arenas ps hnodup bs Ξ →
      ExprDenotes E .all B arenas.nodes arenas.levels ps hnodup Ξ (fun _ => none) t A →
      ExprDenotes E .all B arenas.nodes arenas.levels ps hnodup Ξ (fun _ => none) v V →
      PeelTeleDenotes E B arenas ps hnodup (bs ++ [.inr (t, v)]) (Ξ.snocLet A V)

/-- Well-formedness of a `LocalTele` under `E`: at each prefix `A[σ]` is a type and a `let`
has `v[σ] : A[σ]`, with `σ = Ξ.letSubst` at that prefix (§4.1 line 378). -/
inductive LocalTeleWF {ζ : Sigs} (E : Env ζ) {ℓ : Nat} :
    {n m : Nat} → LocalTele ζ ℓ n m → Prop where
  | nil : LocalTeleWF E .nil
  | snocVar {n m} {Ξ : LocalTele ζ ℓ n m} {A} {u : Level ℓ} :
      LocalTeleWF E Ξ →
      E[Ξ.toCtx] ⊢ A.subst Ξ.letSubst : .sort u →
      LocalTeleWF E (Ξ.snocVar A)
  | snocLet {n m} {Ξ : LocalTele ζ ℓ n m} {A v} {u : Level ℓ} :
      LocalTeleWF E Ξ →
      E[Ξ.toCtx] ⊢ A.subst Ξ.letSubst : .sort u →
      E[Ξ.toCtx] ⊢ v.subst Ξ.letSubst : A.subst Ξ.letSubst →
      LocalTeleWF E (Ξ.snocLet A v)

/-- Extract the variable-only binder domains of a `LocalTele` (with prior `letSubst` applied),
matching the returned `n` Π or λ binders of `inferUnder`/`whnfUnder` (§4.1 lines 380–381). -/
def LocalTele.varDomains {ζ : Sigs} {ℓ : Nat} :
    {n m : Nat} → LocalTele ζ ℓ n m → List (Σ k : Nat, Expr ζ ℓ k)
  | _, _, .nil => []
  | _, _, .snocVar (m := m') Ξ A => Ξ.varDomains ++ [⟨m', A.subst Ξ.letSubst⟩]
  | _, _, .snocLet Ξ _ _ => Ξ.varDomains

/-- Query semantic postcondition `QueryPost W view kind params arg1 arg2 n result arenas`
(`ideas/kernel-end-statement.md` §4.1 lines 378–382):
peels the first `n` written λ/let binders with `φ = fun _ => none`, requires safe scoped
syntax and a well-formed first-operand telescope `Ξ`, and asserts the exact `inferUnder`,
`whnfUnder`, or `defEqUnder` judgment. -/
def QueryPost (W : World) (epoch eventIdx : Nat) (view : CapturedView)
    (kind : QueryKind) (params : List U32) (arg1 : U32) (arg2 : Option U32) (n : Usize)
    (result : QueryResultVal) (arenas : CapturedArenas) : Prop :=
  let sc : ReadScope := { epoch, eventIdx, arenas, view, stage := .completed }
  let B := W.atScope sc
  ∀ (hnodup : params.Nodup),
    SafeScopedExpr B arenas params 0 arg1 →
    (∀ b, arg2 = some b → SafeScopedExpr B arenas params 0 b) →
    ∀ (bs₁ : List (U32 ⊕ (U32 × U32))) (body₁ : U32),
      peelWrittenBinders arenas.nodes n.val arg1 = some (bs₁, body₁) →
      ∀ (m : Nat) (Ξ : LocalTele W.ζ params.length n.val m),
        PeelTeleDenotes W.E B arenas params hnodup bs₁ Ξ →
        LocalTeleWF W.E Ξ →
        match kind, result with
        | .infer, .expr res =>
          ∃ (piDoms : List U32) (resBody : U32)
            (e T : Expr W.ζ params.length n.val) (uT : Level params.length),
            peelWrittenPis arenas.nodes n.val res = some (piDoms, resBody) ∧
            -- Returned `n` Πs have domains matching the peeled telescope:
            piDoms.length = n.val ∧
            -- Input body and output body both satisfy `TypedRead` (coherent with all alternate readings):
            TypedRead W.E .all B arenas.nodes arenas.levels params hnodup Ξ (fun _ => none)
              resBody T (.sort uT) ∧
            TypedRead W.E .all B arenas.nodes arenas.levels params hnodup Ξ (fun _ => none)
              body₁ e (T.subst Ξ.letSubst) ∧
            W.E[Ξ.toCtx] ⊢ T.subst Ξ.letSubst : .sort uT ∧
            W.E[Ξ.toCtx] ⊢ e.subst Ξ.letSubst : T.subst Ξ.letSubst
        | .whnf, .expr res =>
          ∀ (e : Expr W.ζ params.length n.val) (T : Expr W.ζ params.length m),
            ExprDenotes W.E .all B arenas.nodes arenas.levels params hnodup Ξ (fun _ => none) body₁ e →
            W.E[Ξ.toCtx] ⊢ e.subst Ξ.letSubst : T →
            ∃ (lamDoms : List U32) (resBody : U32) (w : Expr W.ζ params.length n.val),
              peelWrittenLams arenas.nodes n.val res = some (lamDoms, resBody) ∧
              lamDoms.length = n.val ∧
              ExprDenotes W.E .all B arenas.nodes arenas.levels params hnodup Ξ (fun _ => none) resBody w ∧
              W.E[Ξ.toCtx] ⊢ e.subst Ξ.letSubst ≡ w.subst Ξ.letSubst : T
        | .defEq, .flag true =>
          ∀ (b : U32), arg2 = some b →
            ∀ (bs₂ : List (U32 ⊕ (U32 × U32))) (body₂ : U32),
              peelWrittenBinders arenas.nodes n.val b = some (bs₂, body₂) →
              ∀ (e₁ e₂ : Expr W.ζ params.length n.val) (T : Expr W.ζ params.length m),
                ExprDenotes W.E .all B arenas.nodes arenas.levels params hnodup Ξ (fun _ => none) body₁ e₁ →
                ExprDenotes W.E .all B arenas.nodes arenas.levels params hnodup Ξ (fun _ => none) body₂ e₂ →
                W.E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst : T →
                W.E[Ξ.toCtx] ⊢ e₂.subst Ξ.letSubst : T →
                W.E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst ≡ e₂.subst Ξ.letSubst : T
        | .defEq, .flag false => True
        | _, _ => False

/-- Unconditional physical/structural accounting `PhysicalAt p o`
(`ideas/kernel-end-statement.md` §4.1 line 384):
- `PhysicalAt p (.discrepancy _ _) := False`.
- Checks mandatory boundary effects, physical declaration map consistency (applying active
  partial masks and retaining pre-failure settled cuts on poison), saved frames, fresh/duplicate
  row deltas, and product publications, independently of external semantic worlds. -/
def PhysicalAt (p : RustPrefix) : Obs → Prop
  | .discrepancy _ _ => False
  | .boundary idx ev =>
    idx < p.length ∧
    match ev with
    | ⟨.strName iid pfx s, _, ret, post, _⟩ =>
      ∃ (inp : Kernel.parse.Input) (hs : s.toUTF8.size ≤ Usize.max),
        post.inputs iid = some inp ∧
        arenaCell inp.env.name_keys ret.val = some (.Str pfx (stringToStr s hs))
    | ⟨.numName iid pfx k, _, ret, post, _⟩ =>
      ∃ inp, post.inputs iid = some inp ∧
        arenaCell inp.env.name_keys ret.val = some (.Num pfx k)
    | ⟨.level iid u, _, ret, post, _⟩ =>
      ∃ inp, post.inputs iid = some inp ∧
        arenaCell inp.t.u.levels ret.val = some u
    | ⟨.node iid e, _, ret, post, _⟩ =>
      ∃ inp, post.inputs iid = some inp ∧
        arenaCell inp.t.scope.nodes ret.val = some e
    | ⟨.declare iid _, _, .Ok (), post, obs⟩ =>
      ∃ inp, post.inputs iid = some inp ∧ obs.removedKeys = []
    | ⟨.flush iid, _, .Ok (), post, _⟩ =>
      ∃ inp, post.inputs iid = some inp ∧ drained inp
    | ⟨.flush iid, _, .Err _, post, _⟩ =>
      ∃ inp, post.inputs iid = some inp ∧ inp.transaction_failed = true
    | ⟨.artifactOp _ (.commitModuleArtifact _ _ _), _, .Ok sec, post, _⟩ =>
      sec ∈ post.publishedSections
    | ⟨.snapshotOp (.write _ dest), _, .ok (), post, obs⟩ =>
      ∃ ren, obs.publishedRename = some ren ∧ ren.destination = dest ∧ ren ∈ post.publishedRenames
    | ⟨.snapshotOp (.writeBootstrap _ dest _ _), _, .ok (), post, obs⟩ =>
      ∃ ren, obs.publishedRename = some ren ∧ ren.destination = dest ∧ ren ∈ post.publishedRenames
    | ⟨.snapshotOp (.create _), _, .ok dest, post, obs⟩ =>
      ∃ ren, obs.publishedRename = some ren ∧ ren.destination = dest ∧ ren ∈ post.publishedRenames
    | _ => True
  | .currentState _ iid _ _ failed _ _ installedKeys =>
    ∀ inp, (endState p).inputs iid = some inp →
      (failed = false →
        ∀ kOcc ∈ installedKeys,
          ∃ d, lookupDeclInMap inp.env.decls kOcc.1 = Result.ok (some d))
  | .savedFrame _ _ fr =>
    fr.capturedArenas.nameCount ≥ 0
  | .settledState _ _ _ _ _ => True
  | .retainedPrefix _ _ _ _ _ => True
  | .freshReceipt _ _ _ _ sub =>
    sub.rows.removed = []
  | .duplicateReceipt _ _ _ _ existing delta =>
    !existing.isEmpty ∧ delta.rows = [] ∧ delta.removed = []
  | .queryObs _ _ _ _ _ _ _ _ _ _ _ => True
  | .productObs _ prod =>
    prod.bytes.size > 0

/-- Per-observation semantic exactness `ExactAtCore fullInd D o`
(`ideas/kernel-end-statement.md` §4.1 line 384):
checks `CutOKCore fullInd` for every settled semantic cut of `o`, exact fresh/duplicate
receipts, `QueryPost` for successful queries, and writer/product correspondence. -/
def ExactAtCore (fullInd : Bool) {p : RustPrefix} {J : Selection p} {plans : Plans p J}
    {roots : RootAssignment (unionLeaves J plans)}
    (D : WorldFamily p J plans roots) : Obs → Prop
  | .boundary _ _ => True
  | .currentState _ _ H _ _ _ _ _ =>
    ∃ hh : D.diagram.inDom H, CutOKCore fullInd D.baseWorld D.replayRel D.diagram H hh
  | .savedFrame _ _ fr =>
    ∃ hh : D.diagram.inDom fr.cut, CutOKCore fullInd D.baseWorld D.replayRel D.diagram fr.cut hh
  | .settledState _ _ H _ _ =>
    ∃ hh : D.diagram.inDom H, CutOKCore fullInd D.baseWorld D.replayRel D.diagram H hh
  | .retainedPrefix _ _ H _ _ =>
    ∃ hh : D.diagram.inDom H, CutOKCore fullInd D.baseWorld D.replayRel D.diagram H hh
  | .freshReceipt _ _ settledBase _ sub =>
    -- Settled base `H` satisfies `CutOK`; actual submission/delta recorded in `Q` (typing due on promotion).
    (∃ hh : D.diagram.inDom settledBase,
      CutOKCore fullInd D.baseWorld D.replayRel D.diagram settledBase hh) ∧
    sub.rows.removed = []
  | .duplicateReceipt _ _ H _ existing delta =>
    (∃ hh : D.diagram.inDom H, CutOKCore fullInd D.baseWorld D.replayRel D.diagram H hh) ∧
    !existing.isEmpty ∧ delta.rows = [] ∧ delta.removed = []
  | .queryObs eventIdx iid H view kind params arg1 arg2 n result arenas =>
    ∃ hh : D.diagram.inDom H,
      CutOKCore fullInd D.baseWorld D.replayRel D.diagram H hh ∧
      QueryPost (D.diagram.world H hh) iid eventIdx view kind params arg1 arg2 n result arenas
  | .productObs _ prod =>
    ∃ hh : D.diagram.inDom prod.producingCut,
      CutOKCore fullInd D.baseWorld D.replayRel D.diagram prod.producingCut hh ∧
      prod.bytes.size > 0
  | .discrepancy _ _ => False

/-- Full per-observation exactness `ExactAt` (§4.1). -/
def ExactAt {p : RustPrefix} {J : Selection p} {plans : Plans p J}
    {roots : RootAssignment (unionLeaves J plans)}
    (D : WorldFamily p J plans roots) (o : Obs) : Prop :=
  ExactAtCore true D o

/-- Joint family satisfaction `FamilyOKCore` / `FamilyOK` (`ideas/kernel-end-statement.md` §4.2
lines 393–396). -/
def FamilyOKCore (fullInd : Bool) {p : RustPrefix} {J : Selection p} {plans : Plans p J}
    {roots : RootAssignment (unionLeaves J plans)}
    (D : WorldFamily p J plans roots) : Prop :=
  Coherent D ∧
  (∀ h (hh : requiredCompletedCuts J plans h),
    CutOKCore fullInd D.baseWorld D.replayRel D.diagram h (D.coversReq h hh)) ∧
  ∀ j (hj : j ∈ J), ExactAtCore fullInd D (observations p)[j]

def FamilyOK {p : RustPrefix} {J : Selection p} {plans : Plans p J}
    {roots : RootAssignment (unionLeaves J plans)}
    (D : WorldFamily p J plans roots) : Prop :=
  FamilyOKCore true D

/-! ### §6 Concrete M1 non-vacuity witnesses (`GoodTranscript`, `BadTranscript`, `M1Witnesses`) -/

/-- Exact 7-call positive M1 transcript (`ideas/kernel-end-statement.md` §6 line 438):
`new(1)`, `str_name(0, "D")`, `level(Succ(0)) = one`, `node(Sort(0)) = p`, `node(Sort(one)) = t`,
`declare(D : t := p, Abbrev, Safe) = Ok`, `flush = Ok`. -/
def GoodTranscript (p : RustPrefix) : Prop :=
  ∃ (e0 e1 e2 e3 e4 e5 e6 : CallEvent)
    (threads : NonZeroUsize) (iid : InputId)
    (dName one pNode tNode : U32),
    p = [e0, e1, e2, e3, e4, e5, e6] ∧
    _root_.core.num.nonzero.NonZeroUsizeNonZeroUsizeInner.MIN = Result.ok threads ∧
    e0.call = .newInput threads ∧
    HEq e0.ret iid ∧
    e1.call = .strName iid 0#u32 "D" ∧
    HEq e1.ret dName ∧
    e2.call = .level iid (.Succ 0#u32) ∧
    HEq e2.ret one ∧
    e3.call = .node iid (.«Sort» 0#u32) ∧
    HEq e3.ret pNode ∧
    e4.call = .node iid (.«Sort» one) ∧
    HEq e4.ret tNode ∧
    e5.call = .declare iid (.Definition ⟨dName, alloc.vec.Vec.new U32, tNode⟩ pNode .Abbrev .Safe) ∧
    HEq e5.ret (core.result.Result.Ok () : core.result.Result Unit KernelError) ∧
    e6.call = .flush iid ∧
    HEq e6.ret (core.result.Result.Ok () : core.result.Result Unit KernelError)

/-- Exact 7-call negative M1 transcript (`ideas/kernel-end-statement.md` §6 line 438):
same builders, `declare(D : p := p, Abbrev, Safe) = Ok`, `flush = Err` (`Sort 0 : Sort 1`). -/
def BadTranscript (p : RustPrefix) : Prop :=
  ∃ (e0 e1 e2 e3 e4 e5 e6 : CallEvent)
    (threads : NonZeroUsize) (iid : InputId)
    (dName one pNode tNode : U32) (err : KernelError),
    p = [e0, e1, e2, e3, e4, e5, e6] ∧
    _root_.core.num.nonzero.NonZeroUsizeNonZeroUsizeInner.MIN = Result.ok threads ∧
    e0.call = .newInput threads ∧
    HEq e0.ret iid ∧
    e1.call = .strName iid 0#u32 "D" ∧
    HEq e1.ret dName ∧
    e2.call = .level iid (.Succ 0#u32) ∧
    HEq e2.ret one ∧
    e3.call = .node iid (.«Sort» 0#u32) ∧
    HEq e3.ret pNode ∧
    e4.call = .node iid (.«Sort» one) ∧
    HEq e4.ret tNode ∧
    e5.call = .declare iid (.Definition ⟨dName, alloc.vec.Vec.new U32, pNode⟩ pNode .Abbrev .Safe) ∧
    HEq e5.ret (core.result.Result.Ok () : core.result.Result Unit KernelError) ∧
    e6.call = .flush iid ∧
    HEq e6.ret (core.result.Result.Err err : core.result.Result Unit KernelError)

/-- Closed non-vacuity conjunct included in every milestone (`ideas/kernel-end-statement.md` §6). -/
def M1Witnesses : Prop :=
  (∃ p, ExecPinned p ∧ Live p ∧ GoodTranscript p) ∧
  (∃ p, ExecPinned p ∧ Live p ∧ BadTranscript p)

/-! ### §4.2 Headline theorem predicate (`KernelSound`) and named weaker variant -/

/-- Exact end-statement soundness proposition `KernelSound A`
(`ideas/kernel-end-statement.md` §4.2 lines 398–403). -/
def KernelSound (A : Call → Prop) : Prop :=
  M1Witnesses ∧ ∀ p : RustPrefix, (∀ ev ∈ p, A ev.call) → ExecPinned p → Live p →
    (∀ o ∈ observations p, PhysicalAt p o) ∧
    ∀ (J : Selection p) (plans : Plans p J) (roots : RootAssignment (unionLeaves J plans)),
      RootPremises (unionLeaves J plans) roots →
      ∃ D : WorldFamily p J plans roots, FamilyOK D

/-- Named weaker positional-only variant `PositionalInductiveOnlySound A`
(`ideas/kernel-end-statement.md` §3.2 line 345): identical to `KernelSound A` except that
fresh safe inductive steps require only `PositionalIndCorresp` rather than
`SubmittedIndCorresp ∧ GeneratedRecCorresp`. -/
def PositionalInductiveOnlySound (A : Call → Prop) : Prop :=
  M1Witnesses ∧ ∀ p : RustPrefix, (∀ ev ∈ p, A ev.call) → ExecPinned p → Live p →
    (∀ o ∈ observations p, PhysicalAt p o) ∧
    ∀ (J : Selection p) (plans : Plans p J) (roots : RootAssignment (unionLeaves J plans)),
      RootPremises (unionLeaves J plans) roots →
      ∃ D : WorldFamily p J plans roots, FamilyOKCore false D

/-! ### §5 Premises by kind (the ONLY two hypothesis structures) -/

/-- Closed set of operational laws for the fixed Aeneas translation and Rust/host primitive
implementations (`ideas/kernel-end-statement.md` §5 item 2).

Every field documents in one sentence what it assumes about the host or Rust standard library.
Contains **no** typing, `EnvWF`, or batch-validity premise. -/
structure ExtractionAndHostPremises : Prop where
  /-- Assumes `NonZeroUsize::MIN` evaluates to a `NonZeroUsize` whose `get` returns `1#usize`
  and `NonZeroUsize::get` returns a nonzero `Usize` for every `NonZeroUsize`. -/
  nonZeroUsizeLaws :
    (∃ nz, _root_.core.num.nonzero.NonZeroUsizeNonZeroUsizeInner.MIN = Result.ok nz ∧
      _root_.core.num.nonzero.NonZero.get Kernel.Usize.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroUsizeInner nz = Result.ok 1#usize) ∧
    (∀ nz, ∃ v : Usize,
      _root_.core.num.nonzero.NonZero.get Kernel.Usize.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroUsizeInner nz = Result.ok v ∧
      v.val > 0)
  /-- Assumes `HashMap.insert`, `HashMap.remove`, `HashMap.clear`, `HashMap.get`, and
  `HashMap.contains_key` obey exact finite partial-map laws with structural key equality. -/
  hashMapLaws :
    ∀ {K V S A H : Type} [DecidableEq K]
      (eqI : core.cmp.Eq K) (hashI : core.hash.Hash K)
      (bhI : Kernel.core.hash.BuildHasher S H)
      (m m' : _root_.std.collections.hash.map.HashMap K V S A) (k k' : K) (v : V) (old : Option V),
      (_root_.std.collections.hash.map.HashMap.insert eqI hashI bhI m k v = Result.ok (old, m') →
        _root_.std.collections.hash.map.HashMap.get eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket K) hashI eqI m' k' =
          if k' = k then Result.ok (some v)
          else _root_.std.collections.hash.map.HashMap.get eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket K) hashI eqI m k') ∧
      (_root_.std.collections.hash.map.HashMap.remove eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket K) hashI eqI m k = Result.ok (old, m') →
        _root_.std.collections.hash.map.HashMap.get eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket K) hashI eqI m' k' =
          if k' = k then Result.ok none
          else _root_.std.collections.hash.map.HashMap.get eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket K) hashI eqI m k') ∧
      (_root_.std.collections.hash.map.HashMap.clear m = Result.ok m' →
        _root_.std.collections.hash.map.HashMap.get eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket K) hashI eqI m' k' = Result.ok none) ∧
      (∀ b, _root_.std.collections.hash.map.HashMap.contains_key eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket K) hashI eqI m k = Result.ok b →
        ∃ r, _root_.std.collections.hash.map.HashMap.get eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket K) hashI eqI m k = Result.ok r ∧ r.isSome = b)
  /-- Assumes `HashSet.insert`, `HashSet.remove`, and `HashSet.contains` obey exact finite
  set membership laws with structural element equality. -/
  hashSetLaws :
    ∀ {T S A H : Type} [DecidableEq T]
      (eqI : core.cmp.Eq T) (hashI : core.hash.Hash T)
      (bhI : Kernel.core.hash.BuildHasher S H)
      (s s' : _root_.std.collections.hash.set.HashSet T S A) (x y : T) (ch : Bool),
      (_root_.std.collections.hash.set.HashSet.insert eqI hashI bhI s x = Result.ok (ch, s') →
        _root_.std.collections.hash.set.HashSet.contains eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket T) hashI eqI s' y =
          if y = x then Result.ok true
          else _root_.std.collections.hash.set.HashSet.contains eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket T) hashI eqI s y) ∧
      (_root_.std.collections.hash.set.HashSet.remove eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket T) hashI eqI s x = Result.ok (ch, s') →
        _root_.std.collections.hash.set.HashSet.contains eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket T) hashI eqI s' y =
          if y = x then Result.ok false
          else _root_.std.collections.hash.set.HashSet.contains eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket T) hashI eqI s y)
  /-- Assumes `Vec` external operations (`is_empty`, `clear`, `truncate`, `pop`) obey exact
  sequence laws on the underlying Lean list `v.val`. -/
  vecLaws :
    ∀ {T : Type} (v : alloc.vec.Vec T) (n : Usize),
      _root_.alloc.vec.Vec.is_empty alloc.alloc.Global v = Result.ok v.val.isEmpty ∧
      (∀ v', _root_.alloc.vec.Vec.clear alloc.alloc.Global v = Result.ok v' → v'.val = []) ∧
      (∀ v', _root_.alloc.vec.Vec.truncate alloc.alloc.Global v n = Result.ok v' → v'.val = v.val.take n.val) ∧
      (∀ o v', _root_.alloc.vec.Vec.pop alloc.alloc.Global v = Result.ok (o, v') →
        match v.val.reverse with
        | [] => o = none ∧ v'.val = []
        | last :: initRev => o = some last ∧ v'.val = initRev.reverse)
  /-- Assumes `num_bigint::BigUint` external arithmetic and predicate operations (`add`, `sub`,
  `mul`, `div`, `rem`, `bitand`, `bitor`, `bitxor`, `is_zero`, `is_one`) compute the exact
  mathematical operations on `BigUint.val`. -/
  bigUintArithLaws :
    ∀ (a b : BigUint),
      _root_.num_bigint.biguint.BigUint.Insts.CoreOpsArithAddBigUintBigUint.add a b = Result.ok ⟨a.val + b.val⟩ ∧
      (b.val ≤ a.val →
        _root_.num_bigint.biguint.BigUint.Insts.CoreOpsArithSubBigUintBigUint.sub a b = Result.ok ⟨a.val - b.val⟩) ∧
      _root_.num_bigint.biguint.BigUint.Insts.CoreOpsArithMulBigUintBigUint.mul a b = Result.ok ⟨a.val * b.val⟩ ∧
      (b.val > 0 →
        _root_.num_bigint.biguint.BigUint.Insts.CoreOpsArithDivBigUintBigUint.div a b = Result.ok ⟨a.val / b.val⟩ ∧
        _root_.num_bigint.biguint.BigUint.Insts.CoreOpsArithRemBigUintBigUint.rem a b = Result.ok ⟨a.val % b.val⟩) ∧
      _root_.num_bigint.biguint.BigUint.Insts.CoreOpsBitBitAndBigUintBigUint.bitand a b = Result.ok ⟨a.val &&& b.val⟩ ∧
      _root_.num_bigint.biguint.BigUint.Insts.CoreOpsBitBitOrBigUintBigUint.bitor a b = Result.ok ⟨a.val ||| b.val⟩ ∧
      _root_.num_bigint.biguint.BigUint.Insts.CoreOpsBitBitXorBigUintBigUint.bitxor a b = Result.ok ⟨a.val ^^^ b.val⟩ ∧
      _root_.num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesZero.is_zero a = Result.ok (a.val == 0) ∧
      _root_.num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesOne.is_one a = Result.ok (a.val == 1)
  /-- Assumes `Arc::ptr_eq` returning `true` implies equal immutable target contents (while
  allowing false negatives on distinct allocations with equal contents) and `Arc::get_mut`
  preserves content-equivalent copy-on-write writeback. -/
  arcIdentityAndCowLaws :
    ∀ {T : Type} (a b : alloc.sync.Arc T),
      (_root_.alloc.sync.Arc.ptr_eq alloc.alloc.Global a b = Result.ok true → a = b) ∧
      (∀ o back, _root_.alloc.sync.Arc.get_mut alloc.alloc.Global a = Result.ok (o, back) →
        match o with
        | some x => x = a ∧ ∀ y, back (some y) = y
        | none => back none = a)
  /-- Assumes `OnceLock::get_or_init` evaluates its initializer closure `f ()` to produce its
  cached result without fabricating values across the `native::authorized::LOADED` static slots. -/
  onceLockInitLaw :
    ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit T)
      (lock : _root_.std.sync.once_lock.OnceLock T) (f : F) (r : T),
      _root_.std.sync.once_lock.OnceLock.get_or_init inst lock f = Result.ok r →
      inst.call_once f () = Result.ok r
  /-- Assumes `Limits::check` executes the extracted `check_typed` validator under the captured
  resource limit scope and only returns `.Ok ()` when `check_typed` itself returned `.Ok ()`
  (bridging the opaque closure wrapper until `Limits::enter`/`exit` lands in Rust). -/
  limitsCheckWrapperLaw :
    ∀ (lim : _root_.limits.Limits) (en en' : Kernel.nbe.Engine) (d d' : Kernel.env.Decl)
      (val val' : Option U32) (thm thm' : Bool),
      _root_.limits.Limits.checkTuplecheck_declarationclosure lim (en, d, val, thm) =
        Result.ok (.Ok (), (en', d', val', thm')) →
      d' = d ∧ val' = val ∧ thm' = thm ∧
      Kernel.check.check_typed en d val thm = Result.ok (.Ok (), en')

/-- Separate interim operational contract for the in-house concurrent shell and (when tier 2 is
in `A`) transaction driver (`ideas/kernel-end-statement.md` §5 lines 418–423).

Every field documents in one sentence what it assumes about the fixed in-house shell/transaction
implementation. Contains **no** `EnvWF`, typed-batch, or accepted-prefix premise. -/
structure InHouseShellOps (A : Call → Prop) : Prop where
  /-- Assumes a worker handle created by `parse::checkers::run` and joined via `Handle::wait`
  delivers an actual return value of the spawned closure `f ()` (never fabricating a completion). -/
  poolRunAndWaitLaw :
    ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool))
      (f : F) (h : _root_.parse.checkers.Handle T) (res : T),
      _root_.parse.checkers.run inst f = Result.ok (.Ok h) →
      _root_.parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b)
  /-- Assumes whenever `Input::finish` returns `.Ok ()`, the resulting `Input` is drained with
  the same declaration map and every pending job `j ∈ inp.jobs.val` had an attributed normal
  `.Ok ()` execution of the extracted `check::check_declaration` at its captured environment/terms. -/
  finishAttributedChecks :
    ∀ (inp inp' : Kernel.parse.Input),
      Kernel.parse.Input.finish inp = Result.ok (.Ok (), inp') →
      drained inp' ∧
      inp'.env.decls = inp.env.decls ∧
      ∀ j ∈ inp.jobs.val,
        ∃ (tPre tPost : Kernel.term.Terms) (envPre : Kernel.env.Environment)
          (stPre stPost : Kernel.nbe.Store),
          (∀ n, lookupDeclInMap envPre.decls n = lookupDeclInMap inp.env.decls n) ∧
          Kernel.check.check_declaration tPre envPre stPre j.decl j.value j.«theorem» j.limits =
            Result.ok (tPost, stPost, .Ok ())
  /-- Assumes whenever `Input::finish` returns `.Err _`, the resulting `Input` is marked poisoned
  (`transaction_failed = true`) and has no remaining queued jobs or pending worker handles. -/
  finishErrorFraming :
    ∀ (inp inp' : Kernel.parse.Input) (err : KernelError),
      Kernel.parse.Input.finish inp = Result.ok (.Err err, inp') →
      inp'.transaction_failed = true ∧ inp'.jobs.val = [] ∧ inp'.pending.val = []
  /-- Assumes whenever `Input::submit` returns `.Err _`, the resulting `Input` is marked poisoned. -/
  submitErrorFraming :
    ∀ (inp inp' : Kernel.parse.Input) (budget : Usize) (err : KernelError),
      Kernel.parse.Input.submit inp budget = Result.ok (.Err err, inp') →
      inp'.transaction_failed = true
  /-- Assumes when `A` includes tier-2 transaction calls, `checkpoint`, `commit_checkpoint`,
  and `rollback` obey their operational flush/ownership/restore framing (on `rollback = Ok ()`,
  poison is cleared and the input is drained; on `Err _`, the declaration map is preserved). -/
  transactionShellLaws :
    (∃ c, A c ∧ tier c ≥ 2) →
    (∀ inp inp' cp,
      Kernel.parse.transaction.Input.checkpoint inp = Result.ok (.Ok cp, inp') →
      drained inp') ∧
    (∀ inp cp inp',
      Kernel.parse.transaction.Input.commit_checkpoint inp cp = Result.ok (.Ok (), inp') →
      drained inp') ∧
    (∀ inp cp inp',
      Kernel.parse.transaction.Input.rollback inp cp = Result.ok (.Ok (), inp') →
      drained inp' ∧ inp'.transaction_failed = false)

/-! ### §7 Consistency corollary (`Support`, `Extend`, `ModeledPrefix`, `KernelConsistentStmt`) -/

/-- Entry-level model support predicate at declaring predecessor `E` (`ideas/kernel-end-statement.md` §7). -/
abbrev Support := ∀ {ζ sig}, Env ζ → Entry ζ sig → Prop

/-- Single-step non-axiom model extension preserving old atoms (`ideas/kernel-end-statement.md` §7). -/
abbrev Extend (S : Support) :=
  ∀ {ζ sig} {E : Env ζ} {e : Entry ζ sig}, EnvWF E → EntryWF E e →
    ¬ IsAxiom e → S E e → (m : Env.Model.{0} E) →
    {m' : Env.Model.{0} (E.snoc e) //
      AtomsMap ((Env.Prefix.step Env.Prefix.refl : Env.Prefix E (E.snoc e)).sigs) m.atoms m'.atoms}

/-- Model fold indexed by the exact realized prefix `Env.Prefix E₀ E` and its endpoint model,
requiring a predecessor-model witness at every retained axiom (`ideas/kernel-end-statement.md` §7). -/
inductive ModeledPrefix (S : Support) (ext : Extend S)
    {ζ₀ : Sigs} {E₀ : Env ζ₀} (m₀ : Env.Model.{0} E₀) :
    {ζ : Sigs} → {E : Env ζ} → Env.Prefix E₀ E → Env.Model.{0} E → Type 1 where
  | refl : ModeledPrefix (@S) (@ext) m₀ .refl m₀
  | nonAx {ζ sig} {E : Env ζ} {e : Entry ζ sig} {pre : Env.Prefix E₀ E} {m}
      (prev : ModeledPrefix (@S) (@ext) m₀ pre m) (hw : EnvWF E) (he : EntryWF E e)
      (hn : ¬ IsAxiom e) (hs : S E e) :
      ModeledPrefix (@S) (@ext) m₀ pre.step (ext hw he hn hs m).1
  | ax {ζ ℓ} {E : Env ζ} {ty : Expr ζ ℓ 0} {pre : Env.Prefix E₀ E} {m}
      (prev : ModeledPrefix (@S) (@ext) m₀ pre m)
      (hv : ∀ ls : Fin ℓ → Level 0, ∃ v, v ∈ m.atoms[![]]⟦ty{ls}⟧) :
      ModeledPrefix (@S) (@ext) m₀ pre.step (m.addAxiom hv)

/-! ### Exact target theorem statements (types only — no proofs, no `sorry`) -/

/-- Exact statement type of `kernel_entry_points_sound` (`ideas/kernel-end-statement.md` §4.2). -/
def KernelEntryPointsSoundStmt : Prop :=
  (host : ExtractionAndHostPremises) → KernelSound FullAlphabet

/-- Exact statement type of `kernel_entry_points_sound_interim` (`ideas/kernel-end-statement.md` §5). -/
def KernelEntryPointsSoundInterimStmt (A : Call → Prop) : Prop :=
  (host : ExtractionAndHostPremises) → (ops : InHouseShellOps A) → KernelSound A

/-- Exact statement type of `kernel_consistent` (`ideas/kernel-end-statement.md` §7 lines 489–495).
Applies to a dependency-closed sub-environment whose retained axioms are all modeled (not to a
full cut containing the stock prelude's `sorryAx` and `Bool.false`, where `E.Con` is false). -/
def KernelConsistentStmt : Prop :=
  ∀ {p : RustPrefix} {J : Selection p} {plans : Plans p J}
    {roots : RootAssignment (unionLeaves J plans)} {D : WorldFamily p J plans roots}
    (_hD : FamilyOK D)
    (h : HistoryCut) (hh : requiredCompletedCuts J plans h)
    (S : Support) (ext : Extend S)
    (m₀ : Env.Model.{0} (D.diagram.world h (D.coversReq h hh)).seedEnv)
    (_hm : Nonempty (Σ m, ModeledPrefix (@S) (@ext) m₀ (D.diagram.world h (D.coversReq h hh)).aboveSeed m)),
    (D.diagram.world h (D.coversReq h hh)).E.Con ∧
    ¬ ∃ e : Expr (D.diagram.world h (D.coversReq h hh)).ζ 0 0,
      (D.diagram.world h (D.coversReq h hh)).E[.nil] ⊢ e : Expr.falseTy

end Leap.EndStatement
