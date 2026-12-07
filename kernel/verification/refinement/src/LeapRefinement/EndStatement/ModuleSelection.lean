module

public import LeapRefinement.EndStatement.ModuleExact

/-!
# Evidence plans and root sources

`ideas/kernel-soundness/module-interface.md`, "Evidence plans, external sources and replay" and "Source and overlap
equations": the finite plan of an acquisition (`SectionPlan`), its leaves, the assignment of a source to each leaf,
and what a leaf source satisfies at each of its prefixes (`LeafPrefixesOK`) and at its completed world
(`CatalogueAndLedgerAtRoot`).

The acquisitions an observation needs (`AcquisitionSupporting`) and those a product's slice needs (`NeedsAt`) are
parameters here; the module family names them.
-/

set_option autoImplicit false

@[expose] public section

namespace Leap.EndStatement

open CategoryTheory Metalean Metalean.Checker.Value Leap.SessionTheory Leap.ModuleTheory
open ModuleWire

/-- A finite evidence plan of an acquisition: an outside root when no earlier product is eligible, or an eligible
earlier product with a plan for every acquisition its slice needs. -/
inductive SectionPlan {LaterOp : Type → Type} {p : EndPrefix LaterOp} (NeedsAt : Product p → List (Acq p)) :
    Acq p → Type where
  | external (a : Acq p) (h : ∀ w : Product p, ¬ Eligible w a) : SectionPlan NeedsAt a
  | writer (a : Acq p) (w : Product p) (h : Eligible w a) (child : ∀ a' ∈ NeedsAt w, SectionPlan NeedsAt a') :
      SectionPlan NeedsAt a

/-- The outside roots of a plan. -/
def SectionPlan.leaves {LaterOp : Type → Type} {p : EndPrefix LaterOp} {NeedsAt : Product p → List (Acq p)} :
    {a : Acq p} → SectionPlan NeedsAt a → List (Acq p)
  | _, .external a _ => [a]
  | _, .writer _ w _ child => (NeedsAt w).attach.flatMap fun ⟨a', h⟩ => (child a' h).leaves

/-- A plan for every acquisition in `support`. -/
def EvidencePlan {LaterOp : Type → Type} {p : EndPrefix LaterOp} (NeedsAt : Product p → List (Acq p))
    (support : List (Acq p)) : Type :=
  ∀ a ∈ support, SectionPlan NeedsAt a

/-- The outside roots of an evidence plan. -/
def unionLeaves {LaterOp : Type → Type} {p : EndPrefix LaterOp} {NeedsAt : Product p → List (Acq p)}
    {support : List (Acq p)} (plans : EvidencePlan NeedsAt support) : List (Acq p) :=
  support.attach.flatMap fun ⟨a, h⟩ => (plans a h).leaves

/-- A source for every outside root. -/
def RootAssignment {LaterOp : Type → Type} {p : EndPrefix LaterOp} (L : List (Acq p)) : Type :=
  (a : { x : Acq p // x ∈ L }) → SectionSource

/-- The virtual local items of a leaf source: one replay block per local block, whose rows are the block's
addresses in order, each at its source placement with its row in the source's cells. -/
def LeafItems (S : SectionSource) : Prop :=
  S.localItems.length = S.localBlocks.length ∧
  ∀ (j : Nat) (x : ModuleItem Nat), S.localItems[j]? = some x → ∃ b addrs, x = .replay b ∧
    S.localBlocks[j]? = some addrs ∧ b.rows.map (·.address) = addrs ∧
    ∀ r ∈ b.rows, S.sourcePlacement r.address = some r.atReceiver ∧ r.cells = S.cells ∧
      ∃ sr, S.atRow r.address = some sr ∧ sr.occ = r.atReceiver ∧ sr.row = r.installed

/-- `LedgerEq` at a source prefix (amended 2026-12-07): every safe axiom of the prefix's cut has an axiom role at its
occurrence, and every axiom head of the prefix world has a safe axiom of the cut. The type of each axiom is the one
its own step reads (`StepConstAt`), and for a dependency axiom the one its anchor carries. -/
def PrefixLedgerEq (C : CaptureData Nat) (h : ModuleCut Nat) (W : TWorld) : Prop :=
  (∀ a ∈ h.safeAxioms C, ∃ η : Head W.ζ (.const .axiom a.row.params.length),
    W.coord a.occ = some (.const .axiom a.row.params.length η)) ∧
  ∀ (nl : Nat) (η : Head W.ζ (.const .axiom nl)),
    ∃ a ∈ h.safeAxioms C, a.row.params.length = nl ∧ W.coord a.occ = some (.const .axiom nl η)

/-- `LeafPrefixesOK` (L1, L2): the leaf's virtual items are its rows, and at every prefix its cut has unique
quotients, a well-formed world, an exact catalogue, coupled rows and its ledger; every local item is a certified
step between consecutive prefix worlds, with the prefix family's arrow and roles. -/
structure LeafPrefixesOK (fullInd : Bool) (C : CaptureData Nat) (S : SectionSource) : Prop where
  items : LeafItems S
  quotUnique : ∀ j : Fin (S.localBlocks.length + 1), QuotUniqueAt id C (S.sourcePrefix j)
  envWF : ∀ j : Fin (S.localBlocks.length + 1), EnvWF (S.prefixes.atPrefix j).E
  catOK : ∀ j : Fin (S.localBlocks.length + 1), CatOKM (S.sourcePrefix j) (S.prefixes.atPrefix j)
  cutSem : ∀ j : Fin (S.localBlocks.length + 1), CutSemM id C (S.sourcePrefix j) (S.prefixes.atPrefix j)
  ledger : ∀ j : Fin (S.localBlocks.length + 1), PrefixLedgerEq C (S.sourcePrefix j) (S.prefixes.atPrefix j)
  steps : ∀ (j : Fin S.localBlocks.length) (x : ModuleItem Nat), S.localItems[j.val]? = some x →
    StepR fullInd C (S.sourcePrefix j) x (S.prefixes.atPrefix j.castSucc) (S.prefixes.atPrefix j.succ) ∧
      BindingsExtendT (S.prefixes.atPrefix j.castSucc) (S.prefixes.atPrefix j.succ) (S.prefixes.extension j)
        (S.prefixes.addedRoles j)

/-- `CatalogueAndLedgerAtRoot` (amended 2026-12-07): the completed world's catalogue is exact for the source's whole
cut, every public role of it is bound (`CatOKM`), and the source's ledger is the cut's safe axioms in order. -/
structure CatalogueAndLedgerAtRoot (C : CaptureData Nat) (S : SectionSource) : Prop where
  catalogue : CatOKM (S.sourcePrefix S.localBlocks.length) S.world
  ledger : S.ledger = (S.sourcePrefix S.localBlocks.length).safeAxioms C

/-- `ExactProductAt` at a writer use: the producing cut is realized in the diagram; the product's bytes encode the
writer's source `S`; the source's last prefix is the producing slice `slice` (the producing cut's dependency
installations and local delta in order of production), and each of its prefixes is a cut of the diagram whose world
is the source's prefix world, the last being the completed world (`PrefixFamily.last`); and the source's catalogue
and ledger hold at its completed world. -/
def ExactProductAt {LaterOp : Type → Type} {p : EndPrefix LaterOp} (fullInd : Bool) (C : CaptureData Nat)
    (O : Origins Nat) (Base : BasePred) (D : TDiagramM) (w : Product p) (cut slice : ModuleCut Nat)
    (S : SectionSource) : Prop :=
  ∃ hc : D.inDom cut, CutOKM fullInd C O Base D cut hc ∧
    EncodesSection w.sectionId w.bytes S ∧
    S.sourcePrefix S.localBlocks.length = slice ∧
    (∀ j : Fin (S.localBlocks.length + 1), ∃ hj : D.inDom (S.sourcePrefix j),
      D.world (S.sourcePrefix j) hj = S.prefixes.atPrefix j) ∧
    CatalogueAndLedgerAtRoot C S

end Leap.EndStatement
