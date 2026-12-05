module

public import ImageTheory.Chain
public import ModuleTheory.Replay

/-!
# The companion witness of a virtual push (B1)

`ItemReads` and `RecordReads` state, at the level of cuts and capture data, what a placement of an
item reads: the item placement with one relocation per source row, the placed rows, installed
references, quotient captures and axiom reads, and for a retained record its placed counterpart. The
same relations describe a source push's reads from its origin's home (`SourceReads`, recorded by the
selected history, the identity at a home item) and a virtual push's reads from its source push
(`Companion`, supplied by the encoding). Composed through the intermediate row and record, they give
the virtual push's reads from the home, from which, with the facts of the diagram, R and B1d take
their transport hypotheses.
-/

@[expose] public section

namespace Leap.ImageTheory

open Leap.SessionTheory Leap.ModuleTheory Metalean Metalean.Checker.Value Layered.Check

/-- The reads of `x` pushed on `s` from `x₀` pushed on `s₀` over the placement `φ`: the item placement,
one relocation per row of `x₀`, the rows placed under it, the installed references and quotient
captures through it, and the axiom reads. -/
structure ItemReads (C : CaptureData Nat) (O : Origins Nat) (φ : Placement → Placement)
    (s₀ : ModuleCut Nat) (x₀ : ModuleItem Nat) (s : ModuleCut Nat) (x : ModuleItem Nat) where
  place : ItemPlaced O φ x₀ x
  reloc : PlacedRow Nat → Reloc
  rel : ∀ r₀ ∈ x₀.rows id, ∀ r ∈ x.rows id, r.occ = φ r₀.occ →
    RowPlaced r₀.cells r.cells (reloc r₀) r₀.row r.row
  refs : ∀ r₀ ∈ x₀.rows id, ∀ r ∈ x.rows id, r.occ = φ r₀.occ → ∀ site, RowReadSite.InRow r₀.row site →
    RefsPlacedAt φ (reloc r₀) (capAt id C (s₀.push x₀) r₀.occ (.installed site))
      (capAt id C (s.push x) r.occ (.installed (RowReadSite.reloc (reloc r₀) site)))
      (RowOperand r₀) (RowSpelling r₀)
  capPlaced : ∀ r₀ ∈ x₀.rows id, ∀ tag, r₀.row.kind = .quotient tag → CapturePlaced C φ r₀.occ (φ r₀.occ)
  axiomSites : ∀ r₀ ∈ x₀.rows id, r₀.safeRecord = true → r₀.row.kind = .axiomRow →
    ∀ r ∈ x.rows id, r.occ = φ r₀.occ →
    TreePlaced (C.capture r₀.occ (axiomSite x₀)).cells (C.capture r.occ (axiomSite x)).cells
      (reloc r₀) r₀.row.ty ∧
    RefsPlacedAt φ (reloc r₀) (capAt id C s₀ r₀.occ (axiomSite x₀)) (capAt id C s r.occ (axiomSite x))
      (TreeDeclOperand (C.capture r₀.occ (axiomSite x₀)).cells r₀.row.ty)
      (TreeSpelling (C.capture r₀.occ (axiomSite x₀)).cells r₀.row.ty)

/-- The placed counterpart in `x` pushed on `s` of a retained record `q` at `occ` of an item pushed
on `s₀`, over `φ`: the same keep flag and safety, the placed declaration of a safe record (a flagged
record's only in that it is not a safe mutual definition), and the placed signature, kept value and
quotient prerequisites of a safe record. -/
def RecordReads (C : CaptureData Nat) (φ : Placement → Placement) (s₀ : ModuleCut Nat)
    (s : ModuleCut Nat) (x : ModuleItem Nat)
    (q : RecordView Nat) (occ : Nat → Placement) (sites : RecordSites) (keep : Bool) : Prop :=
  ∃ q' occ' sites' ρ, RetainedAt x q' occ' sites' keep ∧ q'.submittedSafe = q.submittedSafe ∧
    (q.submittedSafe = true → DeclPlaced ρ keep q.submitted q'.submitted) ∧
    (q.submittedSafe = false → ∀ ds, q'.submitted ≠ .mutualDefs ds .safe) ∧
    occ' 0 = φ (occ 0) ∧
    (q.submittedSafe = true → ∀ sig, DeclView.sig? q.submitted = some sig →
      (sig.params.map ρ.name).Nodup ∧
      TreePlaced (capAt id C s₀ (occ 0) sites.sig).cells (capAt id C s (occ' 0) sites'.sig).cells ρ sig.ty ∧
      TreeRefsPlaced φ ρ (capAt id C s₀ (occ 0) sites.sig) (capAt id C s (occ' 0) sites'.sig) sig.ty) ∧
    (q.submittedSafe = true → ∀ v, DeclView.keptValue? keep q.submitted = some v →
      TreePlaced (capAt id C s₀ (occ 0) sites.value).cells (capAt id C s (occ' 0) sites'.value).cells ρ v ∧
      TreeRefsPlaced φ ρ (capAt id C s₀ (occ 0) sites.value) (capAt id C s (occ' 0) sites'.value) v) ∧
    (q.submittedSafe = true → ∀ sig k, q.submitted = .quotient sig k →
      CapturePlaced C φ (occ 0) (occ' 0) ∧ ∃ ops : QuotOperands,
        ops.Bind (capAt id C s₀ (occ 0) sites.sig) (C.quotient (occ 0)) ∧
        ∀ n ∈ ops.handles, ∀ p, resolveAt (capAt id C s₀ (occ 0) sites.sig) n = some p →
          resolveAt (capAt id C s (occ' 0) sites'.sig) (ρ.decl n) = some (φ p))

/-- The selected history's reads of a source push `σ₀.push x` from its origin's home: the push is the
home item at its home, or the history placed it from the home with item reads and, for the retained
record the home's step certifies, its placed counterpart. -/
inductive SourceReads (fullInd : Bool) (C : CaptureData Nat) (O : Origins Nat) (D : TDiagramM)
    (σ₀ : ModuleCut Nat) (x : ModuleItem Nat) : Type
  | home : σ₀ = O.home₀ (O.orgRec x) → x = O.homeItem (O.orgRec x) → SourceReads fullInd C O D σ₀ x
  | placed (φ : Placement → Placement) :
      OriginEmbedding id O (O.home₁ (O.orgRec x)) (σ₀.push x) φ →
      ItemReads C O φ (O.home₀ (O.orgRec x)) (O.homeItem (O.orgRec x)) σ₀ x →
      (∀ (h₀ : D.inDom (O.home₀ (O.orgRec x))) (h₁ : D.inDom (O.home₁ (O.orgRec x))),
        ∃ q occ sites keep, RetainedAt (O.homeItem (O.orgRec x)) q occ sites keep ∧
          StepRecordAt fullInd C (O.home₀ (O.orgRec x)) (O.home₁ (O.orgRec x)) q occ sites keep
            (D.world _ h₀) (D.world _ h₁) ∧
          RecordReads C φ (O.home₀ (O.orgRec x)) σ₀ x q occ sites keep) →
      SourceReads fullInd C O D σ₀ x

/-- The encoding's companion of a virtual push `v₀.push y` relocating the source push `σ₀.push x`
under `place`: the same origin record, the item reads, the parameters of the new rows, and for every
retained record of `x` its placed counterpart in `y`. -/
structure Companion (C : CaptureData Nat) (O : Origins Nat) (place : Placement → Placement)
    (σ₀ : ModuleCut Nat) (x : ModuleItem Nat) (v₀ : ModuleCut Nat) (y : ModuleItem Nat) where
  origin : O.orgRec y = O.orgRec x
  reads : ItemReads C O place σ₀ x v₀ y
  params : ∀ r ∈ y.rows id, r.row.params.Nodup
  record : ∀ q occ sites keep, RetainedAt x q occ sites keep → RecordReads C place σ₀ v₀ y q occ sites keep

end Leap.ImageTheory
