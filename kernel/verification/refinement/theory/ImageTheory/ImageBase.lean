module

public import ImageTheory.BaseReady
public import ImageTheory.Thaw
public import ImageTheory.Seeds

/-!
# The base case of the invariant at file and thaw bases

`ImageSelection` is what the fixed selection gives the theory at an initial base: the producer cut of
a thaw, and the selected source cuts and the representative's terminal virtual cut of a file base.
`FilePlacement` relates a source cut to a file base (the theory-side fields of the interface's
placement). `ImageBase` is the base case of `RealizesM` at a file or a thaw (image interface, "Cut
and diagram at an acquired base"); it reads only worlds of cuts of the diagram, so it survives
extension (`imageBase_mono`). B3 (`thaw_world`) makes a thaw base ready from its producer.
-/

@[expose] public section

namespace Leap.ImageTheory

open Leap.SessionTheory Leap.ModuleTheory Metalean Metalean.Checker.Value Layered.Check

/-- The selection's data at the initial bases. -/
structure ImageSelection where
  /-- The producer's cut at the freeze a thaw base thaws. -/
  producer : ModuleCut Nat → ModuleCut Nat
  /-- The cuts of the selected source nodes of a file base. -/
  nodes : ModuleCut Nat → List (ModuleCut Nat)
  /-- The terminal cut of the representative's virtual chain of a file base. -/
  terminal : ModuleCut Nat → ModuleCut Nat

/-- The ledgers of a source cut and a file base correspond under the placement: every safe axiom of
either has its counterpart in the other at the placed occurrence. -/
def LedgerImageEq (C : CaptureData Nat) (place : Placement → Placement) (hS h : ModuleCut Nat) : Prop :=
  (∀ a ∈ hS.safeAxioms C, ∃ a' ∈ h.safeAxioms C, a'.occ = place a.occ) ∧
  (∀ a' ∈ h.safeAxioms C, ∃ a ∈ hS.safeAxioms C, a'.occ = place a.occ)

/-- The source's certified presentation from the private seed: a cut of the diagram rooted at a
fresh cut whose world is the source's endpoint. Its prefixes are cuts of the diagram, and their
worlds embed into the endpoint by the diagram's own extensions. -/
structure CertifiedPrefixesAt (D : TDiagramM) (Ws : TWorld) where
  presentation : ModuleCut Nat
  rooted : ∃ e, presentation.root = .fresh e
  inDom : D.inDom presentation
  endpoint : D.world presentation inDom = Ws

/-- A selected source cut placed onto a file base: the rows, origins, records, uses and quotient
captures under one placement and relocation, the world morphism onto the receiver's heads with the
transported roles, the ledger correspondence, and the source's certified presentation. -/
structure FilePlacement (C : CaptureData Nat) (O : Origins Nat) (D : TDiagramM) (hS h : ModuleCut Nat)
    (Ws W : TWorld) where
  place : Placement → Placement
  reloc : Reloc
  injective : Set.InjOn place {o | o ∈ (hS.rows id).map (·.occ)}
  records : ∀ r ∈ hS.rows id, ∃ r' ∈ h.rows id, r'.occ = place r.occ ∧ r'.safeRecord = r.safeRecord ∧
    RowPlaced r.cells r'.cells reloc r.row r'.row
  onto : ∀ r' ∈ h.rows id, ∃ r ∈ hS.rows id, r'.occ = place r.occ
  origin : ∀ r ∈ hS.rows id, O.org (place r.occ) = O.org r.occ
  uses : ∀ r ∈ hS.rows id, ∀ r' ∈ h.rows id, r'.occ = place r.occ → ∀ site, RowReadSite.InRow r.row site →
    RefsPlacedAt place reloc (capAt id C hS r.occ (.installed site))
      (capAt id C h r'.occ (.installed (RowReadSite.reloc reloc site))) (RowOperand r) (RowSpelling r)
  quotient : ∀ r ∈ hS.rows id, ∀ tag, r.row.kind = .quotient tag → CapturePlaced C place r.occ (place r.occ)
  map : WMor Ws W place
  ontoHeads : ∀ sig (η : Head W.ζ sig), ∃ ηs : Head Ws.ζ sig, map.ρ.apply ηs = η
  roles : ∀ r ∈ hS.rows id, W.coord (place r.occ) = (Ws.coord r.occ).map (roleCoordMapHead map.ρ)
  ledger : LedgerImageEq C place hS h
  chain : CertifiedPrefixesAt D Ws

/-- The base case of `RealizesM` at an initial base. A file base: its selected nodes are nonempty,
each is placed onto it, and its world is the reseeded world of the representative's terminal virtual
cut, with the same safe axioms. A thaw: its world is its producer's, with the producer's rows and
safe axioms. -/
noncomputable def ImageBase (C : CaptureData Nat) (O : Origins Nat) (sel : ImageSelection) : BasePred :=
  fun D h hh =>
    match h, hh with
    | .fileBase e a rs, hh =>
      let h : ModuleCut Nat := .fileBase e a rs
      sel.nodes h ≠ [] ∧
      (∀ hS ∈ sel.nodes h, ∃ hhS : D.inDom hS,
        Nonempty (FilePlacement C O D hS h (D.world hS hhS) (D.world h hh))) ∧
      ∃ hv : D.inDom (sel.terminal h), D.world h hh = (D.world _ hv).reseed ∧
        ∀ a, a ∈ h.safeAxioms C ↔ a ∈ (sel.terminal h).safeAxioms C
    | .thawBase e t f i rs, hh =>
      let h : ModuleCut Nat := .thawBase e t f i rs
      ∃ hw : D.inDom (sel.producer h), D.world h hh = D.world _ hw ∧
        (sel.producer h).rows id = h.rows id ∧
        ∀ a, a ∈ h.safeAxioms C ↔ a ∈ (sel.producer h).safeAxioms C
    | _, _ => False

def CertifiedPrefixesAt.mono {D D' : TDiagramM} (hle : D.Le D') {Ws : TWorld}
    (c : CertifiedPrefixesAt D Ws) : CertifiedPrefixesAt D' Ws :=
  ⟨c.presentation, c.rooted, hle.inDom c.inDom, (hle.world c.inDom _).trans c.endpoint⟩

/-- The base case survives every extension of the diagram. -/
theorem imageBase_mono (C : CaptureData Nat) (O : Origins Nat) (sel : ImageSelection) (D : TDiagramM) :
    BaseMono (ImageBase C O sel) D := by
  intro D' hle h hh hh' base
  cases h with
  | fileBase e a rs =>
    obtain ⟨ne, placed, hv, hw, ax⟩ := base
    refine ⟨ne, fun hS mem => ?_, hle.inDom hv, ?_, ax⟩
    · obtain ⟨hhS, ⟨p⟩⟩ := placed hS mem
      refine ⟨hle.inDom hhS, ⟨?_⟩⟩
      rw [hle.world hhS, hle.world hh]
      exact { p with chain := p.chain.mono hle }
    · rw [hle.world hh, hle.world hv]; exact hw
  | thawBase e t f i rs =>
    obtain ⟨hw, hworld, rows, ax⟩ := base
    refine ⟨hle.inDom hw, ?_, rows, ax⟩
    rw [hle.world hh, hle.world hw]; exact hworld
  | fresh => exact base.elim
  | push => exact base.elim

/-- The ledger of a cut is the ledger of another with the same world and the same safe axioms. -/
theorem ledgerM_of_same {C : CaptureData Nat} {D : TDiagramM} {h h' : ModuleCut Nat}
    {hh : D.inDom h} {hh' : D.inDom h'} (world : D.world h hh = D.world h' hh')
    (axioms : ∀ a, a ∈ h.safeAxioms C ↔ a ∈ h'.safeAxioms C) (l : LedgerM C D h' hh') :
    LedgerM C D h hh := by
  unfold LedgerM at l ⊢
  rw [world]
  exact ⟨fun a ha => l.1 a ((axioms a).mp ha), fun nl η => by
    obtain ⟨a, ha, hl, hco⟩ := l.2 nl η
    exact ⟨a, (axioms a).mpr ha, hl, hco⟩⟩

/-- B3: a thaw base whose world is its producer's is ready, given the producer's quotient
uniqueness and, at each read site it demands beyond its installed fields, a demand of the producer
or the reserved clause directly. -/
theorem thaw_world {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {sel : ImageSelection}
    {D : TDiagramM} (inv : Inv fullInd C O (ImageBase C O sel) D)
    {e t f i : Nat} {rs : List (PlacedRow Nat)} (fresh : ¬ D.inDom (.thawBase e t f i rs))
    (hw : D.inDom (sel.producer (.thawBase e t f i rs)))
    (hrows : (sel.producer (.thawBase e t f i rs)).rows id = rs)
    (axioms : ∀ a, a ∈ (ModuleCut.thawBase e t f i rs).safeAxioms C ↔
      a ∈ (sel.producer (.thawBase e t f i rs)).safeAxioms C)
    (unique : QuotUniqueAt id C (sel.producer (.thawBase e t f i rs)))
    (hcov : ∀ o site, NotInstalled site → C.entryDemand (.thawBase e t f i rs) o site →
      C.entryDemand (sel.producer (.thawBase e t f i rs)) o site ∨
        Reserved (D.world _ hw)
          (TWorld.chkAt (D.world _ hw) (capAt id C (.thawBase e t f i rs) o site))) :
    BaseReady C O (ImageBase C O sel)
      (D.extend (.thawBase e t f i rs) (D.world _ hw) (closes_base D (h := .thawBase e t f i rs) trivial)) (.thawBase e t f i rs)
      (.inr rfl) := by
  let θ : ModuleCut Nat := .thawBase e t f i rs
  let w := sel.producer θ
  let D' := D.extend θ (D.world w hw) (closes_base D (h := .thawBase e t f i rs) trivial)
  have hle : D.Le D' := D.extend_le _ _ _
  have hW : D'.world θ (.inr rfl) = D.world w hw := extend_world_new fresh _
  have hw' : D'.inDom w := hle.inDom hw
  have hWw : D'.world w hw' = D.world w hw := hle.world hw hw'
  obtain ⟨⟨-, wf, cat, ledger⟩, sem⟩ := inv.«ok» w hw
  obtain ⟨semθ, uniqueθ, orgθ⟩ := thaw_transfer id C hrows hcov sem O
  refine ⟨?_, ?_, ?_, ?_, ?_, uniqueθ.mpr unique, orgθ.mpr (inv.orgInj w hw), ?_⟩
  · exact ⟨hw', hW.trans hWw.symm, hrows, axioms⟩
  · rw [hW]; exact wf
  · rw [hW]; exact (thaw_catOKM hrows _).mpr cat
  · exact ledgerM_of_same (hW.trans hWw.symm) axioms (LedgerM.mono hle hw hw' ledger)
  · rw [hW]; exact semθ
  · rw [hW]; exact fun η => inv.former w hw η

/-- B3 with B5: the invariant extends by a thaw base at its producer's world. -/
theorem thaw_extends {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {sel : ImageSelection}
    {D : TDiagramM} (inv : Inv fullInd C O (ImageBase C O sel) D)
    {e t f i : Nat} {rs : List (PlacedRow Nat)} (fresh : ¬ D.inDom (.thawBase e t f i rs))
    (hw : D.inDom (sel.producer (.thawBase e t f i rs)))
    (hrows : (sel.producer (.thawBase e t f i rs)).rows id = rs)
    (axioms : ∀ a, a ∈ (ModuleCut.thawBase e t f i rs).safeAxioms C ↔
      a ∈ (sel.producer (.thawBase e t f i rs)).safeAxioms C)
    (unique : QuotUniqueAt id C (sel.producer (.thawBase e t f i rs)))
    (hcov : ∀ o site, NotInstalled site → C.entryDemand (.thawBase e t f i rs) o site →
      C.entryDemand (sel.producer (.thawBase e t f i rs)) o site ∨
        Reserved (D.world _ hw)
          (TWorld.chkAt (D.world _ hw) (capAt id C (.thawBase e t f i rs) o site))) :
    Inv fullInd C O (ImageBase C O sel)
      (D.extend (.thawBase e t f i rs) (D.world _ hw) (closes_base D (h := .thawBase e t f i rs) trivial)) :=
  inv_extend_base inv (imageBase_mono C O sel D) (h := .thawBase e t f i rs) trivial fresh
    (thaw_world inv fresh hw hrows axioms unique hcov)

/-- The ledger of a cut whose world is another's reseeded, with the same safe axioms. -/
theorem ledgerM_of_reseed {C : CaptureData Nat} {D : TDiagramM} {h h' : ModuleCut Nat}
    {hh : D.inDom h} {hh' : D.inDom h'} (world : D.world h hh = (D.world h' hh').reseed)
    (axioms : ∀ a, a ∈ h.safeAxioms C ↔ a ∈ h'.safeAxioms C) (l : LedgerM C D h' hh') :
    LedgerM C D h hh := by
  unfold LedgerM at l ⊢
  rw [world]
  exact ⟨fun a ha => l.1 a ((axioms a).mp ha), fun nl η => by
    obtain ⟨a, ha, hl, hco⟩ := l.2 nl η
    exact ⟨a, (axioms a).mpr ha, hl, hco⟩⟩

/-- B0 for the module coupling. -/
theorem cutSemM_reseed (C : CaptureData Nat) (h : ModuleCut Nat) (W : TWorld) :
    CutSemM id C h W → CutSemM id C h W.reseed :=
  fun S => ⟨S.rows, S.ctorKind, S.quotGroups, S.quotKind,
    fun o site hd => (reserved_reseed W _).mpr (S.reserved o site hd), S.propProj⟩

/-- B1, the base at the end of the chain: a file base whose rows are those of the representative's
terminal virtual cut, at that cut's reseeded world, is ready, given its placements, its ledger tie,
its quotient uniqueness (B6) and the cover of its demands beyond installed fields. -/
theorem file_world {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {sel : ImageSelection}
    {D : TDiagramM} (inv : Inv fullInd C O (ImageBase C O sel) D)
    {e a : Nat} {rs : List (PlacedRow Nat)} (fresh : ¬ D.inDom (.fileBase e a rs))
    (hv : D.inDom (sel.terminal (.fileBase e a rs)))
    (rows : RowsAgree id (sel.terminal (.fileBase e a rs)) (.fileBase e a rs))
    (nodes : sel.nodes (.fileBase e a rs) ≠ [])
    (placed : ∀ hS ∈ sel.nodes (.fileBase e a rs), ∃ hhS : D.inDom hS,
      Nonempty (FilePlacement C O D hS (.fileBase e a rs) (D.world hS hhS) (D.world _ hv).reseed))
    (axioms : ∀ x, x ∈ (ModuleCut.fileBase e a rs).safeAxioms C ↔
      x ∈ (sel.terminal (.fileBase e a rs)).safeAxioms C)
    (unique : QuotUniqueAt id C (.fileBase e a rs))
    (hcov : ∀ o site, NotInstalled site → C.entryDemand (.fileBase e a rs) o site →
      C.entryDemand (sel.terminal (.fileBase e a rs)) o site ∨
        Reserved (D.world _ hv) (TWorld.chkAt (D.world _ hv) (capAt id C (.fileBase e a rs) o site))) :
    BaseReady C O (ImageBase C O sel)
      (D.extend (.fileBase e a rs) (D.world _ hv).reseed (closes_base D (h := .fileBase e a rs) trivial))
      (.fileBase e a rs) (.inr rfl) := by
  let h : ModuleCut Nat := .fileBase e a rs
  let v := sel.terminal h
  let D' := D.extend h (D.world v hv).reseed (closes_base D (h := h) trivial)
  have hle : D.Le D' := D.extend_le _ _ _
  have hW : D'.world h (.inr rfl) = (D.world v hv).reseed := extend_world_new fresh _
  have hv' : D'.inDom v := hle.inDom hv
  have hWv : D'.world v hv' = D.world v hv := hle.world hv hv'
  obtain ⟨⟨-, wf, cat, ledger⟩, sem⟩ := inv.«ok» v hv
  refine ⟨⟨nodes, fun hS mem => ?_, hv', ?_, axioms⟩, ?_, ?_, ?_, ?_, unique, ?_, ?_⟩
  · obtain ⟨hhS, ⟨p⟩⟩ := placed hS mem
    refine ⟨hle.inDom hhS, ⟨?_⟩⟩
    rw [hle.world hhS, hW]
    exact { p with chain := p.chain.mono hle }
  · rw [hW, hWv]
  · rw [hW]; exact wf
  · rw [hW]; exact (catOKM_reseed _ _).mp ((catOKM_ext rows _).mp cat)
  · exact ledgerM_of_reseed (hW.trans (by rw [hWv])) axioms (LedgerM.mono hle hv hv' ledger)
  · rw [hW]; exact cutSemM_reseed C h _ (cutSemM_transfer id C rows hcov sem)
  · exact (orgInj_ext id O rows).mp (inv.orgInj v hv)
  · rw [hW]; exact fun η => inv.former v hv η

end Leap.ImageTheory
