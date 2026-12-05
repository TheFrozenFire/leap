module

public import ModuleTheory.RowTransport
public import ModuleTheory.References
public import ModuleTheory.Morphism

/-!
# The coupling along a placed step (X1)

`rowReadsAt_placed` reads a placed row at its captures from the reading of the row it stands for
at the source's captures, along a world morphism: the captures of installed fields are in the rows'
own cells, and the operands and spellings a reading reaches resolve, through the target's captures,
to the placed occurrences.
-/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Layered.Check Leap.EndStatement Leap.SessionTheory

/-- The captures of the installed fields a row reads are in the row's own cells. -/
def InstalledCellsMatch (C : CaptureData Nat) (r : PlacedRow Nat) : Prop :=
  ∀ site, RowReadSite.InRow r.row site → (C.capture r.occ (.installed site)).cells = r.cells

/-- The declaration operands a reading of a row reaches: those of its trees and of its kind. -/
def RowOperand (r : PlacedRow Nat) (n : Nat) : Prop :=
  (∃ root ∈ RowView.termRoots r.row, TreeDeclOperand r.cells root n) ∨ n ∈ RowView.kindDecls r.row

/-- The fixed spellings a reading of a row's trees demands. -/
def RowSpelling (r : PlacedRow Nat) (s : Lean.Name) : Prop :=
  ∃ root ∈ RowView.termRoots r.row, TreeSpelling r.cells root s

theorem onCoordinates_some {α : Type} {coord : Placement → Option α} {o : Option Placement}
    {p : Placement} (h : onCoordinates coord o = some p) : o = some p ∧ (coord p).isSome := by
  cases o with
  | none => cases h
  | some q =>
    simp only [onCoordinates, Option.bind_some] at h
    split at h
    · cases h; exact ⟨rfl, by assumption⟩
    · cases h

theorem onCoordinates_of {α : Type} {coord : Placement → Option α} {p : Placement} {a : α}
    (hc : coord p = some a) : onCoordinates coord (some p) = some p := by
  simp [onCoordinates, hc]

@[simp] theorem capAt_cells {H : Type} (index : H → Nat) (C : CaptureData H) (h : ModuleCut H)
    (o : Placement) (site : ReadSite H) : (capAt index C h o site).cells = (C.capture o site).cells :=
  rfl

theorem inRow_reloc (ρ : Reloc) {d : RowView Nat} {site : RowReadSite Nat}
    (h : RowReadSite.InRow d site) :
    RowReadSite.InRow (RowView.reloc ρ d) (RowReadSite.reloc ρ site) := by
  cases site with
  | signature => trivial
  | value =>
    simp only [RowReadSite.InRow, RowView.reloc, RowReadSite.reloc] at h ⊢
    cases hk : d.kind <;> simp_all [KindView.reloc]
  | formerCtor j =>
    simp only [RowReadSite.InRow, RowView.reloc, RowReadSite.reloc] at h ⊢
    cases hk : d.kind <;> simp_all [KindView.reloc]
  | formerLevel =>
    simp only [RowReadSite.InRow, RowView.reloc, RowReadSite.reloc] at h ⊢
    cases hk : d.kind <;> simp_all [KindView.reloc]
  | owner =>
    simp only [RowReadSite.InRow, RowView.reloc, RowReadSite.reloc] at h ⊢
    cases hk : d.kind <;> simp_all [KindView.reloc]
  | ruleCtor rule =>
    simp only [RowReadSite.InRow, RowView.reloc, RowReadSite.reloc] at h ⊢
    cases hk : d.kind <;> simp_all [KindView.reloc]
    exact ⟨rule, h, rfl⟩
  | ruleRhs rule =>
    simp only [RowReadSite.InRow, RowView.reloc, RowReadSite.reloc] at h ⊢
    cases hk : d.kind <;> simp_all [KindView.reloc]
    exact ⟨rule, h, rfl⟩

/-- X1, the rows clause: a placed row reads at its captures as the row it stands for. -/
theorem rowReadsAt_placed {C : CaptureData Nat} {s t : ModuleCut Nat} {Ws Wt : TWorld}
    {φ : Placement → Placement} (m : WMor Ws Wt φ) {wfs : EnvWF Ws.E} {wft : EnvWF Wt.E}
    {r r' : PlacedRow Nat} {ρ : Reloc}
    (row : RowPlaced r.cells r'.cells ρ r.row r'.row) (hm : r'.row.params.Nodup)
    (occ : r'.occ = φ r.occ)
    (srcCells : InstalledCellsMatch C r) (tgtCells : InstalledCellsMatch C r')
    (refs : ∀ site, RowReadSite.InRow r.row site →
      RefsPlacedAt φ ρ (capAt id C s r.occ (.installed site))
        (capAt id C t r'.occ (.installed (RowReadSite.reloc ρ site))) (RowOperand r) (RowSpelling r))
    (reads : RowReadsAt id C s Ws wfs r) : RowReadsAt id C t Wt wft r' := by
  have rowEq := row.eq
  have inRow' : ∀ site, RowReadSite.InRow r.row site →
      RowReadSite.InRow r'.row (RowReadSite.reloc ρ site) := fun site h => by
    rw [rowEq]; exact inRow_reloc ρ h
  /- The checker tables at two corresponding sites carry the bindings of the row's trees. -/
  have bindings : ∀ site, RowReadSite.InRow r.row site → ∀ root ∈ RowView.termRoots r.row,
      TreeBindingsPlaced r.cells ρ root
        (TWorld.chkAt Ws (capAt id C s r.occ (.installed site)))
        (TWorld.chkAt Wt (capAt id C t r'.occ (.installed (RowReadSite.reloc ρ site)))) m.ρ := by
    intro site hs root hroot
    refine ⟨m.seed, ?_, ?_, ?_⟩
    · intro ι η d hd
      change Wt.indDecor (m.ρ.apply η) = _
      rw [m.decor η]
      change Ws.indDecor η = some d at hd
      rw [hd]
      rfl
    · intro i cell below hc n hn o rc hres hco
      obtain ⟨hres', -⟩ := onCoordinates_some hres
      have mapped := (refs site hs).resolve (.inl ⟨root, hroot, i, cell, below, hc, hn⟩) hres'
      have hco' := m.coord o rc hco
      exact ⟨φ o, by
        change onCoordinates Wt.coord (resolveAt _ (ρ.decl n)) = some (φ o)
        rw [mapped]; exact onCoordinates_of hco', hco'⟩
    · intro i cell below hc k hk o rc hsup hco
      obtain ⟨hsup', -⟩ := onCoordinates_some hsup
      have mapped := (refs site hs).support ⟨root, hroot, i, cell, below, hc, hk⟩ hsup'
      have hco' := m.coord o rc hco
      exact ⟨φ o, by
        change onCoordinates Wt.coord (supportAt _ k) = some (φ o)
        rw [mapped]; exact onCoordinates_of hco', hco'⟩
  unfold RowReadsAt at reads ⊢
  dsimp only at reads ⊢
  refine rowReads_placed m.env row hm ⟨?_, ?_, ?_, ?_, ?_⟩ ?_ reads
  · intro site hs
    change (C.capture r.occ (.installed site)).cells.node = _ ∧
      (C.capture r.occ (.installed site)).cells.level = _
    rw [srcCells site hs]
    exact ⟨rfl, rfl⟩
  · intro site hs
    change (C.capture r'.occ (.installed (RowReadSite.reloc ρ site))).cells.node = _ ∧
      (C.capture r'.occ (.installed (RowReadSite.reloc ρ site))).cells.level = _
    rw [tgtCells _ (inRow' site hs)]
    exact ⟨rfl, rfl⟩
  · intro site hs root hroot
    exact ⟨row.trees root hroot, bindings site hs root hroot⟩
  · intro site hs n hn p rc hres hco
    obtain ⟨hres', -⟩ := onCoordinates_some hres
    have mapped := (refs site hs).resolve (.inr hn) hres'
    have hco' := m.coord p rc hco
    exact ⟨φ p, by
      change onCoordinates Wt.coord (resolveAt _ (ρ.decl n)) = some (φ p)
      rw [mapped]; exact onCoordinates_of hco', hco'⟩
  · intro ι η
    exact m.decor η
  · intro rc hco
    rw [occ]
    exact m.coord _ rc hco

end Leap.ModuleTheory
