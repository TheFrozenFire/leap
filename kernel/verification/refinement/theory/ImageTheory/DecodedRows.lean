module

public import LeapRefinement.Image.Total
public import ModuleTheory.Ledger
public import ModuleTheory.Coherence

/-! # The row cells of an acquired file -/

@[expose] public section

namespace Leap.Image

open Leap.SessionTheory Leap.ModuleTheory

/-- An image projection supplies the arena of every row of its file base. -/
def ImageProjection.cells (V : ImageProjection) : Cells Nat where
  nameCount := V.keys.size
  levelCount := V.levels.size
  nodeCount := V.nodes.size
  key i := V.keys[i]?
  level i := V.levels[i]?
  node i := V.nodes[i]?

/-- A file's declaration ordinal gives its physical placement. Names and safety
are read from the same decoded image as the row. -/
noncomputable def ImageProjection.placedRows (V : ImageProjection) (epoch acquisition : Nat) :
    Option (List (PlacedRow Nat)) :=
  (decodeAll (fun i => do
    let row ← V.decls[i]?
    let name ← Leap.SessionTheory.decodeName id V.cells row.name
    pure (⟨name, ⟨epoch, acquisition, i⟩, row, V.cells, decide row.Safe⟩ : PlacedRow Nat))
    V.decls.size).map Array.toList

theorem ImageProjection.placedRows_at {V : ImageProjection} {e a : Nat} {rows : List (PlacedRow Nat)}
    (decoded : V.placedRows e a = some rows) :
    rows.length = V.decls.size ∧ ∀ i (hi : i < rows.length),
      V.decls[i]? = some rows[i].row ∧
      Leap.SessionTheory.decodeName id V.cells rows[i].row.name = some rows[i].name ∧
      rows[i].occ = ⟨e, a, i⟩ ∧ rows[i].cells = V.cells ∧
      rows[i].safeRecord = decide rows[i].row.Safe := by
  unfold placedRows at decoded
  obtain ⟨arr, read, rfl⟩ := Option.map_eq_some_iff.mp decoded
  obtain ⟨size, covers⟩ := decodeAll_get read
  refine ⟨by simpa using size, fun i hi => ?_⟩
  have inside : i < arr.size := by simpa using hi
  have physical := covers i (size ▸ inside)
  rw [Array.getElem?_eq_getElem inside] at physical
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at physical
  obtain ⟨row, rowAt, name, nameAt, equal⟩ := physical
  have entry := Option.some.inj equal
  have rowEq : arr.toList[i] = arr[i] := by simp
  rw [rowEq, ← entry]
  exact ⟨rowAt, nameAt, rfl, rfl, rfl⟩

/-- The installed capture of a file row uses the decoded image's arena and the
placed routing data of the representative. -/
def ImageProjection.installedCapture (V : ImageProjection) (placed : Capture Nat) : Capture Nat :=
  { placed with cells := V.cells }

theorem ImageProjection.placedRows_cellsAgree {V : ImageProjection} {C : CaptureData Nat}
    {e a : Nat} {rows : List (PlacedRow Nat)} (decoded : V.placedRows e a = some rows)
    (captures : ∀ r ∈ rows, ∀ site, RowReadSite.InRow r.row site →
      ∃ placed, C.capture r.occ (.installed site) = V.installedCapture placed) :
    ∀ r ∈ rows, InstalledCellsAgree C r := by
  intro r member
  apply InstalledCellsMatch.agree
  intro site field
  obtain ⟨i, within, rfl⟩ := List.mem_iff_getElem.mp member
  obtain ⟨placed, read⟩ := captures rows[i] (List.getElem_mem _) site field
  rw [read, (V.placedRows_at decoded).2 i within |>.2.2.2.1]
  rfl

/-- The decoded file rows give the base's physical ordinals and installed
cell agreement. Key uniqueness and the quotient captures are supplied by the
certified encoding and the shared binding data. -/
theorem ImageProjection.cutWF_fileBase {V : ImageProjection} {C : CaptureData Nat}
    {e a : Nat} {rows : List (PlacedRow Nat)} (decoded : V.placedRows e a = some rows)
    (keys : ((rows.map (C.key ∘ PlacedRow.occ))).Nodup)
    (physical : ∀ r ∈ rows, C.key r.occ = .physical r.name)
    (quotients : QuotCapturesMatch C rows) (safe : QuotRowsSafe rows)
    (captures : ∀ r ∈ rows, ∀ site, RowReadSite.InRow r.row site →
      ∃ placed, C.capture r.occ (.installed site) = V.installedCapture placed) :
    CutWF C (.fileBase e a rows) := by
  have ordinal : ∀ i (hi : i < rows.length), rows[i].occ = ⟨e, a, i⟩ :=
    fun i hi => (V.placedRows_at decoded).2 i hi |>.2.2.1
  have placement : (rows.map (·.occ)).Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj same
    have left := ordinal i (by simpa using hi)
    have right := ordinal j (by simpa using hj)
    simp only [List.getElem_map, left, right, Placement.mk.injEq, true_and] at same
    exact same
  exact .fileBase ⟨placement, keys⟩ ordinal physical quotients safe (V.placedRows_cellsAgree decoded captures)

/-- The acquired bytes determine the file-base rows and their cells. -/
noncomputable def decodeFileBase (format : ImageFormat) (bytes : ByteArray) (epoch acquisition : Nat) :
    Option (ModuleCut Nat) := do
  let V ← decodeProjection format bytes
  let rows ← V.placedRows epoch acquisition
  pure (.fileBase epoch acquisition rows)

theorem decodeFileBase_eq {format : ImageFormat} {bytes : ByteArray} {epoch acquisition : Nat}
    {V : ImageProjection} {rows : List (PlacedRow Nat)}
    (projection : decodeProjection format bytes = some V)
    (placed : V.placedRows epoch acquisition = some rows) :
    decodeFileBase format bytes epoch acquisition = some (.fileBase epoch acquisition rows) := by
  simp [decodeFileBase, projection, placed]

/-- The selected chain or freeze producer supplies an axiom's introduction
site by its inherited placement. -/
noncomputable def axiomSiteAt (C : CaptureData Nat) (source : ModuleCut Nat) (o : Placement) :
    Option (ModuleCut Nat × ReadSite Nat) := by
  classical
  exact if found : ∃ ax ∈ source.safeAxioms C, ax.occ = o then
    some ((Classical.choose found).intro, (Classical.choose found).site)
    else none

theorem axiomSiteAt_eq {C : CaptureData Nat} {source : ModuleCut Nat} {ax : ModuleAxiom}
    (rows : CutRowsWF id C source) (member : ax ∈ source.safeAxioms C) :
    axiomSiteAt C source ax.occ = some (ax.intro, ax.site) := by
  classical
  have found : ∃ a ∈ source.safeAxioms C, a.occ = ax.occ := ⟨ax, member, rfl⟩
  have seen := Classical.choose_spec found
  have unique := (safeAxioms_occ_sublist C source).nodup rows.1
  have same := List.inj_on_of_nodup_map unique seen.1 member seen.2
  simp only [axiomSiteAt, found, ↓reduceDIte, same]

private theorem fresh_safeAxioms_eq (C C' : CaptureData Nat) {h : ModuleCut Nat}
    (rooted : ∃ epoch, h.root = .fresh epoch) : h.safeAxioms C = h.safeAxioms C' := by
  induction h with
  | fresh _ => rfl
  | fileBase _ _ _ => obtain ⟨_, impossible⟩ := rooted; cases impossible
  | thawBase _ _ _ _ _ => obtain ⟨_, impossible⟩ := rooted; cases impossible
  | push h item ih =>
    simp only [ModuleCut.safeAxioms]
    rw [ih rooted]

/-- At each file acquisition the binding record reads inherited axioms from
the terminal cut of that acquisition's designated virtual chain. -/
noncomputable def fileAxiomSites (C : CaptureData Nat) (terminal : Nat → Nat → ModuleCut Nat) :
    CaptureData Nat :=
  { C with baseAxiomSite := fun base o =>
      match base with
      | .fileBase e a rs => (axiomSiteAt C (terminal e a) o).getD (C.baseAxiomSite (.fileBase e a rs) o)
      | _ => C.baseAxiomSite base o }

theorem fileAxiomSites_eq {C : CaptureData Nat} {terminal : Nat → Nat → ModuleCut Nat}
    {e a : Nat} {rs : List (PlacedRow Nat)} {ax : ModuleAxiom}
    (rooted : ∃ epoch, (terminal e a).root = .fresh epoch)
    (rows : CutRowsWF id C (terminal e a))
    (member : ax ∈ (terminal e a).safeAxioms (fileAxiomSites C terminal)) :
    (fileAxiomSites C terminal).baseAxiomSite (.fileBase e a rs) ax.occ = (ax.intro, ax.site) := by
  rw [← fresh_safeAxioms_eq C (fileAxiomSites C terminal) rooted] at member
  simp [fileAxiomSites, axiomSiteAt_eq rows member]

end Leap.Image
