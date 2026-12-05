module

public import ModuleTheory.Diagram

/-! # The axiom ledger of a module diagram -/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Leap.EndStatement Leap.SessionTheory

/-- The occurrence, signature and read site of an axiom in a cut, with its
introducing predecessor. -/
structure ModuleAxiom where
  occ : Placement
  intro : ModuleCut Nat
  row : RowView Nat
  site : ReadSite Nat

/-- The safe axioms among `rows`, introduced at `intro` and read at `site`. -/
noncomputable def axiomsOf (intro : ModuleCut Nat) (site : ReadSite Nat) (rows : List (PlacedRow Nat)) :
    List ModuleAxiom :=
  rows.filterMap fun r =>
    if r.safeRecord then
      match r.row.kind with
      | .axiomRow => some ⟨r.occ, intro, r.row, site⟩
      | _ => none
    else none

/-- The site an item's axioms are read at: a submission's signature or the installed one. -/
def axiomSite : ModuleItem Nat → ReadSite Nat
  | .submitted _ | .placedSubmitted _ _ => .submittedSignature 0
  | .replay _ => .installed .signature

/-- The safe axioms among a base's rows, each at the introducer and read site the history records
for it at that base. -/
noncomputable def baseAxioms (C : CaptureData Nat) (h : ModuleCut Nat) (rows : List (PlacedRow Nat)) :
    List ModuleAxiom :=
  rows.filterMap fun r =>
    if r.safeRecord then
      match r.row.kind with
      | .axiomRow => some ⟨r.occ, (C.baseAxiomSite h r.occ).1, r.row, (C.baseAxiomSite h r.occ).2⟩
      | _ => none
    else none

/-- The safe axioms of a cut: a base's at their recorded introducers, a pushed item's introduced by
its predecessor. -/
noncomputable def ModuleCut.safeAxioms (C : CaptureData Nat) : ModuleCut Nat → List ModuleAxiom
  | .fresh _ => []
  | h@(.fileBase _ _ rs) => baseAxioms C h rs
  | h@(.thawBase _ _ _ _ rs) => baseAxioms C h rs
  | .push h x => h.safeAxioms C ++ axiomsOf h (axiomSite x) (x.rows id)

theorem mem_axiomsOf {intro : ModuleCut Nat} {site : ReadSite Nat} {rows : List (PlacedRow Nat)}
    {a : ModuleAxiom} :
    a ∈ axiomsOf intro site rows ↔ ∃ r ∈ rows, r.safeRecord = true ∧ r.row.kind = .axiomRow ∧
      a = ⟨r.occ, intro, r.row, site⟩ := by
  unfold axiomsOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, ha⟩
    refine ⟨r, hr, ?_⟩
    cases hs : r.safeRecord
    · simp [hs] at ha
    · cases hk : r.row.kind <;> simp [hs, hk] at ha
      exact ⟨rfl, rfl, ha.symm⟩
  · rintro ⟨r, hr, hs, hk, rfl⟩
    exact ⟨r, hr, by simp [hs, hk]⟩

/-- Each retained safe axiom accounts for its head and its written type at the
introducing capture, and every axiom head has such an occurrence. -/
noncomputable def LedgerM (C : CaptureData Nat) (D : TDiagramM) (h : ModuleCut Nat) (hh : D.inDom h) : Prop :=
  let W := D.world h hh
  (∀ a ∈ h.safeAxioms C, ∃ (hi : D.inDom a.intro)
      (ext : (D.world a.intro hi).E.as ⟶ W.E.as)
      (η : Head W.ζ (.const .axiom a.row.params.length)) (nd : a.row.params.Nodup)
      (A : Expr (D.world a.intro hi).ζ a.row.params.length 0),
      let c := capAt id C a.intro a.occ a.site
      W.coord a.occ = some (.const .axiom a.row.params.length η) ∧
      ExprDenotes id (D.world a.intro hi).E .all (TWorld.pubAt (D.world a.intro hi) c)
        c.cells.node c.cells.level a.row.params nd .nil (fun _ => none) a.row.ty A ∧
      (W.E.get η).constType = A.map ext.sigs) ∧
  (∀ (nl : Nat) (η : Head W.ζ (.const .axiom nl)),
    ∃ a ∈ h.safeAxioms C, a.row.params.length = nl ∧ W.coord a.occ = some (.const .axiom nl η))

end Leap.ModuleTheory
