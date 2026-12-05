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

/-- A base's axioms are introduced by the base itself, read at their installed signatures. -/
noncomputable def ModuleCut.safeAxioms : ModuleCut Nat → List ModuleAxiom
  | .fresh _ => []
  | h@(.fileBase _ _ rs) => axiomsOf h (.installed .signature) rs
  | h@(.thawBase _ _ _ _ rs) => axiomsOf h (.installed .signature) rs
  | .push h x =>
    let site := match x with
      | .submitted _ | .placedSubmitted _ _ => ReadSite.submittedSignature 0
      | .replay _ => ReadSite.installed .signature
    h.safeAxioms ++ axiomsOf h site (x.rows id)

/-- Each retained safe axiom accounts for its head and its written type at the
introducing capture, and every axiom head has such an occurrence. -/
noncomputable def LedgerM (C : CaptureData Nat) (D : TDiagramM) (h : ModuleCut Nat) (hh : D.inDom h) : Prop :=
  let W := D.world h hh
  (∀ a ∈ h.safeAxioms, ∃ (hi : D.inDom a.intro)
      (ext : (D.world a.intro hi).E.as ⟶ W.E.as)
      (η : Head W.ζ (.const .axiom a.row.params.length)) (nd : a.row.params.Nodup)
      (A : Expr (D.world a.intro hi).ζ a.row.params.length 0),
      let c := capAt id C a.intro a.occ a.site
      W.coord a.occ = some (.const .axiom a.row.params.length η) ∧
      ExprDenotes id (D.world a.intro hi).E .all (TWorld.pubAt (D.world a.intro hi) c)
        c.cells.node c.cells.level a.row.params nd .nil (fun _ => none) a.row.ty A ∧
      (W.E.get η).constType = A.map ext.sigs) ∧
  (∀ (nl : Nat) (η : Head W.ζ (.const .axiom nl)),
    ∃ a ∈ h.safeAxioms, a.row.params.length = nl ∧ W.coord a.occ = some (.const .axiom nl η))

end Leap.ModuleTheory
