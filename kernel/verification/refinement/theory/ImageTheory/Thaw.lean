module

public import ImageTheory.CutExt
public import ImageTheory.Inverse

/-!
# Thaws

Image theory B3 (`thaw_world`), the parts that do not read the diagram invariant: a thaw base
carries exactly its producer's rows, so by B1a it is catalogued, coupled, quotient-unique and
origin-injective exactly when the producer's cut is (B6 for a thaw is the quotient clause); and a
thaw's world is its producer's, related to it by the identity morphism in both directions.
-/

@[expose] public section

namespace Leap.ImageTheory

open Metalean Leap.SessionTheory Leap.ModuleTheory Layered.Check

variable {H : Type} (index : H → Nat) (C : CaptureData H)

theorem rows_thawBase (e t f i : Nat) (rs : List (PlacedRow H)) :
    (ModuleCut.thawBase e t f i rs).rows index = rs := rfl

theorem rows_fileBase (e a : Nat) (rs : List (PlacedRow H)) :
    (ModuleCut.fileBase e a rs).rows index = rs := rfl

/-- A thaw base of the producer cut `w` has the coupling, quotient uniqueness and origin
injectivity of `w`. -/
theorem thaw_transfer {w : ModuleCut H} {e t f i : Nat} {rs : List (PlacedRow H)}
    (hrows : w.rows index = rs)
    (hd : ∀ o site, C.entryDemand (.thawBase e t f i rs) o site ↔ C.entryDemand w o site)
    (W : TWorld) (O : Origins H) :
    (CutSemM index C (.thawBase e t f i rs) W ↔ CutSemM index C w W) ∧
      (QuotUniqueAt index C (.thawBase e t f i rs) ↔ QuotUniqueAt index C w) ∧
      (OrgInj index O (.thawBase e t f i rs) ↔ OrgInj index O w) := by
  have hr : ∀ r, r ∈ (ModuleCut.thawBase e t f i rs).rows index ↔ r ∈ w.rows index := by
    intro r; rw [rows_thawBase, hrows]
  exact ⟨cutSemM_ext index C hr hd W, quotUniqueAt_ext index C hr, orgInj_ext index O hr⟩

theorem thaw_catOKM {w : ModuleCut Nat} {e t f i : Nat} {rs : List (PlacedRow Nat)}
    (hrows : w.rows id = rs) (W : TWorld) : CatOKM (.thawBase e t f i rs) W ↔ CatOKM w W :=
  catOKM_ext (by intro r; rw [rows_thawBase, hrows]) W

/-- The identity morphism of a world over the identity placement map. -/
def WMor.id (W : TWorld) : WMor W W _root_.id where
  ρ := HeadRen.id
  env := fun η => (entryMapHead_id (W.E.get η)).symm
  inj := fun h => h
  seed := rfl
  coord o rc h := by rw [roleCoordMapHead_id]; exact h
  decor η := decor_of_eq_id rfl η

end Leap.ImageTheory
