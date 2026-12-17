module

public import ModuleTheory.Ledger
public import SessionTheory.Arms

/-! # The fresh module diagram and its canonical seed morphism -/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Leap.EndStatement Leap.SessionTheory Layered.Check

/-- A diagram before any item is introduced. -/
noncomputable def TDiagramM.seed : TDiagramM where
  inDom h := ∃ epoch, h = .fresh epoch
  closed := by
    rintro h x ⟨epoch, notPush⟩
    cases notPush
  world _ _ := freshT


/-- The embedding of the private seed into any catalogued module world. -/
noncomputable def WMor.fromFresh {h : ModuleCut Nat} {W : TWorld} (cat : CatOKM h W)
    (φ : Placement → Placement) : WMor freshT W φ where
  ρ := W.pre.sigs.toHeadRen
  env := EnvMap.ofPrefix W.pre
  inj := HeadRen.Injective.ofPrefix W.pre.sigs
  seed := rfl
  coord _ _ impossible := by cases impossible
  decor := by
    intro ι η
    cases η with
    | here =>
      have privateHead := cat.roles (.inductive PUnit.sig)
        ((Head.here : Head punitSigs (.inductive PUnit.sig)).map W.pre.sigs)
      change W.indDecor ((Head.here : Head punitSigs (.inductive PUnit.sig)).map W.pre.sigs) = none
      simpa [RolesBound] using privateHead
    | there η => cases η

end Leap.ModuleTheory
