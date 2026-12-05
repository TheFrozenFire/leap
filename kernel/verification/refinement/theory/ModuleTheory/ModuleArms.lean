module

public import ModuleTheory.Chain

/-!
# The arms of the module theorem

An item at home takes its own step: its home is the cut it is pushed on, the morphism from the
home's predecessor is the identity, and the receiver step is the home step itself
(`ext_self`). So `home_extend` reduces the arm of an item at home to its step, its world and the
coupling at the new cut, through `inv_extend_core`.
-/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Layered.Check Leap.EndStatement Leap.SessionTheory

/-- A step is its own transport along the identity. -/
theorem ext_self {W₀ W₁ : TWorld} {ext : W₀.E.as ⟶ W₁.E.as}
    {added : List (Placement × RoleCoord (ζ := W₁.ζ))} (hb : BindingsExtendT W₀ W₁ ext added)
    (reflect : ∀ {ι} (η : Head W₀.ζ (.inductive ι)) d₁, W₁.indDecor (η.map ext.sigs) = some d₁ →
      ∃ d₀, W₀.indDecor η = some d₀ ∧ d₁ = d₀.map ext) :
    ExtAt (WMor.id W₀) ext added W₁ ext (WMor.id W₁) := by
  refine ⟨fun _ => rfl, ?_, ?_, reflect⟩
  · have hl : (added.map fun (o, rc) => (_root_.id o, roleCoordMapHead (WMor.id W₁).ρ rc)) = added := by
      simp [WMor.id]
    rw [hl]
    exact hb
  · intro sig η
    by_cases old : ∃ η₀ : Head W₀.ζ sig, η = η₀.map ext.sigs
    · exact .inl old
    · exact .inr ⟨η, rfl, fun η₀ h => old ⟨η₀, h⟩⟩

variable {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {Base : BasePred} {D : TDiagramM}

/-- An item at home extends the invariant by its own step, given its world and the coupling at the
new cut. -/
theorem home_extend (inv : Inv fullInd C O Base D)
    (baseMono : ∀ (D' : TDiagramM), D.Le D' → ∀ h (hh : D.inDom h) (hh' : D'.inDom h),
      Base D h hh → Base D' h hh')
    {x : ModuleItem Nat} (ht₀ : D.inDom (O.home₀ (O.orgRec x)))
    (atHome : O.homeItem (O.orgRec x) = x)
    (fresh : ¬ D.inDom ((O.home₀ (O.orgRec x)).push x))
    {W₁ : TWorld} {ext : (D.world _ ht₀).E.as ⟶ W₁.E.as} {added : List (Placement × RoleCoord (ζ := W₁.ζ))}
    (hb : BindingsExtendT (D.world _ ht₀) W₁ ext added)
    (reflect : ∀ {ι} (η : Head (D.world _ ht₀).ζ (.inductive ι)) d₁,
      W₁.indDecor (η.map ext.sigs) = some d₁ →
      ∃ d₀, (D.world _ ht₀).indDecor η = some d₀ ∧ d₁ = d₀.map ext)
    (wf₁ : EnvWF W₁.E)
    (itemStep : ItemStep fullInd C O (D.extend ((O.home₀ (O.orgRec x)).push x) W₁
      (TDiagramM.closes_push ht₀)) (O.home₀ (O.orgRec x)) x (D.world _ ht₀) W₁)
    (orgInj₁ : OrgInj id O ((O.home₀ (O.orgRec x)).push x))
    (coupled : CatOKM ((O.home₀ (O.orgRec x)).push x) W₁ ∧
      CutSemM id C ((O.home₀ (O.orgRec x)).push x) W₁ ∧
      LedgerM C (D.extend ((O.home₀ (O.orgRec x)).push x) W₁ (TDiagramM.closes_push ht₀))
        ((O.home₀ (O.orgRec x)).push x) (TDiagramM.extend_self _ _ _ _))
    (former₁ : ∀ {ι} (_η : Head W₁.ζ (.inductive ι)), 0 < ι.nsorts) :
    Inv fullInd C O Base (D.extend ((O.home₀ (O.orgRec x)).push x) W₁ (TDiagramM.closes_push ht₀)) := by
  have homeNew : HomeAt (D.extend ((O.home₀ (O.orgRec x)).push x) W₁ (TDiagramM.closes_push ht₀)) O
      (O.home₀ (O.orgRec x)) x (TDiagramM.extend_self _ _ _ _) := by
    have e₁ : O.home₁ (O.orgRec x) = (O.home₀ (O.orgRec x)).push x := by
      unfold Origins.home₁; rw [atHome]
    unfold HomeAt
    dsimp only
    rw [e₁]
    refine ⟨TDiagramM.closed _ (TDiagramM.extend_self _ _ _ _), TDiagramM.extend_self _ _ _ _, _root_.id, ?_⟩
    rw [extend_world_old ht₀, extend_world_new fresh]
    exact ⟨WMor.id _, ext, added, fun o h => ⟨h, rfl⟩, hb, ext, WMor.id W₁, ext_self hb reflect⟩
  refine inv_extend_core inv baseMono ht₀ fresh wf₁ itemStep orgInj₁ coupled former₁ ?_ homeNew
  intro ext' ι η d₁ hd₁
  obtain rfl : ext' = ext := envPrefix_eq _ _
  exact reflect η d₁ hd₁

end Leap.ModuleTheory
