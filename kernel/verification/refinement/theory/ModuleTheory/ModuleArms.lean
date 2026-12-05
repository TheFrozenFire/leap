module

public import ModuleTheory.Chain
public import ModuleTheory.HomeCoupling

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

/-- The arm of a safe submission at home whose one row adds one constant head. -/
theorem home_snoc_const (inv : Inv fullInd C O Base D)
    (baseMono : ∀ (D' : TDiagramM), D.Le D' → ∀ h (hh : D.inDom h) (hh' : D'.inDom h),
      Base D h hh → Base D' h hh')
    {h : ModuleCut Nat} {q : RecordView Nat} (hh : D.inDom h)
    (home₀ : O.home₀ (O.orgRec (.submitted q)) = h)
    (atHome : O.homeItem (O.orgRec (.submitted q)) = .submitted q)
    (fresh : ¬ D.inDom (h.push (.submitted q))) (orgInj₁ : OrgInj id O (h.push (.submitted q)))
    (rows : CutRowsWF id C (h.push (.submitted q))) (cells : ∀ r ∈ h.rows id, InstalledCellsMatch C r)
    {kind : ConstKind} {nl : Nat} (entry : Entry (D.world h hh).ζ (.const kind nl))
    (entryWF : EntryWF (D.world h hh).E entry) {r : RowView Nat} {nm : Lean.Name}
    (hplaced : q.placed id = [⟨nm, ⟨q.epoch, q.eventIdx, 0⟩, r, q.after, q.submittedSafe⟩])
    (hsafe : q.submittedSafe = true) (notQuot : ∀ tag, r.kind ≠ .quotient tag) :
    let W₀ := D.world h hh
    let occ : Placement := ⟨q.epoch, q.eventIdx, 0⟩
    let W₁ := W₀.snoc entry occ (.const kind nl .here) rfl
    let ext : W₀.E.as ⟶ W₁.E.as := Env.Prefix.step .refl
    StepM fullInd C h q W₀ W₁ →
    (∀ wf₁ : EnvWF W₁.E,
      RowReadsAt id C (h.push (.submitted q)) W₁ wf₁ ⟨nm, occ, r, q.after, q.submittedSafe⟩) →
    (∀ a ∈ axiomsOf h (axiomSite (.submitted q)) ((ModuleItem.submitted q).rows id),
      ∃ (η : Head W₁.ζ (.const .axiom a.row.params.length)) (nd : a.row.params.Nodup)
        (A : Expr W₀.ζ a.row.params.length 0),
        let c := capAt id C h a.occ a.site
        W₁.coord a.occ = some (.const .axiom a.row.params.length η) ∧
        ExprDenotes id W₀.E .all (TWorld.pubAt W₀ c)
          c.cells.node c.cells.level a.row.params nd .nil (fun _ => none) a.row.ty A ∧
        (W₁.E.get η).constType = A.map ext.sigs) →
    (∀ (nl' : Nat) (η : Head W₁.ζ (.const .axiom nl')),
      (∃ η₀ : Head W₀.ζ (.const .axiom nl'), η = η₀.map ext.sigs) ∨
      ∃ a ∈ axiomsOf h (axiomSite (.submitted q)) ((ModuleItem.submitted q).rows id),
        a.row.params.length = nl' ∧ W₁.coord a.occ = some (.const .axiom nl' η)) →
    (∀ o site, Demanded id C (h.push (.submitted q)) o site →
      (∃ o₀ site₀, Demanded id C h o₀ site₀ ∧ ∀ k ∈ reservedNames,
        (TWorld.chkAt W₁ (capAt id C (h.push (.submitted q)) o site)).support k =
          (TWorld.chkAt W₀ (capAt id C h o₀ site₀)).support k) ∨
      Reserved W₁ (TWorld.chkAt W₁ (capAt id C (h.push (.submitted q)) o site))) →
    ∃ W₁ : TWorld, Inv fullInd C O Base (D.extend (h.push (.submitted q)) W₁ (TDiagramM.closes_push hh)) := by
  subst home₀
  intro W₀ occ W₁ ext step hrow hax hbx hres
  obtain ⟨⟨-, wf₀, cat₀, ledger₀⟩, sem₀⟩ := inv.«ok» _ hh
  have itemRows : (ModuleItem.submitted q).rows id = q.placed id := rfl
  have hr : (⟨nm, occ, r, q.after, q.submittedSafe⟩ : PlacedRow Nat) ∈ (ModuleItem.submitted q).rows id := by
    rw [itemRows, hplaced]; exact List.mem_singleton.mpr rfl
  have hfree : W₀.coord occ = none := by
    cases hc : W₀.coord occ with
    | none => rfl
    | some rc =>
      exfalso
      have old := old_row cat₀ rows (List.mem_append_right _ hr) hc
      have hn := rows.1
      simp only [ModuleCut.rows, List.map_append] at hn
      exact List.disjoint_of_nodup_append hn (List.mem_map_of_mem old) (List.mem_map_of_mem hr)
  have hB : BindingsExtendT W₀ W₁ ext ([(occ, RoleCoord.const kind nl .here)]) :=
    snoc_extends W₀ entry occ (.const kind nl .here) rfl hfree
  have reflect : ∀ {ι} (η : Head W₀.ζ (.inductive ι)) d₁, W₁.indDecor (η.map ext.sigs) = some d₁ →
      ∃ d₀, W₀.indDecor η = some d₀ ∧ d₁ = d₀.map ext := by
    intro ι η d₁ hd
    change W₁.indDecor (.there η) = some d₁ at hd
    rw [TWorld.snoc_indDecor_there W₀ entry occ (.const kind nl .here) rfl η] at hd
    obtain ⟨d₀, hd₀, rfl⟩ := Option.map_eq_some_iff.mp hd
    exact ⟨d₀, hd₀, rfl⟩
  have wf₁ : EnvWF W₁.E := EnvWF.snoc wf₀ entryWF
  have noQuot : ModuleItem.quotCaptures C (.submitted q) = [] := by
    simp only [ModuleItem.quotCaptures, itemRows, hplaced, List.filterMap_cons, List.filterMap_nil]
  have coupled := coupling_home hh fresh hB reflect wf₀ cat₀ sem₀ ledger₀ rows cells
    (fun o => by
      rw [itemRows, hplaced]
      simp only [List.mem_singleton, exists_eq_left, List.filter_cons, hsafe, ↓reduceIte,
        List.filter_nil, List.map_cons, List.map_nil]
      exact eq_comm)
    (fun sig η => by
      cases η with
      | here => exact .inr ⟨occ, by simp [W₁, TWorld.snoc]⟩
      | there η₀ => exact .inl ⟨η₀, rfl⟩)
    (fun wf r' hr' _ => by
      rw [itemRows, hplaced, List.mem_singleton] at hr'
      subst hr'
      exact hrow wf)
    (fun p hp ι η s c hc => by
      rw [List.mem_singleton] at hp; subst hp; cases hc)
    (by rw [noQuot]; intro c hc; cases hc)
    (fun p hp k ηQ hk => by
      rw [List.mem_singleton] at hp; subst hp
      cases k <;> cases hk)
    hres
    (fun η d _ hne => by
      cases η with
      | there η₀ => exact absurd rfl (hne η₀))
    hax hbx
  have former₁ : ∀ {ι} (_η : Head W₁.ζ (.inductive ι)), 0 < ι.nsorts := by
    intro ι η
    cases η with
    | there η₀ => exact inv.former _ hh η₀
  exact ⟨W₁, home_extend inv baseMono hh atHome fresh hB reflect wf₁ step orgInj₁ coupled former₁⟩

end Leap.ModuleTheory
