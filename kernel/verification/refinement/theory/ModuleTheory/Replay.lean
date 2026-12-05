module

public import ModuleTheory.Monotone
public import ModuleTheory.StepTransport

/-!
# Adding a placed item to the diagram (R)

`inv_extend`: when the step of an item's home has been transported to the receiver's predecessor
(X0 and X2) and the coupling moved along it (X1), the diagram extended by the receiver's new world
keeps the invariant. The new cut is realized by the transported step, its item's home is the step
it was transported from, and every older cut keeps its clauses (`Monotone.lean`).
-/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Layered.Check Leap.EndStatement Leap.SessionTheory

variable {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {Base : BasePred} {D : TDiagramM}

theorem extend_world_old {t : ModuleCut Nat} {W : TWorld} {close : D.Closes t} {h : ModuleCut Nat}
    (hh : D.inDom h) (hh' : (D.extend t W close).inDom h) : (D.extend t W close).world h hh' = D.world h hh :=
  (D.extend_le t W close).world hh hh'

theorem extend_world_new {t : ModuleCut Nat} {W : TWorld} {close : D.Closes t} (fresh : ¬ D.inDom t)
    (hh' : (D.extend t W close).inDom t) : (D.extend t W close).world t hh' = W := by
  simp [TDiagramM.extend, fresh]

theorem push_inj {h h' : ModuleCut Nat} {x x' : ModuleItem Nat} (e : h.push x = h'.push x') :
    h = h' ∧ x = x' := by
  cases e; exact ⟨rfl, rfl⟩

/-- R, given the transported step and the coupling it carries: the extended diagram keeps the
invariant. -/
theorem inv_extend (inv : Inv fullInd C O Base D)
    (baseMono : ∀ (D' : TDiagramM), D.Le D' → ∀ h (hh : D.inDom h) (hh' : D'.inDom h),
      Base D h hh → Base D' h hh')
    {t₀ : ModuleCut Nat} {y : ModuleItem Nat} (ht₀ : D.inDom t₀) (fresh : ¬ D.inDom (t₀.push y))
    (h₀ : D.inDom (O.home₀ (O.orgRec y))) (h₁ : D.inDom (O.home₁ (O.orgRec y)))
    {φ : Placement → Placement} (m : WMor (D.world _ h₀) (D.world t₀ ht₀) φ)
    (embed : OriginEmbedding id O (O.home₁ (O.orgRec y)) (t₀.push y) φ)
    {exts : (D.world _ h₀).E.as ⟶ (D.world _ h₁).E.as}
    {addeds : List (Placement × RoleCoord (ζ := (D.world _ h₁).ζ))}
    (homeB : BindingsExtendT (D.world _ h₀) (D.world _ h₁) exts addeds)
    {Wt₁ : TWorld} {extt : (D.world t₀ ht₀).E.as ⟶ Wt₁.E.as} {m₁ : WMor (D.world _ h₁) Wt₁ φ}
    (step : ExtAt m exts addeds Wt₁ extt m₁) (wf₁ : EnvWF Wt₁.E)
    (itemStep : ItemStep fullInd C O (D.extend (t₀.push y) Wt₁ (TDiagramM.closes_push ht₀)) t₀ y
      (D.world t₀ ht₀) Wt₁)
    (orgInj₁ : OrgInj id O (t₀.push y))
    (coupled : CatOKM (t₀.push y) Wt₁ ∧ CutSemM id C (t₀.push y) Wt₁ ∧
      LedgerM C (D.extend (t₀.push y) Wt₁ (TDiagramM.closes_push ht₀)) (t₀.push y)
        (TDiagramM.extend_self _ _ _ _)) :
    Inv fullInd C O Base (D.extend (t₀.push y) Wt₁ (TDiagramM.closes_push ht₀)) := by
  let D' := D.extend (t₀.push y) Wt₁ (TDiagramM.closes_push ht₀)
  have hle : D.Le D' := D.extend_le _ _ _
  have newW : ∀ hh : D'.inDom (t₀.push y), D'.world _ hh = Wt₁ := extend_world_new fresh
  have t₀W : ∀ hh : D'.inDom t₀, D'.world t₀ hh = D.world t₀ ht₀ := extend_world_old ht₀
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h hh
    by_cases hd : D.inDom h
    · obtain ⟨⟨r, wf, cat, ledger⟩, sem⟩ := inv.«ok» h hd
      have hw := extend_world_old hd hh
      refine ⟨⟨RealizesM.mono hle (baseMono D' hle) h hd hh r, ?_, ?_, LedgerM.mono hle hd hh ledger⟩, ?_⟩
      · rw [hw]; exact wf
      · rw [hw]; exact cat
      · rw [hw]; exact sem
    · have ht : h = t₀.push y := hh.resolve_left hd
      subst ht
      have hw := newW hh
      obtain ⟨cat, sem, ledger⟩ := coupled
      refine ⟨⟨⟨RealizesM.mono hle (baseMono D' hle) t₀ ht₀ (D'.closed hh) (inv.«ok» t₀ ht₀).1.1, ?_⟩,
        ?_, ?_, ledger⟩, ?_⟩
      · rw [t₀W, hw]; exact itemStep
      · rw [hw]; exact wf₁
      · rw [hw]; exact cat
      · rw [hw]; exact sem
  · intro h hh
    by_cases hd : D.inDom h
    · exact inv.orgInj h hd
    · rw [hh.resolve_left hd]; exact orgInj₁
  · intro h hh ι η
    by_cases hd : D.inDom h
    · revert η
      rw [extend_world_old hd hh]
      exact inv.former h hd
    · have ht : h = t₀.push y := hh.resolve_left hd
      subst ht
      revert η
      rw [newW hh]
      intro η
      rcases step.2.2.1 η with ⟨η₀, -⟩ | ⟨ηs, -, -⟩
      · exact inv.former t₀ ht₀ η₀
      · exact inv.former _ h₁ ηs
  · intro h x hh ext ι η d₁ hd₁
    by_cases hd : D.inDom (h.push x)
    · revert ext η d₁
      rw [extend_world_old hd hh, extend_world_old (D.closed hd) (D'.closed hh)]
      intro ext η d₁ hd₁
      exact inv.reflect h x hd ext η d₁ hd₁
    · obtain ⟨rfl, rfl⟩ := push_inj (hh.resolve_left hd)
      revert ext η d₁
      rw [newW hh, t₀W]
      intro ext η d₁ hd₁
      obtain rfl : ext = extt := envPrefix_eq ext extt
      exact step.2.2.2 η d₁ hd₁
  · intro u x hu
    by_cases hd : D.inDom (u.push x)
    · exact HomeAt.mono hle (inv.home u x hd)
    · obtain ⟨rfl, rfl⟩ := push_inj (hu.resolve_left hd)
      refine ⟨hle.inDom h₀, hle.inDom h₁, φ, ?_⟩
      rw [extend_world_old h₀, extend_world_old h₁, t₀W, newW]
      exact ⟨m, exts, addeds, embed, homeB, extt, m₁, step⟩

end Leap.ModuleTheory
