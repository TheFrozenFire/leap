module

public import ImageTheory.ImageBase

/-!
# Extending the diagram along a virtual chain (B1)

A virtual chain begins at a fresh virtual root (`inv_extend_fresh`) and is added item by item: given a
supplier of each step's extension, the diagram extends along the whole chain with the invariant
(`virtual_extends`). The supplier at a replayed block is R, at a placed submission B1d, each with the
transport hypotheses of that step.
-/

@[expose] public section

namespace Leap.ImageTheory

open Leap.SessionTheory Leap.ModuleTheory Metalean Metalean.Checker.Value Layered.Check

/-- A fresh cut has no predecessor, so every diagram closes it. -/
theorem closes_fresh (D : TDiagramM) (e : Nat) : D.Closes (.fresh e) := by
  intro p x eq
  cases eq

/-- The invariant extends by a fresh cut at the private seed. -/
theorem inv_extend_fresh {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {Base : BasePred}
    {D : TDiagramM} (inv : Inv fullInd C O Base D) (baseMono : BaseMono Base D) {e : Nat}
    (fresh : ¬ D.inDom (.fresh e)) :
    Inv fullInd C O Base (D.extend (.fresh e) freshT (closes_fresh D e)) := by
  let D' := D.extend (.fresh e) freshT (closes_fresh D e)
  have hle : D.Le D' := D.extend_le _ _ _
  have newW : ∀ hh : D'.inDom (.fresh e), D'.world (.fresh e) hh = freshT := extend_world_new fresh
  have notPush : ∀ {p : ModuleCut Nat} {x : ModuleItem Nat}, p.push x ≠ .fresh e := fun eq => by cases eq
  obtain ⟨-, wfF, catF, -, semF⟩ := module_seed C e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h' hh
    by_cases hd : D.inDom h'
    · obtain ⟨⟨r, wf, cat, ledger⟩, sem⟩ := inv.«ok» h' hd
      have hw := extend_world_old hd hh
      refine ⟨⟨RealizesM.mono hle (baseMono D' hle) h' hd hh r, ?_, ?_, LedgerM.mono hle hd hh ledger⟩, ?_⟩
      · rw [hw]; exact wf
      · rw [hw]; exact cat
      · rw [hw]; exact sem
    · have ht : h' = .fresh e := hh.resolve_left hd
      subst ht
      refine ⟨⟨newW hh, ?_, ?_, ?_⟩, ?_⟩
      · rw [newW hh]; exact wfF
      · rw [newW hh]; exact catF
      · unfold LedgerM
        dsimp only
        rw [newW hh]
        refine ⟨fun a ha => by simp [ModuleCut.safeAxioms] at ha, fun nl η => ?_⟩
        cases η with
        | there η => cases η
      · rw [newW hh]; exact semF
  · intro h' hh
    by_cases hd : D.inDom h'
    · exact inv.orgInj h' hd
    · rw [hh.resolve_left hd]
      intro o ho
      simp [ModuleCut.rows] at ho
  · intro h' hh ι η
    by_cases hd : D.inDom h'
    · revert η
      rw [extend_world_old hd hh]
      exact inv.former h' hd
    · have ht : h' = .fresh e := hh.resolve_left hd
      subst ht
      revert η
      rw [newW hh]
      intro η
      cases η with
      | here => decide
      | there η => cases η
  · intro p x hh ext ι η d₁ hd₁
    have hd : D.inDom (p.push x) := hh.resolve_right notPush
    revert ext η d₁
    rw [extend_world_old hd hh, extend_world_old (D.closed hd) (D'.closed hh)]
    intro ext η d₁ hd₁
    exact inv.reflect p x hd ext η d₁ hd₁
  · intro u x hu
    exact HomeAt.mono hle (inv.home u x (hu.resolve_right notPush))

theorem _root_.Leap.ModuleTheory.ModuleCut.IsPrefix.of_push {a t : ModuleCut Nat} {x : ModuleItem Nat}
    (p : (a.push x).IsPrefix t) : a.IsPrefix t := by
  induction p with
  | refl => exact .push x (.refl a)
  | push y _ ih => exact .push y ih

/-- B1, the chain: from an invariant diagram holding the source presentation `σ`, given for every
push of the chain (a prefix of `σ` and of the virtual cut `v`), at every invariant diagram extending
the starting one that holds the source push and the virtual predecessor, the extension by the next
virtual item, the diagram extends with the invariant along the whole virtual chain. -/
theorem virtual_extends {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {Base : BasePred}
    (mono : ∀ D, BaseMono Base D) {enc : Cells Nat → Cells Nat} {place : Placement → Placement}
    {σ v : ModuleCut Nat} (hv : VirtualOf id C enc place σ v) {D₀ : TDiagramM}
    (inv₀ : Inv fullInd C O Base D₀) (hσ : D₀.inDom σ)
    (step : ∀ (D : TDiagramM) (σ₀ v₀ : ModuleCut Nat) (x y : ModuleItem Nat),
      VirtualOf id C enc place (σ₀.push x) (v₀.push y) → (σ₀.push x).IsPrefix σ →
      (v₀.push y).IsPrefix v → D₀.Le D → Inv fullInd C O Base D → D.inDom (σ₀.push x) →
      ∀ hv : D.inDom v₀, ¬ D.inDom (v₀.push y) →
      ∃ W, Inv fullInd C O Base (D.extend (v₀.push y) W (TDiagramM.closes_push hv))) :
    ∃ D' : TDiagramM, D₀.Le D' ∧ Inv fullInd C O Base D' ∧ D'.inDom v := by
  have next : ∀ {σ₀ v₀ : ModuleCut Nat} {x y : ModuleItem Nat},
      VirtualOf id C enc place (σ₀.push x) (v₀.push y) → (σ₀.push x).IsPrefix σ →
      (v₀.push y).IsPrefix v →
      (∃ D' : TDiagramM, D₀.Le D' ∧ Inv fullInd C O Base D' ∧ D'.inDom v₀) →
      ∃ D' : TDiagramM, D₀.Le D' ∧ Inv fullInd C O Base D' ∧ D'.inDom (v₀.push y) := by
    intro σ₀ v₀ x y hstep pσ pv ⟨D₁, le₁, inv₁, hv₁⟩
    by_cases hd : D₁.inDom (v₀.push y)
    · exact ⟨D₁, le₁, inv₁, hd⟩
    · obtain ⟨W, inv₂⟩ := step D₁ σ₀ v₀ x y hstep pσ pv le₁ inv₁
        (TDiagramM.Le.inDom le₁ (pσ.inDom hσ)) hv₁ hd
      exact ⟨_, le₁.trans (D₁.extend_le _ _ _), inv₂, .inr rfl⟩
  have aux : ∀ {σ' v' : ModuleCut Nat}, VirtualOf id C enc place σ' v' → σ'.IsPrefix σ →
      v'.IsPrefix v → ∃ D' : TDiagramM, D₀.Le D' ∧ Inv fullInd C O Base D' ∧ D'.inDom v' := by
    intro σ' v' hv'
    induction hv' with
    | root e vid =>
      intro _ _
      by_cases hd : D₀.inDom (.fresh vid)
      · exact ⟨D₀, TDiagramM.Le.refl D₀, inv₀, hd⟩
      · exact ⟨_, D₀.extend_le _ _ _, inv_extend_fresh inv₀ (mono D₀) hd, .inr rfl⟩
    | submitted hpred a b c d e ih =>
      intro pσ pv; exact next (.submitted hpred a b c d e) pσ pv (ih pσ.of_push pv.of_push)
    | placed hpred a b c d e ih =>
      intro pσ pv; exact next (.placed hpred a b c d e) pσ pv (ih pσ.of_push pv.of_push)
    | replay hpred a b ih =>
      intro pσ pv; exact next (.replay hpred a b) pσ pv (ih pσ.of_push pv.of_push)
  exact aux hv (.refl σ) (.refl v)

end Leap.ImageTheory
