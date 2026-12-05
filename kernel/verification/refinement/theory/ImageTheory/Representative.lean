module

public import ImageTheory.VirtualStep

/-!
# The representative's placed chain (B1)

A virtual chain lists its prefixes one push at a time (`VirtualOf.prefixes`). In an invariant diagram
with its origin identification holding all of them, coherence (B4) gives a morphism from each source
prefix into its virtual image over the chain's placement, and PD makes these a placed chain
(`representativeChain_of_diagram`), ending at the presentation and the terminal cut with the last
morphism's head map.
-/

@[expose] public section

namespace Leap.ImageTheory

open Leap.SessionTheory Leap.ModuleTheory Metalean Metalean.Checker.Value Layered.Check

/-- A morphism into a world is one into its reseeded world, with the same head map. -/
def _root_.Leap.ModuleTheory.WMor.toReseed {Ws W : TWorld} {φ : Placement → Placement} (m : WMor Ws W φ) :
    WMor Ws W.reseed φ :=
  ⟨m.ρ, m.env, m.inj, m.seed, m.coord, m.decor⟩

/-- The prefixes of a virtual chain, one push at a time, from the two fresh roots to its ends. -/
theorem VirtualOf.prefixes {C : CaptureData Nat} {enc : Cells Nat → Cells Nat}
    {place : Placement → Placement} {σ v : ModuleCut Nat} (hv : VirtualOf id C enc place σ v) :
    ∃ (k : Nat) (src tgt : Fin (k + 1) → ModuleCut Nat) (si ti : Fin k → ModuleItem Nat),
      src 0 = σ.root ∧ (∃ vid, tgt 0 = .fresh vid) ∧
      (∀ j : Fin k, src j.succ = (src j.castSucc).push (si j)) ∧
      (∀ j : Fin k, tgt j.succ = (tgt j.castSucc).push (ti j)) ∧
      (∀ j, VirtualOf id C enc place (src j) (tgt j)) ∧
      (∀ j, (src j).IsPrefix σ) ∧ (∀ j, (tgt j).IsPrefix v) ∧
      src (Fin.last k) = σ ∧ tgt (Fin.last k) = v := by
  have step : ∀ {σ₀ v₀ : ModuleCut Nat} {x y : ModuleItem Nat},
      VirtualOf id C enc place (σ₀.push x) (v₀.push y) →
      (∃ (k : Nat) (src tgt : Fin (k + 1) → ModuleCut Nat) (si ti : Fin k → ModuleItem Nat),
        src 0 = σ₀.root ∧ (∃ vid, tgt 0 = .fresh vid) ∧
        (∀ j : Fin k, src j.succ = (src j.castSucc).push (si j)) ∧
        (∀ j : Fin k, tgt j.succ = (tgt j.castSucc).push (ti j)) ∧
        (∀ j, VirtualOf id C enc place (src j) (tgt j)) ∧
        (∀ j, (src j).IsPrefix σ₀) ∧ (∀ j, (tgt j).IsPrefix v₀) ∧
        src (Fin.last k) = σ₀ ∧ tgt (Fin.last k) = v₀) →
      ∃ (k : Nat) (src tgt : Fin (k + 1) → ModuleCut Nat) (si ti : Fin k → ModuleItem Nat),
        src 0 = (σ₀.push x).root ∧ (∃ vid, tgt 0 = .fresh vid) ∧
        (∀ j : Fin k, src j.succ = (src j.castSucc).push (si j)) ∧
        (∀ j : Fin k, tgt j.succ = (tgt j.castSucc).push (ti j)) ∧
        (∀ j, VirtualOf id C enc place (src j) (tgt j)) ∧
        (∀ j, (src j).IsPrefix (σ₀.push x)) ∧ (∀ j, (tgt j).IsPrefix (v₀.push y)) ∧
        src (Fin.last k) = σ₀.push x ∧ tgt (Fin.last k) = v₀.push y := by
    intro σ₀ v₀ x y hpush ⟨k, src, tgt, si, ti, h0, ⟨vid, t0⟩, sp, tp, virt, ps, pt, sl, tl⟩
    refine ⟨k + 1, Fin.snoc src (σ₀.push x), Fin.snoc tgt (v₀.push y), Fin.snoc si x, Fin.snoc ti y,
      ?_, ⟨vid, ?_⟩, ?_, ?_, ?_, ?_, ?_, by simp, by simp⟩
    · have : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
      rw [this, Fin.snoc_castSucc, h0]; rfl
    · have : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
      rw [this, Fin.snoc_castSucc, t0]
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last, ← sl]
        simp
      · rw [← Fin.castSucc_succ]
        simp only [Fin.snoc_castSucc]
        exact sp i
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last, ← tl]
        simp
      · rw [← Fin.castSucc_succ]
        simp only [Fin.snoc_castSucc]
        exact tp i
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa using hpush
      · simpa using virt i
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa using ModuleCut.IsPrefix.refl _
      · simpa using (ps i).push x
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa using ModuleCut.IsPrefix.refl _
      · simpa using (pt i).push y
  induction hv with
  | root e vid =>
    exact ⟨0, fun _ => .fresh e, fun _ => .fresh vid, Fin.elim0, Fin.elim0, rfl, ⟨vid, rfl⟩,
      fun j => j.elim0, fun j => j.elim0, fun _ => .root e vid, fun _ => .refl _, fun _ => .refl _,
      rfl, rfl⟩
  | submitted hpred a b c d e ih => exact step (.submitted hpred a b c d e) ih
  | placed hpred a b c d e ih => exact step (.placed hpred a b c d e) ih
  | replay hpred a b ih => exact step (.replay hpred a b) ih

/-- B1, the representative's placed chain from the diagram: in an invariant diagram with its origin
identification holding a virtual chain's presentation and terminal cut (hence all their prefixes),
with the encoding's companion at every push, the morphisms of coherence (B4) from each source
prefix into its virtual image form a placed chain (PD), ending with a morphism from the presentation
into the terminal cut. Whether a prefix was added to the diagram or already in it does not matter:
the morphisms and the steps are read in the diagram as it stands. -/
theorem representativeChain_of_diagram {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat}
    {sel : ImageSelection} {D : TDiagramM} (inv : Inv fullInd C O (ImageBase C O sel) D)
    (so : SameOrigin D O) {enc : Cells Nat → Cells Nat} {place : Placement → Placement}
    {σ v : ModuleCut Nat} (hv : VirtualOf id C enc place σ v) (hσ : D.inDom σ) (hvD : D.inDom v)
    (companion : ∀ (σ₀ : ModuleCut Nat) (x : ModuleItem Nat) (v₀ : ModuleCut Nat) (y : ModuleItem Nat),
      VirtualOf id C enc place (σ₀.push x) (v₀.push y) → (σ₀.push x).IsPrefix σ →
      (v₀.push y).IsPrefix v → Companion C O place σ₀ x v₀ y) :
    ∃ m : WMor (D.world σ hσ) (D.world v hvD) place, RepresentativeChain C D enc place σ v m.ρ := by
  obtain ⟨k, src, tgt, si, ti, h0, t0, sp, tp, virt, ps, pt, sl, tl⟩ := hv.prefixes
  subst sl tl
  have hc : Coherent D O := inv.coherent so
  have srcIn : ∀ j, D.inDom (src j) := fun j => (ps j).inDom hσ
  have tgtIn : ∀ j, D.inDom (tgt j) := fun j => (pt j).inDom hvD
  have embed : ∀ j, OriginEmbedding id O (src j) (tgt j) place := fun j =>
    virtual_embedding (virt j) fun σ₁ x₁ v₁ y₁ h p₁ q₁ =>
      (companion σ₁ x₁ v₁ y₁ h (p₁.trans (ps j)) (q₁.trans (pt j))).reads.place
  have mor : ∀ j, WMor (D.world _ (srcIn j)) (D.world _ (tgtIn j)) place := fun j =>
    Classical.choice (coherence_image inv hc _ _ le_rfl (srcIn j) (tgt j) (tgtIn j) place (embed j))
  have same : ∀ j, O.orgRec (ti j) = O.orgRec (si j) := by
    intro j
    have hstep := virt j.succ
    have pσ := ps j.succ
    have pv := pt j.succ
    rw [sp j, tp j] at hstep
    rw [sp j] at pσ
    rw [tp j] at pv
    exact (companion _ _ _ _ hstep pσ pv).origin
  obtain ⟨pc⟩ := placedChain hc mor si ti sp tp same embed
  exact ⟨mor (Fin.last k), k, src, tgt, si, ti, _, _, mor, ⟨pc⟩, h0, t0, sp, tp, fun j => ⟨srcIn j, rfl⟩,
    fun j => ⟨tgtIn j, rfl⟩, virt, rfl, rfl, HEq.rfl⟩

end Leap.ImageTheory
