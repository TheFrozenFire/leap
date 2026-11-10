import Proof.Nbe.Provenance
import Proof.Nbe.SemanticFresh

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # Lifting links to a further designation

A link built under a designation map stays a link when one more rigid
variable is designated, provided its level is above every level the link's
derivation depends on: the codes of its reflexive links, which must be fresh
for the new designation, and the variables it designates. A derivation is
finite, so such a bound exists (`Prov.lift`), even though the reflexive
sub-links are not visible from the linked codes. Cells and spine arguments
are finitely many, so their links have a common bound (`uniform_bound`). -/

open Classical in
/-- The designation map `arg` with `k : D` designated `a`. -/
noncomputable def desigSet (arg : Nat → CVal → Option CVal) (k : Nat) (D a : CVal) :
    Nat → CVal → Option CVal :=
  fun k' D' => if k' = k ∧ D' = D then some a else arg k' D'

theorem desigSet_other {arg : Nat → CVal → Option CVal} {k k' : Nat} {D D' a : CVal} (h : k' ≠ k) :
    desigSet arg k D a k' D' = arg k' D' := by
  simp [desigSet, h]

theorem DesigFresh.set {arg : Nat → CVal → Option CVal} {c : CVal} {k D a} (hf : DesigFresh arg c)
    (hc : c.Fresh k) : DesigFresh (desigSet arg k D a) c := by
  intro k' D' a' h
  by_cases hk : k' = k ∧ D' = D
  · rw [hk.1]; exact hc
  · rw [desigSet, if_neg hk] at h
    exact hf _ _ _ h

/-- A link that stays a link under every further designation at a level from
some bound on. -/
def Prov.Liftable (W : World) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (x y : CVal) (n : Nat) : Prop :=
  ∃ b, ∀ k, b ≤ k → ∀ D a, Prov W Δ (desigSet arg k D a) x y n

/-- Finitely many indices with eventually holding properties hold together
from a common bound on. -/
theorem uniform_bound {Q : Nat → Nat → Prop} :
    ∀ (N : Nat) {P : Nat → Prop}, (∀ i, P i → i < N) → (∀ i, P i → ∃ b, ∀ k, b ≤ k → Q i k) →
      ∃ b, ∀ i, P i → ∀ k, b ≤ k → Q i k
  | 0, _, hfin, _ => ⟨0, fun i hi => absurd (hfin i hi) (Nat.not_lt_zero _)⟩
  | N + 1, P, hfin, hQ => by
    obtain ⟨b₁, h₁⟩ := uniform_bound (Q := Q) N (P := fun i => P i ∧ i < N) (fun i hi => hi.2)
      (fun i hi => hQ i hi.1)
    by_cases hN : P N
    · obtain ⟨b₂, h₂⟩ := hQ N hN
      refine ⟨max b₁ b₂, fun i hi k hk => ?_⟩
      by_cases hi' : i < N
      · exact h₁ i ⟨hi, hi'⟩ k (by omega)
      · obtain rfl : i = N := by have := hfin i hi; omega
        exact h₂ k (by omega)
    · refine ⟨b₁, fun i hi k hk => h₁ i ⟨hi, ?_⟩ k hk⟩
      have := hfin i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp this with h | rfl
      · exact h
      · exact absurd hi hN

theorem CEnv.cell_lt {σ : CEnv} {i : Nat} {c : CVal} (h : σ.cell i = some c) : i < σ.cells.length := by
  by_contra hlt
  simp [CEnv.cell, List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at h

/-- Liftable cell links have a common bound. -/
theorem cells_lift {W : World} {Δ arg} {σ σ' : CEnv} {m : Nat → Prop} {sz : Nat → Nat}
    (ih : ∀ i c₀ c₀', m i → σ.cell i = some c₀ → σ'.cell i = some c₀' → Prov.Liftable W Δ arg c₀ c₀' (sz i)) :
    ∃ b, ∀ k, b ≤ k → ∀ D a i c₀ c₀', m i → σ.cell i = some c₀ → σ'.cell i = some c₀' →
      Prov W Δ (desigSet arg k D a) c₀ c₀' (sz i) := by
  obtain ⟨b, hb⟩ := uniform_bound (Q := fun i k => ∀ D a c₀ c₀', m i → σ.cell i = some c₀ →
      σ'.cell i = some c₀' → Prov W Δ (desigSet arg k D a) c₀ c₀' (sz i)) σ.cells.length
    (P := fun i => ∃ c₀ c₀', m i ∧ σ.cell i = some c₀ ∧ σ'.cell i = some c₀')
    (fun i ⟨_, _, _, h₀, _⟩ => CEnv.cell_lt h₀)
    (fun i ⟨c₀, c₀', hm, h₀, h₀'⟩ => by
      obtain ⟨b, hb⟩ := ih i c₀ c₀' hm h₀ h₀'
      refine ⟨b, fun k hk D a c₁ c₁' _ h₁ h₁' => ?_⟩
      rw [h₀] at h₁; rw [h₀'] at h₁'; cases h₁; cases h₁'
      exact hb k hk D a)
  exact ⟨b, fun k hk D a i c₀ c₀' hm h₀ h₀' => hb i ⟨c₀, c₀', hm, h₀, h₀'⟩ k hk D a c₀ c₀' hm h₀ h₀'⟩

/-- **Links lift to a further designation** at every level from some bound
on. -/
theorem Prov.lift {W : World} {Δ arg x y n} (h : Prov W Δ arg x y n) : Prov.Liftable W Δ arg x y n := by
  induction h with
  | refl hf =>
    rename_i c
    obtain ⟨b, hb⟩ := CVal.exists_below c
    exact ⟨b, fun k hk D a => .refl (hf.set (hb.fresh hk))⟩
  | @rigidArg k₀ D₀ a₀ n₀ harg hchk =>
    exact ⟨k₀ + 1, fun k hk D a => .rigidArg (by rw [desigSet_other (by omega)]; exact harg) hchk⟩
  | sameOcc hs hsupp _ hsz he he' ih =>
    obtain ⟨b, hb⟩ := cells_lift ih
    exact ⟨b, fun k hk D a => .sameOcc hs hsupp (hb k hk D a) hsz he he'⟩
  | projRel _ ha hp hb' hq ih =>
    obtain ⟨b, hb⟩ := ih
    exact ⟨b, fun k hk D a => .projRel (hb k hk D a) ha hp hb' hq⟩
  | @tag n₀ us c c' es es' m sz hc hc' hlen hshape _ hsz ih =>
    obtain ⟨b, hb⟩ := uniform_bound (Q := fun j k => ∀ D a x x', es[j]? = some (.app x) →
        es'[j]? = some (.app x') → Prov W Δ (desigSet arg k D a) x x' (sz j)) es.length
      (P := fun j => ∃ x x', es[j]? = some (.app x) ∧ es'[j]? = some (.app x'))
      (fun j ⟨_, _, hj, _⟩ => by
        by_contra hlt
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hj
        cases hj)
      (fun j ⟨x, x', hj, hj'⟩ => by
        obtain ⟨b, hb⟩ := ih j x x' hj hj'
        refine ⟨b, fun k hk D a x₁ x₁' h₁ h₁' => ?_⟩
        rw [hj] at h₁; rw [hj'] at h₁'; cases h₁; cases h₁'
        exact hb k hk D a)
    exact ⟨b, fun k hk D a => .tag hc hc' hlen hshape
      (fun j x x' hj hj' => hb j ⟨x, x', hj, hj'⟩ k hk D a x x' hj hj') hsz⟩
  | variant _ hv ih =>
    obtain ⟨b, hb⟩ := ih
    exact ⟨b, fun k hk D a => .variant (hb k hk D a) hv⟩
  | appRel _ _ hap ih₁ ih₂ =>
    obtain ⟨b₁, hb₁⟩ := ih₁
    obtain ⟨b₂, hb₂⟩ := ih₂
    exact ⟨max b₁ b₂, fun k hk D a => .appRel (hb₁ k (by omega) D a) (hb₂ k (by omega) D a) hap⟩
  | sameInfer hs hsupp _ hsz he he' ih =>
    obtain ⟨b, hb⟩ := cells_lift ih
    exact ⟨b, fun k hk D a => .sameInfer hs hsupp (hb k hk D a) hsz he he'⟩
  | @rigidInst k₀ D₀ a₀ σg σa e ta si sc se n₀ sz harg hi hc he hs hsupp _ hsz ih =>
    obtain ⟨b, hb⟩ := cells_lift ih
    exact ⟨max b (k₀ + 1), fun k hk D a => .rigidInst (by rw [desigSet_other (by omega)]; exact harg)
      hi hc he hs hsupp (hb k (by omega) D a) hsz⟩
  | @rigidVia k₀ D₀ a₀ D' ta zs m n₀ s₁ harg _ hch hty ih =>
    obtain ⟨b, hb⟩ := ih
    exact ⟨max b (k₀ + 1), fun k hk D a => .rigidVia (by rw [desigSet_other (by omega)]; exact harg)
      (hb k (by omega) D a) hch hty⟩
  | redLit _ hs ih =>
    obtain ⟨b, hb⟩ := ih
    exact ⟨b, fun k hk D a => .redLit (hb k hk D a) hs⟩
  | natSucc _ hk' hw ih =>
    obtain ⟨b, hb⟩ := ih
    exact ⟨b, fun k hk D a => .natSucc (hb k hk D a) hk' hw⟩

/-- **Linked cells lift to a further designation** at every level from some
bound on. -/
theorem CellsLinked.lift {W : World} {Δ arg m} {σ σ' : CEnv} {B : Nat} (h : CellsLinked W Δ arg m σ σ' B) :
    ∃ b, ∀ k, b ≤ k → ∀ D a, CellsLinked W Δ (desigSet arg k D a) m σ σ' B := by
  have ih : ∀ i c₀ c₀', m i → σ.cell i = some c₀ → σ'.cell i = some c₀' →
      ∃ k', k' ≤ B ∧ Prov.Liftable W Δ arg c₀ c₀' k' := fun i c₀ c₀' hm h₀ h₀' => by
    obtain ⟨k', hk', hp⟩ := h.2.2 i c₀ c₀' hm h₀ h₀'
    exact ⟨k', hk', hp.lift⟩
  obtain ⟨b, hb⟩ := uniform_bound (Q := fun i k => ∀ D a c₀ c₀', m i → σ.cell i = some c₀ →
      σ'.cell i = some c₀' → ∃ k', k' ≤ B ∧ Prov W Δ (desigSet arg k D a) c₀ c₀' k') σ.cells.length
    (P := fun i => ∃ c₀ c₀', m i ∧ σ.cell i = some c₀ ∧ σ'.cell i = some c₀')
    (fun i ⟨_, _, _, h₀, _⟩ => CEnv.cell_lt h₀)
    (fun i ⟨c₀, c₀', hm, h₀, h₀'⟩ => by
      obtain ⟨k', hk', b, hb⟩ := ih i c₀ c₀' hm h₀ h₀'
      refine ⟨b, fun k hk D a c₁ c₁' _ h₁ h₁' => ?_⟩
      rw [h₀] at h₁; rw [h₀'] at h₁'; cases h₁; cases h₁'
      exact ⟨k', hk', hb k hk D a⟩)
  exact ⟨b, fun k hk D a => ⟨h.1, h.2.1, fun i c₀ c₀' hm h₀ h₀' =>
    hb i ⟨c₀, c₀', hm, h₀, h₀'⟩ k hk D a c₀ c₀' hm h₀ h₀'⟩⟩

end Kernel.Proof.Nbe
