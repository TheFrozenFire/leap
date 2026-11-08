import Proof.Nbe.Provenance
import Proof.Nbe.SizedInversion

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # Cases of the simulation

`Prov.sameOcc_of_links` builds a `sameOcc` link from per-cell links bounded by
`n`. `beta_beta`: two supplied β applications of linked closures to linked
arguments give linked results. The closures' λ correspondence comes from
`LamSim` at the closures' own evidence; the result's evidence, the bound on the
cell links plus both body evaluations, is strictly below the parent's budget
`max nF nx + s₁ + s₂`. -/

theorem Ctx.rescope_self (Δ : Ctx) : Δ.rescope Δ.params Δ.scope = Δ := rfl

open Classical in
/-- A `sameOcc` link from per-cell links bounded by `n`, for evaluations in
rescopings of the frame. -/
theorem Prov.sameOcc_of_links_rescope {W : World} {Δ arg} {σ σ' : CEnv} {e c c' s s' n ps sc ps' sc'}
    (hs : σ.subst = σ'.subst) (hsupp : ∀ i, Mentions W e i → ((σ.cell i).isSome ↔ (σ'.cell i).isSome))
    (hl : ∀ i c₀ c₀', Mentions W e i → σ.cell i = some c₀ → σ'.cell i = some c₀' →
      ∃ k, k ≤ n ∧ Prov W Δ arg c₀ c₀' k)
    (he : DerivesS W (Δ.rescope ps sc) (.eval σ e c) s)
    (he' : DerivesS W (Δ.rescope ps' sc') (.eval σ' e c') s') :
    Prov W Δ arg c c' (n + s + s') := by
  let P : Nat → Nat → Prop := fun i k => k ≤ n ∧ ∀ c₀ c₀', Mentions W e i → σ.cell i = some c₀ →
    σ'.cell i = some c₀' → Prov W Δ arg c₀ c₀' k
  let sz : Nat → Nat := fun i => if h : ∃ k, P i k then choose h else 0
  have hP : ∀ i, (∃ k, P i k) → P i (sz i) := fun i h => by
    simp only [sz, dif_pos h]; exact choose_spec h
  refine .sameOcc (sz := sz) hs hsupp (fun i c₀ c₀' hm h₀ h₀' => ?_) (fun i => ?_) he he'
  · obtain ⟨k, hk, hp⟩ := hl i c₀ c₀' hm h₀ h₀'
    have hex : ∃ k, P i k := ⟨k, hk, fun a a' _ ha ha' => by
      rw [h₀] at ha; rw [h₀'] at ha'; cases ha; cases ha'; exact hp⟩
    exact (hP i hex).2 c₀ c₀' hm h₀ h₀'
  · by_cases h : ∃ k, P i k
    · exact (hP i h).1
    · simp only [sz, dif_neg h]; exact Nat.zero_le _

/-- A `sameOcc` link from per-cell links bounded by `n`. -/
theorem Prov.sameOcc_of_links {W : World} {Δ arg} {σ σ' : CEnv} {e c c' s s' n}
    (hs : σ.subst = σ'.subst) (hsupp : ∀ i, Mentions W e i → ((σ.cell i).isSome ↔ (σ'.cell i).isSome))
    (hl : ∀ i c₀ c₀', Mentions W e i → σ.cell i = some c₀ → σ'.cell i = some c₀' →
      ∃ k, k ≤ n ∧ Prov W Δ arg c₀ c₀' k)
    (he : DerivesS W Δ (.eval σ e c) s) (he' : DerivesS W Δ (.eval σ' e c') s') :
    Prov W Δ arg c c' (n + s + s') :=
  Prov.sameOcc_of_links_rescope (ps := Δ.params) (sc := Δ.scope) (ps' := Δ.params) (sc' := Δ.scope)
    hs hsupp hl he he'

/-- The β rule is the only one applying a closure. -/
theorem DerivesS.apply_lam_inv {W : World} {Δ d σ b a r s} (h : DerivesS W Δ (.apply (.lam d σ b) a r) s) :
    ∃ s₁, DerivesS W Δ (.eval (σ.push a) b r) s₁ ∧ s = s₁ + 1 := by
  rcases h.apply_inv with ⟨d', σ', b', a', r', s₁, he, rfl, rfl, rfl, hb⟩ | h' | h'
  · cases he; exact ⟨s₁, hb, rfl⟩
  · obtain ⟨_, _, _, he, -⟩ := h'; cases he
  · obtain ⟨_, _, _, he, -⟩ := h'; cases he

/-- **β against β**: two supplied applications of linked closures to linked
arguments give linked results, with evidence strictly below the parent budget
`max nF nx + s₁ + s₂`. -/
theorem beta_beta {W : World} {Δ arg N} (hlam : LamSim W Δ arg N) {F₁ F₂ x₁ x₂ r₁ r₂ nF nx s₁ s₂}
    (hF : Prov W Δ arg F₁ F₂ nF) (hl₁ : IsLam F₁) (hN : nF < N)
    (hx : Prov W Δ arg x₁ x₂ nx)
    (h₁ : DerivesS W Δ (.apply F₁ x₁ r₁) s₁) (h₂ : DerivesS W Δ (.apply F₂ x₂ r₂) s₂) :
    ∃ n', Prov W Δ arg r₁ r₂ n' ∧ n' < max nF nx + s₁ + s₂ := by
  obtain ⟨d, σ, σ', b, rfl, rfl, hs, hsupp, hcells⟩ := hlam F₁ F₂ nF hF hl₁ hN
  obtain ⟨t₁, he₁, rfl⟩ := h₁.apply_lam_inv
  obtain ⟨t₂, he₂, rfl⟩ := h₂.apply_lam_inv
  refine ⟨max nx nF + t₁ + t₂, Prov.sameOcc_of_links (σ := σ.push x₁) (σ' := σ'.push x₂)
    (n := max nx nF) (by simpa using hs) (fun i hm => ?_)
    (fun i c₀ c₀' hm h₀ h₀' => ?_) he₁ he₂, by omega⟩
  · cases i with
    | zero => simp
    | succ i => simpa using hsupp i (Or.inr hm)
  · cases i with
    | zero =>
      simp only [CEnv.cell_push_zero, Option.some.injEq] at h₀ h₀'
      subst h₀ h₀'
      exact ⟨nx, Nat.le_max_left _ _, hx⟩
    | succ i =>
      simp only [CEnv.cell_push_succ] at h₀ h₀'
      obtain ⟨k, hk, hp⟩ := hcells i c₀ c₀' (Or.inr hm) h₀ h₀'
      exact ⟨k, Nat.le_trans hk (Nat.le_max_right _ _), hp⟩

end Kernel.Proof.Nbe
