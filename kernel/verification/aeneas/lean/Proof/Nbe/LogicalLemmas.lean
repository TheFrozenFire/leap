import Proof.Nbe.LogicalRelation
import Proof.Nbe.SemanticLeaf

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Lemmas of the logical relation: unfolding, sorts, universes -/

universe v

variable {V : Type v} [SetTheory V]

theorem El.zero {K : Twin V} {T₀ T₁ v₀ v₁ x} :
    El 0 K T₀ T₁ v₀ v₁ x ↔ K.l.Base v₀ x ∧ K.r.Base v₁ x := by
  rw [El]

theorem TyOK.zero {K : Twin V} {T₀ T₁ X} :
    TyOK 0 K T₀ T₁ X ↔ K.l.Base T₀ X ∧ K.r.Base T₁ X := by
  rw [TyOK]

/-- Related values denote on both sides. -/
theorem El.base {K : Twin V} : ∀ {n T₀ T₁ v₀ v₁ x}, El n K T₀ T₁ v₀ v₁ x →
    K.l.Base v₀ x ∧ K.r.Base v₁ x
  | 0, _, _, _, _, _, h => El.zero.mp h
  | _ + 1, _, _, _, _, _, h => by rw [El] at h; exact ⟨h.1, h.2.1⟩

/-- A type pair's codes denote its carrier. -/
theorem TyOK.base {K : Twin V} : ∀ {n T₀ T₁ X}, TyOK n K T₀ T₁ X →
    K.l.Base T₀ X ∧ K.r.Base T₁ X
  | 0, _, _, _, h => TyOK.zero.mp h
  | _ + 1, _, _, _, h => by rw [TyOK] at h; exact ⟨h.1, h.2.1⟩

omit [SetTheory V] in
theorem not_rigidHeaded_sort {u : Lvl} : ¬ (CVal.sort u).RigidHeaded := by
  rintro ⟨_, _, _, h⟩; cases h

omit [SetTheory V] in
theorem Twin.covers_sort {K : Twin V} {u} : K.Covers (.sort u) := by
  intro _ _ _ h; cases h

omit [SetTheory V] in
theorem Twin.covers_pi {K : Twin V} {d σ b} : K.Covers (.pi d σ b) := by
  intro _ _ _ h; cases h

omit [SetTheory V] in
theorem Twin.not_readL_of_not_rigid {K : Twin V} {c r k} (h : ¬ c.RigidHeaded) :
    ¬ K.ReadL c r k := by
  rintro ⟨k, D, es, e, rfl, -⟩; exact h ⟨k, D, es, rfl⟩

omit [SetTheory V] in
theorem Twin.not_readR_of_not_rigid {K : Twin V} {c r k} (h : ¬ c.RigidHeaded) :
    ¬ K.ReadR c r k := by
  rintro ⟨k, D, es, e, rfl, -⟩; exact h ⟨k, D, es, rfl⟩

/-- A sort code denotes its universe, is graded and has satisfied leaves. -/
theorem Side.base_sort (s : Side V) (u : Lvl) : s.Base (.sort u) (univ (u s.θ.φ)) :=
  ⟨.sort, .gSort, ls_sort⟩

/-- **Sorts are types**: two sort codes of one level form a type pair, with the
universe as carrier. -/
theorem tyOK_sort {K : Twin V} {u₀ u₁ : Lvl} (h : u₀ K.l.θ.φ = u₁ K.r.θ.φ) :
    ∀ n, TyOK n K (.sort u₀) (.sort u₁) (univ (u₀ K.l.θ.φ))
  | 0 => TyOK.zero.mpr ⟨K.l.base_sort u₀, h ▸ K.r.base_sort u₁⟩
  | n + 1 => by
    rw [TyOK]
    refine ⟨K.l.base_sort u₀, h ▸ K.r.base_sort u₁, Twin.covers_sort, Twin.covers_sort,
      fun _ _ hr => absurd hr (Twin.not_readL_of_not_rigid not_rigidHeaded_sort),
      fun _ _ hr => absurd hr (Twin.not_readR_of_not_rigid not_rigidHeaded_sort),
      fun _ _ => ⟨IsTy_univ _, Or.inl ⟨_, _, rfl, rfl⟩, ?_, fun h => by simp [IsPi] at h,
        fun h => by rcases h with h | h <;> simp [CVal.IsNeutral] at h,
        fun h => by simp [CVal.IsNeutral] at h⟩⟩
    rintro _ _ ⟨⟩ ⟨⟩; exact h

/-- **A universe element is a type pair** of its carrier, at the same index:
the candidate a universe element represents is its pair of codes, also when a
side is a covered rigid variable read through the correspondence. -/
theorem El.sort_tyOK {K : Twin V} {u₀ u₁ : Lvl} : ∀ n {v₀ v₁ x},
    El n K (.sort u₀) (.sort u₁) v₀ v₁ x → TyOK n K v₀ v₁ x
  | 0, _, _, _, h => TyOK.zero.mpr (El.zero.mp h)
  | n + 1, v₀, v₁, x, h => by
    have h' := h
    rw [El] at h'
    obtain ⟨hb₀, hb₁, -, -, hc₀, hc₁, -, -, hr₀, hr₁, hbr⟩ := h'
    by_cases hn : ¬ v₀.RigidHeaded ∧ ¬ v₁.RigidHeaded
    · exact (hbr not_rigidHeaded_sort not_rigidHeaded_sort hn.1 hn.2).2.1 _ _ rfl rfl |>.2.2
    · rw [TyOK]
      refine ⟨hb₀, hb₁, hc₀, hc₁, fun T c hT hc => ?_, fun T c hT hc => ?_,
        fun h₀ h₁ => absurd ⟨h₀, h₁⟩ hn⟩
      · exact El.sort_tyOK (n - c) (hr₀ T c hT hc)
      · exact El.sort_tyOK (n - c) (hr₁ T c hT hc)
  termination_by n => n
  decreasing_by all_goals omega

end Kernel.Proof.Nbe
