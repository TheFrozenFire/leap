import Proof.Nbe.FragmentObligations

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Full inference at instances of the support order, rule by rule

Each case proves `InferSoundT`'s conclusion for one inference rule, from the
claims strictly below the instance its consumer supplies.
- **a sort** (`InferSoundT.sort_case`): the inferred type is the next
  universe, which is not a λ type, so its descriptor is the atom; a sort
  term denotes its universe, a member of the next one. -/

universe v

variable {V : Type v} [SetTheory V] {W : World} {tr : Trace}

/-- A sort's inference, possibly in another checking scope, returns the next
universe of its level under the captures. -/
theorem DerivesT.inferSort_inv {Δ g σ e j τ n} (hn : W.node e = some (.Sort j))
    (h : DerivesT W tr Δ (.infer g σ e τ) n) :
    ∃ u, W.level j = some u ∧ τ = .sort (u.under σ).succ := by
  cases h with
  | inferSort hn' hl _ hτ _ => rw [hn] at hn'; cases hn'; exact ⟨_, hl, hτ⟩
  | ioOfFull h' _ =>
    cases h' with
    | inferSort hn' hl _ hτ _ => rw [hn] at hn'; cases hn'; exact ⟨_, hl, hτ⟩
    | _ => simp_all
  | _ => simp_all

/-- **`InferSoundT` at a sort.** -/
theorem InferSoundT.sort_case {R : Reading V} {Δ : Ctx} {θ : Valuation V} {history σ e τ ρ n j}
    (hSW : SemWorld history W R) (hn : W.node e = some (.Sort j))
    (hd : DerivesT W tr Δ (.infer .full σ e τ) n) :
    ∃ κ Sκ, TypeObsT W tr Δ τ κ Sκ ∧ tr.supp Sκ ⊆ tr.supp {n} ∧ (∃ T, ViewDen W R Δ κ θ τ T) ∧
      ∀ y, TermDen R (σ.subst θ.φ) (θ.free Δ) ρ e y →
        TermWD R (σ.subst θ.φ) (θ.free Δ) ρ e ∧ ∀ T, ViewDen W R Δ κ θ τ T → IOMem T y := by
  obtain ⟨u, hl, rfl⟩ := hd.inferSort_inv hn
  refine ⟨.atom, ∅, .atom (by simp [CVal.IsLamType]), by simp [Trace.supp], ⟨_, .atom .sort⟩,
    fun y hy => ⟨?_, fun T hT => ?_⟩⟩
  · obtain ⟨E, hE, -⟩ := hy
    refine ⟨E, hE, ?_⟩
    rw [hSW.reads.nodes] at hn
    cases hE <;> simp_all
    exact .sort
  · cases hT with
    | atom hx =>
      rw [ValDenotes.sort_inv hx, hy.sort_inv hSW.reads hn hl]
      exact ⟨IsTy_univ _, univ_mem_univ _⟩

end Kernel.Proof.Nbe
