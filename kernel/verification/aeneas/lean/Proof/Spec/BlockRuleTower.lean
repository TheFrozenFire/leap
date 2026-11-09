import Proof.Spec.BlockRuleCalls

open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.ModelConstruction
open Semantics ConLeche.Term ConLeche.Verify

universe v
variable {V : Type v} [SetTheory V]

/-- Dropping a block of `K` frame values below the `c` innermost ones. -/
theorem shiftE_consList_drop {ys A B : List V} {c K : Nat} (hys : ys.length = c) (hB : B.length = K)
    (ρ : Nat → V) : shiftE K c (consList ys (consList (A ++ B) ρ)) = consList ys (consList A ρ) := by
  funext n
  simp only [shiftE]
  split
  · rw [consList_getD_of_lt _ _ _ (by omega), consList_getD_of_lt _ _ _ (by omega)]
  · rename_i hn
    rw [show n + K = (n - c + K) + ys.length by omega, consList_apply_add, consList_append,
      ← hB, consList_apply_add, show n = (n - c) + ys.length by omega, consList_apply_add]
    congr 1; omega

/-- **λ-towers over domains reading alike level by level agree**: when, at every values fitting the first tower's earlier domains, the two towers' next domains read alike, and the bodies agree at every full fitting spine. -/
theorem lamTowerA_congr_dom : ∀ (Ds₁ Ds₂ : List Term) (σ₁ σ₂ : Nat → V) (acc : List V)
    (g₁ g₂ : List V → (Nat → V) → V), Ds₁.length = Ds₂.length →
    (∀ zs : List V, SpineFit σ₁ (Ds₁.take zs.length) zs →
      Ds₁[zs.length]?.map (interp V (consList zs σ₁)) = Ds₂[zs.length]?.map (interp V (consList zs σ₂))) →
    (∀ zs, SpineFit σ₁ Ds₁ zs → g₁ (acc ++ zs) (consList zs σ₁) = g₂ (acc ++ zs) (consList zs σ₂)) →
    lamTowerA σ₁ acc Ds₁ g₁ = lamTowerA σ₂ acc Ds₂ g₂
  | [], [], _, _, acc, g₁, g₂, _, _, hg => by simpa [lamTowerA] using hg [] trivial
  | D₁ :: Ds₁, D₂ :: Ds₂, σ₁, σ₂, acc, g₁, g₂, hlen, hdom, hg => by
    simp only [lamTowerA]
    have h0 : interp V σ₁ D₁ = interp V σ₂ D₂ := by simpa using hdom [] trivial
    rw [h0]
    refine lamV_congr fun x hx => lamTowerA_congr_dom Ds₁ Ds₂ (cons x σ₁) (cons x σ₂) (acc ++ [x]) g₁ g₂
      (by simpa using hlen) (fun zs hzs => ?_) (fun zs hzs => ?_)
    · have h := hdom (x :: zs) ⟨by rw [h0]; exact hx, by simpa using hzs⟩
      simpa [consList_cons] using h
    · have h := hg (x :: zs) ⟨by rw [h0]; exact hx, hzs⟩
      simpa [consList_cons] using h
  | [], _ :: _, _, _, _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, _, hlen, _, _ => by simp at hlen

end Kernel.Proof.ModelConstruction
