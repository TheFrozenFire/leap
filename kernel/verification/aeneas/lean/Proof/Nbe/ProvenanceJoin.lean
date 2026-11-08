import Proof.Nbe.ProvenanceInfer
import Proof.Nbe.ProvenanceViews

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Interpreting a join

A join (`PiJoinB`) records, on each edge, a full comparison or reduction of
certified codes within its evidence bound. Its interpretation composes the
edges' semantic equalities: a Π correspondence by the provenance
interpretation, a conversion by conversion soundness, a reduction by
reduction soundness, each for evidence below the measure, and an intermediate
code by its certified denotation (`JoinSound`). The joined codes then have
equal denotations (`PiJoinB.den_eq`), so a function in one Π type is in the
other, and its applications lie in the other's instantiated codomains
(`PiJoinB.instantiated_contract`). No Π-injectivity is used. A conversion edge
between Π-like codes also links their domains (`conv_linked`). -/

universe v

variable {V : Type v} [SetTheory V]

/-- A conversion of two Π-like codes compares their domains. -/
theorem conv_linked {W : World} {Δ x y s} (h : DerivesS W Δ (.conv x y) s) (hx : IsPi x)
    (hy : IsPi y) : PiLinked W Δ x y :=
  h.derives.piCompare hx hy

/-- **Soundness of a join's edges below measure `N`**, at a reading and a
valuation: the provenance interpretation of Π correspondences, conversion
soundness and reduction soundness for supplied derivations below `N` between
certified codes (con-leche's `DefEqSem` and `RedSem`, the joint induction's
conclusions at smaller measure), and the denotation of certified codes. -/
structure JoinSound (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V)
    (arg : Nat → CVal → Option CVal) (cert : CVal → Prop) (N : Nat) : Prop where
  corr : ∀ P P' B X X', cert P → cert P' → PiCorrB W Δ arg P P' B → B < N →
    ValDenotes W R Δ θ P X → ValDenotes W R Δ θ P' X' → X = X'
  conv : ∀ x y s X Y, cert x → cert y → DerivesS W Δ (.conv x y) s → s < N →
    ValDenotes W R Δ θ x X → ValDenotes W R Δ θ y Y → X = Y
  red : ∀ x y s X Y, cert x → cert y → DerivesS W Δ (.whnf x y) s → s < N →
    ValDenotes W R Δ θ x X → ValDenotes W R Δ θ y Y → X = Y
  denotes : ∀ x, cert x → ∃ X, ValDenotes W R Δ θ x X

/-- **Joined codes have equal denotations.** -/
theorem PiJoinB.den_eq {W : World} {R : Reading V} {Δ θ arg cert N} (hs : JoinSound W R Δ θ arg cert N)
    {x y B} (h : PiJoinB W Δ arg cert x y B) (hB : B < N) :
    ∀ X Y, ValDenotes W R Δ θ x X → ValDenotes W R Δ θ y Y → X = Y := by
  induction h with
  | corr hc hc' h => exact fun X Y hX hY => hs.corr _ _ _ _ _ hc hc' h hB hX hY
  | conv hc hc' h hle => exact fun X Y hX hY => hs.conv _ _ _ _ _ hc hc' h (by omega) hX hY
  | red hc hc' h hle => exact fun X Y hX hY => hs.red _ _ _ _ _ hc hc' h (by omega) hX hY
  | symm _ ih => exact fun X Y hX hY => (ih hB Y X hY hX).symm
  | trans h₁ _ ih₁ ih₂ =>
    intro X Z hX hZ
    obtain ⟨Y, hY⟩ := hs.denotes _ h₁.certified.2
    exact (ih₁ hB X Y hX hY).trans (ih₂ hB Y Z hY hZ)

/-- **A return contract transports through a join**: a function in the
denotation of one joined Π type is in the other's, and its application to any
element of the other's domain lies in the other's codomain at that element. -/
theorem PiJoinB.instantiated_contract {W : World} {R : Reading V} {Δ θ arg cert N}
    (hs : JoinSound W R Δ θ arg cert N) {P P' B D F D' F' f} (h : PiJoinB W Δ arg cert P P' B)
    (hB : B < N) (hP : ValDenotes W R Δ θ P (piV D F)) (hP' : ValDenotes W R Δ θ P' (piV D' F'))
    (hf : f ∈ˢ piV D F) : ∀ a, a ∈ˢ D' → app f a ∈ˢ F' a := by
  rw [h.den_eq hs hB _ _ hP hP'] at hf
  exact fun a ha => app_mem_piV hf ha

end Kernel.Proof.Nbe
