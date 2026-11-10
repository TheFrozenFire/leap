import Proof.Nbe.ProvenanceInfer
import Proof.Nbe.ProvenanceViews

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Interpreting a join

A join with its endpoints' certificates (`PiJoinV`) is interpreted edge by
edge (`JoinSoundV`, `PiJoinV.den_eq`): the joined codes mean equally through
their certificates, so a function in one Π type is in the other, and its
applications lie in the other's instantiated codomains
(`PiJoinV.instantiated_contract`). No Π-injectivity is used. A conversion
between Π-like codes also links their domains (`conv_linked`). -/

universe v

variable {V : Type v} [SetTheory V]

/-- A conversion of two Π-like codes compares their domains. -/
theorem conv_linked {W : World} {Δ x y s} (h : DerivesS W Δ (.conv x y) s) (hx : IsPi x)
    (hy : IsPi y) : PiLinked W Δ x y :=
  h.derives.piCompare hx hy

/-- **A return contract transports through a join**: a function in the
meaning of one joined Π type is in the other's, and its application to any
element of the other's domain lies in the other's codomain at that element. -/
theorem PiJoinV.instantiated_contract {W : World} {R : Reading V} {Δ θ arg cert N}
    (hs : JoinSoundV W R Δ θ arg cert N) {P P' κ κ' B D F D' F' f} (h : PiJoinV W Δ arg cert P P' κ κ' B)
    (hB : B < N) (hP : Interp W R Δ κ θ P (piV D F)) (hP' : Interp W R Δ κ' θ P' (piV D' F'))
    (hf : f ∈ˢ piV D F) : ∀ a, a ∈ˢ D' → app f a ∈ˢ F' a := by
  rw [h.den_eq hs hB _ _ hP hP'] at hf
  exact fun a ha => app_mem_piV hf ha

end Kernel.Proof.Nbe
