import Proof.Nbe.SemanticSpec
import Proof.Nbe.Provenance

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory
namespace Kernel.Proof.Nbe

/-- Either orientation of conversion implies the same semantic equality. -/
theorem ConvSound.either {V : Type u} [ConLeche.SetTheory V] {W} {R : Reading V}
    (sound : ConvSound W R) {Δ θ a b x y}
    (world : SemWorld W R) (frame : FrameSat W R Δ θ)
    (la : LeafSat W R Δ θ a) (lb : LeafSat W R Δ θ b)
    (ga : ValGraded W R Δ θ a) (gb : ValGraded W R Δ θ b)
    (da : ValDenotes W R Δ θ a x) (db : ValDenotes W R Δ θ b y)
    (h : ConvD W Δ a b ∨ ConvD W Δ b a) (hx : x ≠ pt) (hy : y ≠ pt) : x = y := by
  rcases h with h | h
  · exact sound Δ θ a b x y world frame la lb ga gb da db h hx hy
  · exact (sound Δ θ b a y x world frame lb la gb ga db da h hy hx).symm

/-- A sized conversion in either orientation gives a join at the same evidence bound. -/
theorem PiJoinB.of_either {W Δ arg cert a b s B}
    (ha : cert a) (hb : cert b)
    (h : DerivesS W Δ (.conv a b) s ∨ DerivesS W Δ (.conv b a) s) (hs : s ≤ B) :
    PiJoinB W Δ arg cert a b B := by
  rcases h with h | h
  · exact .conv ha hb h hs
  · exact .symm (.conv hb ha h hs)

end Kernel.Proof.Nbe
