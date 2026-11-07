import Proof.Nbe.InferLetBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Compound inference follows the application, binder, let and projection
rules at the requested checking grade. -/
theorem infer_compound_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hpush : PushLamTypeBT W names)
    (hlam : UnderInferLamBT W names fs) (hpi : UnderInferPiBT W names fs)
    (huniv : UniverseConstructorsBT W names) (hsort : SortValueBT W names) :
    Contract.infer_compound W names (Proof.Core.body fs) := by
  intro self check env e out h G Δ σ hi he hb hu hterms
  dsimp only [Proof.Core.infer_compound, Proof.Core.body] at h
  obtain ⟨view, hv, h⟩ := bind_eq_ok h
  obtain ⟨node, hn, h⟩ := bind_eq_ok h
  have hwn := hi.world.terms view e node hv hn
  cases node with
  | App f a => exact inferApp_specBT ih h hi hv he hb hu hterms
  | Lam dom body => exact inferLam_specBT ih hpush hlam h hi hwn he hb hu hterms
  | Pi dom body => exact inferPi_specBT ih huniv hsort hpi h hi hwn he hb hu hterms
  | Let ty value body => exact inferLet_specBT ih h hi hwn he hb hu hterms
  | Proj n i s => exact inferProj_specBT ih h hi hwn he hb hu hterms
  | Bound i => simp at h
  | Free i => simp at h
  | «Sort» l => simp at h
  | Const n ls => simp at h
  | Nat n => simp at h
  | Str s => simp at h

end Kernel.Proof.Nbe
