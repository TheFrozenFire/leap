import Proof.Nbe.InferConstBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Inference follows the syntax-directed rules and replays or inserts only
the cache evidence justified by the requested checking grade and scope. -/
theorem infer_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (closurePrefix : InferFootprintContract W names (fun self check env e =>
      Proof.Core.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once fs (check, env, e) self))
    (himport : ImportLevelBT W names)
    (hsubstLevel : SubstLevelBT W names)
    (hnamed : NamedEmptyBT W names)
    (hliteral : StringLiteralBT W names) (hlevels : ConstLevelsBT W names)
    (hsubstList : SubstListBT W names)
    (hkey : KeyEnvBT W names)
    (hscope : ScopeIndependentInferBT W names) (hagree : InferAgreementBT W)
    :
    Contract.infer W names (Proof.Core.body fs) := by
  intro self check env e out h G Δ σ hi he hb hu hterms
  dsimp only [Proof.Core.infer, Proof.Core.body] at h
  obtain ⟨view, hv, h⟩ := bind_eq_ok h
  obtain ⟨node, hn, h⟩ := bind_eq_ok h
  have hwn := hi.world.terms view e node hv hn
  cases node with
  | Bound i => exact inferBound_specBT ih h hi hv hwn he hb hu
  | Free i => exact inferFree_specBT ih h hi hwn he hb hu
  | «Sort» j => exact inferSort_specBT (fs := fs) himport hsubstLevel h hi hwn he hb hu
  | Const n tus => exact inferConst_specBT ih hlevels hsubstList h hi hwn he hb hu
  | Nat n => exact inferNat_specBT (fs := fs) hnamed h hi hv hwn he hb hu
  | Str s => exact inferStr_specBT ih hliteral h hi hwn he hb hu
  | App f a => exact inferCached_specBT ih closurePrefix hkey hscope hagree (NeedsBE.termIndexBelowMax_of_inv hi e _ hwn) h hi hv he hb hu hterms
  | Lam dom body => exact inferCached_specBT ih closurePrefix hkey hscope hagree (NeedsBE.termIndexBelowMax_of_inv hi e _ hwn) h hi hv he hb hu hterms
  | Pi dom body => exact inferCached_specBT ih closurePrefix hkey hscope hagree (NeedsBE.termIndexBelowMax_of_inv hi e _ hwn) h hi hv he hb hu hterms
  | Let ty value body => exact inferCached_specBT ih closurePrefix hkey hscope hagree (NeedsBE.termIndexBelowMax_of_inv hi e _ hwn) h hi hv he hb hu hterms
  | Proj n i s => exact inferCached_specBT ih closurePrefix hkey hscope hagree (NeedsBE.termIndexBelowMax_of_inv hi e _ hwn) h hi hv he hb hu hterms

end Kernel.Proof.Nbe
