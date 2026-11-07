import Proof.Nbe.InferConstBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Inference follows the syntax-directed rules and replays or inserts only
the cache evidence justified by the requested checking grade and scope. -/
theorem infer_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hlocal : LocalLookupBT W names fs) (himport : ImportLevelBT W names)
    (hsubstLevel : SubstLevelBT W names) (hallowed : LevelAllowedBT W names)
    (huniv : UniverseConstructorsBT W names) (hsort : SortValueBT W names)
    (hknown : KnownConstantBT W names) (hnamed : NamedEmptyBT W names)
    (hliteral : StringLiteralBT W names) (hlevels : ConstLevelsBT W names)
    (hsubstList : SubstListBT W names) (hcheck : CheckConstantBT W names)
    (hkey : KeyEnvBT W names) (hfree : HasFreeBT W names)
    (hscope : ScopeIndependentInferBT W names) (hagree : InferAgreementBT W)
    (hbound : EnvAllocationBoundsBT W names) :
    Contract.infer W names (Proof.Core.body fs) := by
  intro self check env e out h G Δ σ hi he hb hu
  dsimp only [Proof.Core.infer, Proof.Core.body] at h
  obtain ⟨view, hv, h⟩ := bind_eq_ok h
  obtain ⟨node, hn, h⟩ := bind_eq_ok h
  have hwn := hi.world.terms view e node hv hn
  cases node with
  | Bound i => exact inferBound_specBT ih h hi hv hwn he hb hu
  | Free i => exact inferFree_specBT ih hlocal h hi hwn he hb hu
  | «Sort» j => exact inferSort_specBT (fs := fs) himport hsubstLevel hallowed huniv hsort h hi hwn he hb hu
  | Const n tus => exact inferConst_specBT ih hlevels hsubstList hcheck hbound h hi hwn he hb hu
  | Nat n => exact inferNat_specBT (fs := fs) hknown hnamed h hi hv hwn he hb hu
  | Str s => exact inferStr_specBT ih hliteral h hi hwn he hb hu
  | App f a => exact inferCached_specBT ih hkey hfree hscope hagree hbound h hi hv he hb hu
  | Lam dom body => exact inferCached_specBT ih hkey hfree hscope hagree hbound h hi hv he hb hu
  | Pi dom body => exact inferCached_specBT ih hkey hfree hscope hagree hbound h hi hv he hb hu
  | Let ty value body => exact inferCached_specBT ih hkey hfree hscope hagree hbound h hi hv he hb hu
  | Proj n i s => exact inferCached_specBT ih hkey hfree hscope hagree hbound h hi hv he hb hu

end Kernel.Proof.Nbe
