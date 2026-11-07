import Proof.Nbe.Bodies

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- Changing the recursion budget counter preserves the evaluator invariant. -/
theorem Inv.setDepthBT {W G Δ names} {en : nbe.Engine} (h : Inv W G Δ names en)
    (depth : Std.U32) : Inv W G Δ names { en with depth } := by
  refine ⟨⟨h.frame.depth, h.frame.scope, h.frame.params, h.frame.context,
    h.frame.locals, h.frame.created⟩, h.current, h.scope, ?_, h.store, h.cache, h.handles⟩
  refine ⟨h.world.nameKeys, ?_, h.world.levels, h.world.decls, h.world.installer,
    h.world.known, h.world.natOp, h.world.authorized⟩
  intro view e n hv hn
  cases Result.ok_injective hv
  exact h.world.terms _ e n rfl hn

/-- The recursion guard preserves any engine postcondition supplied by its
callback and preserves the invariant when the recursion budget is exhausted. -/
theorem guarded_postBT {α C : Type} {W G Δ names} {self : nbe.Engine} {c : C}
    {inst : core.ops.function.FnOnce C nbe.Engine
      (core.result.Result α error_ast.Error × nbe.Engine)}
    {out : core.result.Result α error_ast.Error × nbe.Engine}
    {Q : Ctx → Ghost → Rd → α → Prop} (hinv : Inv W G Δ names self)
    (h : nbe.Engine.guarded inst self c = ok out)
    (hcall : ∀ depth out, inst.call_once c { self with depth } = ok out →
      EnginePost W names G Δ self out Q) :
    EnginePost W names G Δ self out Q := by
  unfold nbe.Engine.guarded at h
  obtain ⟨depth, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨depth', _, h⟩ := bind_eq_ok h
    obtain ⟨message, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ,
      hinv.setDepthBT depth', StoreExtends.refl _, fun _ h => by cases h⟩
  · obtain ⟨⟨r, en⟩, hc, h⟩ := bind_eq_ok h
    obtain ⟨G', Δ', hg, hfg, hinv', hs, hq⟩ := hcall depth (r, en) hc
    obtain ⟨depth', _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨G', Δ', hg, hfg, hinv'.setDepthBT depth', hs, hq⟩

end Kernel.Proof.Nbe
