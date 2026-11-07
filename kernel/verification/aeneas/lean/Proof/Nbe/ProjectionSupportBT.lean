import Proof.Nbe.TypingSpineLoopBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1048576

/-- Projection-field evidence persists when local declarations grow. -/
theorem ProjectionFieldsBT.locals_mono {W Δ Δ' S n prop f i tc D}
    (h : ProjectionFieldsBT W Δ S n prop f i tc D) (hf : FrameExtends Δ Δ') :
    ProjectionFieldsBT W Δ' S n prop f i tc D := by
  obtain ⟨T, U, P, hm, hfields, hw, hpi, hd, hg⟩ := h
  exact ⟨T, U, P, hm.locals_mono hf, hfields.locals_mono hf, hw.locals_mono hf, hpi,
    hd.locals_mono hf, hg.locals_mono hf⟩

/-- Parameter-instantiation evidence persists when local declarations grow. -/
theorem ProjectionParamsBT.locals_mono {W Δ Δ' S n prop As i tc D}
    (h : ProjectionParamsBT W Δ S n prop As i tc D) (hf : FrameExtends Δ Δ') :
    ProjectionParamsBT W Δ' S n prop As i tc D := by
  obtain ⟨T, U, hm, hi, hp⟩ := h
  exact ⟨T, U, hm.locals_mono hf, hi.locals_mono hf, hp.locals_mono hf⟩

/-- A field's conditional Prop check preserves errors and records its complete guard. -/
noncomputable def projectionGuardBT (fs : Proof.Core.Functions) (self : nbe.Engine)
    (dom : nbe.V) (prop : Bool) (message : Str) :
    Result (core.result.Result Unit error_ast.Error × nbe.Engine) :=
  if prop then do
    let (r, en) ← Proof.Core.is_prop_type fs self dom
    match r with
    | .Ok b =>
      if b then ok (.Ok (), en)
      else
        let err ← core.convert.IntoFrom.into error_ast.Error.Insts.CoreConvertFromShared0Str message
        ok (.Err err, en)
    | .Err err => ok (.Err err, en)
  else ok (.Ok (), self)

/-- A successful projection guard performs exactly the selected proposition test. -/
theorem projectionGuard_specBT {W names fs} (ih : CoreSpec W names fs)
    {self dom prop message out G Δ D key o}
    (h : projectionGuardBT fs self dom prop message = ok out)
    (hi : Inv W G Δ names self) (hd : ReadsVal (Rd.ofEngine names self) dom D)
    (hsc : ScopedBy key D) (ho : (G.handles.val dom).Refines o)
    (hk : key Δ.depth) (hu : o.Allows Δ) :
    EnginePost W names G Δ self out (fun Δ' G' _ _ =>
      AtOrigin G' o Δ' (fun Δ'' => Derives W Δ'' (.propGuard prop D))) := by
  unfold projectionGuardBT at h
  cases prop with
  | false =>
    cases Result.ok_injective h
    exact ⟨G, Δ, GhostExtends.refl _ _, FrameGrows.refl _, hi, StoreExtends.refl _,
      fun _ he => by cases he; exact fun _ _ _ _ _ => .guardData⟩
  | true =>
    obtain ⟨⟨r, en⟩, hc, hres⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg, hf, hi1, hs, hq⟩ := ih.is_prop_type self dom _ hc G Δ D hi hd
      (hsc _ hk) (ho _ hu)
    cases r with
    | Err err =>
      cases Result.ok_injective hres
      exact ⟨G1, Δ1, hg, hf, hi1, hs, fun _ he => by cases he⟩
    | Ok b =>
      cases b with
      | false =>
        obtain ⟨err, _, hres⟩ := bind_eq_ok hres
        cases Result.ok_injective hres
        exact ⟨G1, Δ1, hg, hf, hi1, hs, fun _ he => by cases he⟩
      | true =>
        cases Result.ok_injective hres
        exact ⟨G1, Δ1, hg, hf, hi1, hs, fun _ he => by cases he; exact (hq true rfl).restrict ho |>.mono (fun _ h => .guardProp h)⟩

end Kernel.Proof.Nbe
