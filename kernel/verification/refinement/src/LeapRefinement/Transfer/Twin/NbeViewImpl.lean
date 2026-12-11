module

public import LeapRefinement.Transfer.Twin.ScopeBackend

/-! Transfers for `nbe.View.impl.*`: each looks the handle up in the view's own slice and falls back to a
`scope_backend::Storage` read of the scopes arena when the handle is past it. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors (arena_index_transfer arena_try_get_transfer)
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- A returning pure run of `View::impl::packed` on a cursor of legal replies gives the source equation: the
slice lookup, then `Storage::packed_ref` on the `none` branch. -/
theorem nbe.View.impl.packed_src {self : nbe.View} {e : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : scope_backend.PackedNode}
    (hw : ArenaWF self.t.scope.packed)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed self e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed self e).entry q = ok (r, rest)) :
    nbe.View.impl.packed self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed.eq_body] at h
  unfold nbe.View.impl.packed
  obtain ⟨i, h1, h⟩ := body_bind_lift_ok h
  rw [h1, bind_ok]
  obtain ⟨o, h2, h⟩ := body_bind_lift_ok h
  rw [h2, bind_ok]
  cases o with
  | none =>
    dsimp only at h ⊢
    exact scope_backend.Storage.packed_ref_src hw hq h
  | some p =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1

/-- The same for `View::impl::extra`, whose fallback is `Storage::extra_pair`. -/
theorem nbe.View.impl.extra_src {self : nbe.View} {idx : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Array U32 2#usize}
    (hw : ArenaWF self.t.scope.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.impl.extra self idx).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.impl.extra self idx).entry q = ok (r, rest)) :
    nbe.View.impl.extra self idx = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.View.impl.extra.eq_body] at h
  unfold nbe.View.impl.extra
  obtain ⟨i, h1, h⟩ := body_bind_lift_ok h
  rw [h1, bind_ok]
  obtain ⟨o, h2, h⟩ := body_bind_lift_ok h
  rw [h2, bind_ok]
  cases o with
  | none =>
    dsimp only at h ⊢
    exact scope_backend.Storage.extra_pair_src hw hq h
  | some p =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1

end Leap.Host.Transfer

end
