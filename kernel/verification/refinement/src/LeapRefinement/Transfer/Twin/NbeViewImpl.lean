module

public import LeapRefinement.Transfer.Twin.ScopeBackend
public import LeapRefinement.Transfer.Twin.NbeEngine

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

/-- A returning pure run of `View::universe_args` on a cursor of legal replies gives the source equation: the terms
storage is derefed inside the run, so the two arena premises are stated on whatever that deref returns. -/
theorem nbe.View.universe_args_src {self : nbe.View} {e : U32} {own : Option InputId}
    {q rest : Cursor pureSignature}
    {r : smallvec.SmallVec (Array U32 4#usize) U32}
    (hp : ArenaWF self.t.scope.packed)
    (hl : ∀ a : scope_backend.Storage,
      term.Terms.Insts.CoreOpsDerefDerefStorage.deref self.t = ok a → ArenaWF a.level_args)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.universe_args self e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.universe_args self e).entry q = ok (r, rest)) :
    nbe.View.universe_args self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.View.universe_args.eq_body] at h
  unfold nbe.View.universe_args
  obtain ⟨a, h1, h⟩ := body_bind_lift_ok h
  rw [h1, bind_ok]
  obtain ⟨a1, mid1, hik, h⟩ := body_bind_ok h
  have hik' : nbe.View.impl.packed self e = ok a1 :=
    nbe.View.impl.packed_src hp hq hik
  obtain ⟨u0, hu0⟩ := body_prefix _ _ hik
  have hqm : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu0 ▸ hq)
  rw [hik', bind_ok]
  exact scope_backend.Storage.const_universe_args_from_packed_src (hl a h1) hqm h

/-- A returning pure run of `View::str_literal` on a cursor of legal replies gives the source equation: the terms
storage is derefed inside the run, then `impl::packed` on the view and `str_literal_at` on that storage. -/
theorem nbe.View.str_literal_src {self : nbe.View} {e : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Str}
    (hp : ArenaWF self.t.scope.packed)
    (hs : ∀ a : scope_backend.Storage,
      term.Terms.Insts.CoreOpsDerefDerefStorage.deref self.t = ok a → ArenaWF a.strs)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.str_literal self e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.str_literal self e).entry q = ok (r, rest)) :
    nbe.View.str_literal self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.View.str_literal.eq_body] at h
  unfold nbe.View.str_literal
  obtain ⟨a, h1, h⟩ := body_bind_lift_ok h
  rw [h1, bind_ok]
  obtain ⟨a1, mid1, hik, h⟩ := body_bind_ok h
  have hik' : nbe.View.impl.packed self e = ok a1 := nbe.View.impl.packed_src hp hq hik
  obtain ⟨u0, hu0⟩ := body_prefix _ _ hik
  have hqm : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu0 ▸ hq)
  rw [hik', bind_ok]
  obtain ⟨a2, h2, h⟩ := body_bind_lift_ok h
  rw [h2, bind_ok]
  exact scope_backend.Storage.str_literal_at_src (hs a h1) hqm h

/-- A returning pure run of `View::mask` on a cursor of legal replies gives the source equation: the packed node's
inline mask when it has one, otherwise the all-short test and `nbe::mask_slow` on the terms storage. -/
theorem nbe.View.mask_src {self : nbe.View} {e : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : U64}
    (hp : ArenaWF self.t.scope.packed)
    (hwm : ArenaWF self.t.scope.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.mask self e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.mask self e).entry q = ok (r, rest)) :
    nbe.View.mask self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.View.mask.eq_body] at h
  unfold nbe.View.mask
  obtain ⟨a, mid1, hik, h⟩ := body_bind_ok h
  have hik' : nbe.View.impl.packed self e = ok a := nbe.View.impl.packed_src hp hq hik
  obtain ⟨u0, hu0⟩ := body_prefix _ _ hik
  have hqm : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu0 ▸ hq)
  rw [hik', bind_ok]
  obtain ⟨a1, h1, h⟩ := body_bind_lift_ok h
  rw [h1, bind_ok]
  cases a1 with
  | none =>
    dsimp only at h ⊢
    obtain ⟨a2, h2, h⟩ := body_bind_lift_ok h
    rw [h2, bind_ok]
    by_cases hb : a2 = true
    · replace h := (body_dite_pos hb).symm.trans h
      simp only [hb, ↓reduceIte]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg hb).symm.trans h
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact nbe.mask_slow_src hp hwm hqm h
  | some val =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1

/-- A returning pure run of `view_node`'s `Array U32 2` closure on a cursor of legal replies gives the source
equation: the twin is the plain delegation `View::impl::extra`, so it is that transfer. -/
theorem
    nbe.View.view_node.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once_src
    {c : nbe.View.view_node.closure} {args : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Array U32 2#usize}
    (hw : ArenaWF c.t.scope.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.view_node.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once c args).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.view_node.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once c args).entry q = ok (r, rest)) :
    nbe.View.view_node.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once c args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.View.view_node.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once.eq_body] at h
  unfold nbe.View.view_node.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
  exact nbe.View.impl.extra_src hw hq h

end Leap.Host.Transfer

end
