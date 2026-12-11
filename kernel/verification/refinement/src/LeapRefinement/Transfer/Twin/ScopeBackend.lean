module

public import LeapRefinement.Host.Accessors

/-! Transfer lemmas for the `scope_backend` sources: a returning twin run of one of them on a cursor of legal
replies is the source equation. -/

@[expose] public section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host.Accessors
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- A returning twin run of `Storage::extra_pair` is the source's read of the extra arena. -/
theorem scope_backend.Storage.extra_pair_src {own : Option InputId} {self : scope_backend.Storage} {idx : U32}
    {q rest : Cursor pureSignature} {r : Array U32 2#usize}
    (hw : ArenaWF self.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.extra_pair self idx).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.extra_pair self idx).entry q = ok (r, rest)) :
    scope_backend.Storage.extra_pair self idx = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.extra_pair.eq_body] at h
  unfold scope_backend.Storage.extra_pair
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  exact arena_index_transfer .ArrayU322 hw.base hq h

/-- A returning twin run of `Storage::packed_ref` is the source's read of the packed arena. -/
theorem scope_backend.Storage.packed_ref_src {own : Option InputId} {self : scope_backend.Storage} {e : U32}
    {q rest : Cursor pureSignature} {r : scope_backend.PackedNode}
    (hw : ArenaWF self.packed)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.packed_ref self e).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.packed_ref self e).entry q = ok (r, rest)) :
    scope_backend.Storage.packed_ref self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.packed_ref.eq_body] at h
  unfold scope_backend.Storage.packed_ref
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  exact arena_index_transfer .PackedNode hw.base hq h

/-- A returning twin run of the `Storage::view_packed` closure's `call_once` is the source's read of the extra
arena. -/
theorem scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once_src
    {own : Option InputId} {c : scope_backend.Storage.view_packed.closure} {a : U32}
    {q rest : Cursor pureSignature} {r : Array U32 2#usize}
    (hw : ArenaWF c.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
        c a).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
        c a).entry q = ok (r, rest)) :
    scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once c a = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once.eq_body]
    at h
  unfold scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  exact arena_index_transfer .ArrayU322 hw.base hq h

/-- A returning twin run of `Storage::str_literal_at` is the source's read of the string arena. -/
theorem scope_backend.Storage.str_literal_at_src {own : Option InputId} {self : scope_backend.Storage} {idx : U32}
    {q rest : Cursor pureSignature} {r : Str}
    (hw : ArenaWF self.strs)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.str_literal_at self idx).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.str_literal_at self idx).entry q = ok (r, rest)) :
    scope_backend.Storage.str_literal_at self idx = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.str_literal_at.eq_body] at h
  unfold scope_backend.Storage.str_literal_at
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  obtain ⟨a, mid, hc, h⟩ := body_bind_ok h
  have hc' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord self.strs i = ok a :=
    arena_index_transfer .ArcString hw.base hq hc
  rw [hc', bind_ok]
  exact (body_lift_ok h).1

/-- A returning twin run of `Storage::mask_from_packed` is the source's mask for the node. -/
theorem scope_backend.Storage.mask_from_packed_src {own : Option InputId} {self : scope_backend.Storage}
    {p : scope_backend.PackedNode} {q rest : Cursor pureSignature} {r : U64}
    (hw : ArenaWF self.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.mask_from_packed self p).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.mask_from_packed self p).entry q = ok (r, rest)) :
    scope_backend.Storage.mask_from_packed self p = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.mask_from_packed.eq_body] at h
  unfold scope_backend.Storage.mask_from_packed
  obtain ⟨mt, hmt, h⟩ := body_bind_lift_ok h
  rw [hmt, bind_ok]
  cases mt <;> dsimp only at h ⊢
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact arena_index_transfer .U64 hw.base hq h
  · exact (body_lift_ok h).1

/-- A returning twin run of `Storage::loose_from_packed` is the source's loose bound for the node. -/
theorem scope_backend.Storage.loose_from_packed_src {own : Option InputId} {self : scope_backend.Storage}
    {p : scope_backend.PackedNode} {q rest : Cursor pureSignature} {r : U64}
    (hw : ArenaWF self.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.loose_from_packed self p).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.loose_from_packed self p).entry q = ok (r, rest)) :
    scope_backend.Storage.loose_from_packed self p = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.loose_from_packed.eq_body] at h
  unfold scope_backend.Storage.loose_from_packed
  obtain ⟨mt, hmt, h⟩ := body_bind_lift_ok h
  rw [hmt, bind_ok]
  cases mt <;> dsimp only at h ⊢
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact arena_index_transfer .U64 hw.base hq h

end Leap.Host.Transfer
