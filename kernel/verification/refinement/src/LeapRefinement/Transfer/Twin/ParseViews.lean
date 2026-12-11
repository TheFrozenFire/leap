module

public import LeapRefinement.Host.Accessors
public import LeapRefinement.Transfer.Twin.Storage

/-! Transfers for `parse.views`: a returning twin run on a cursor of legal replies is the source's result. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors (GetKind twinGet get_transfer)
open Leap.Host.Generated (PageRecordKind)
open Leap.Refinement.Terms (FlatBaseOK)

namespace Leap.Host.Transfer

/-- A returning pure run of `ModuleViews::includes` reads what the source reads, for a well-formed
closures base. -/
theorem parse.views.ModuleViews.includes_src {self : parse.views.ModuleViews}
    {current owner : U32} {own : Option InputId} {q rest : Cursor pureSignature} {b : Bool}
    (hb : FlatBaseOK GetKind.VecU64.kind.record self.closures)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.includes self current owner).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.includes self current owner).entry q = ok (b, rest)) :
    parse.views.ModuleViews.includes self current owner = ok b := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.includes.eq_body] at h
  obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h
  obtain ⟨cl, mid, hcl, h⟩ := body_bind_ok h
  have hcl' : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.vec.VecU64.Insts.Leap_kernelStoragePageRecord self.closures i1 = ok cl :=
    storage.Base.Insts.CoreOpsIndexIndexUsizeT.index_src GetKind.VecU64 hb hq hcl
  unfold parse.views.ModuleViews.includes
  rw [hi1, bind_ok, hcl', bind_ok]
  exact (body_lift_ok h).1

/-- A returning pure run of `ModuleViews::name_precedes` reads what the source reads, for a
well-formed names base. -/
theorem parse.views.ModuleViews.name_precedes_src {self : parse.views.ModuleViews}
    {left right : Usize} {own : Option InputId} {q rest : Cursor pureSignature} {b : Bool}
    (hb : FlatBaseOK GetKind.ArcStr.kind.record self.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.name_precedes self left right).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.name_precedes self left right).entry q = ok (b, rest)) :
    parse.views.ModuleViews.name_precedes self left right = ok b := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.name_precedes.eq_body] at h
  obtain ⟨cl, mid, hcl, h⟩ := body_bind_ok h
  have hq1 : AllReplies (LegalReply pureClosures own) mid := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hcl; exact allReplies_suffix hq
  have hcl' : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.names left = ok cl :=
    storage.Base.Insts.CoreOpsIndexIndexUsizeT.index_src GetKind.ArcStr hb hq hcl
  obtain ⟨u1, hu1, h⟩ := body_bind_lift_ok h
  obtain ⟨u2, hu2, h⟩ := body_bind_lift_ok h
  obtain ⟨cl2, mid2, hcl2, h⟩ := body_bind_ok h
  have hcl2' : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.names right = ok cl2 :=
    storage.Base.Insts.CoreOpsIndexIndexUsizeT.index_src GetKind.ArcStr hb hq1 hcl2
  unfold parse.views.ModuleViews.name_precedes
  rw [hcl', bind_ok, hu1, bind_ok, hu2, bind_ok, hcl2', bind_ok]
  exact (body_lift_ok h).1

/-- A returning pure run of `ModuleViews::visible` reads what the source reads. -/
theorem parse.views.ModuleViews.visible_src {self : parse.views.ModuleViews}
    {n : U32} {own : Option InputId} {q rest : Cursor pureSignature} {b : Bool}
    (hb : FlatBaseOK GetKind.VecU64.kind.record self.closures)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.visible self n).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.visible self n).entry q = ok (b, rest)) :
    parse.views.ModuleViews.visible self n = ok b := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.visible.eq_body] at h
  unfold parse.views.ModuleViews.visible
  generalize hc : self.current = c at h
  cases c with
  | none =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1
  | some current =>
    dsimp only at h ⊢
    obtain ⟨oo, hoo, h⟩ := body_bind_lift_ok h
    cases oo with
    | none =>
      dsimp only at h ⊢
      rw [hoo, bind_ok]
      exact (body_lift_ok h).1
    | some n' =>
      rw [hoo, bind_ok]
      exact parse.views.ModuleViews.includes_src hb hq h

end Leap.Host.Transfer

end
