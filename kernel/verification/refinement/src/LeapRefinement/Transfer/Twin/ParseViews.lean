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

end Leap.Host.Transfer

end
