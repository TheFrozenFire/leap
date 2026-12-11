module

public import LeapRefinement.Host.Accessors

/-! Transfers for the `storage` sources: a returning twin run on a cursor of legal replies is the source's result.
`Base::index` is `Base::get` followed by an `expect`, so it goes on `Accessors.get_transfer`. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors (GetKind twinGet get_transfer)
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- The twin's `Base::index` core at each kind `Base::get` is called at. -/
noncomputable def twinBaseIndex : (g : GetKind) → storage.Base g.kind.Elem → Usize → Body pureSignature g.kind.Elem
  | .PairArcStrU32 =>
    Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_Arc_Str_U32_PairArcStrU32
  | .PairNameKeyU32 =>
    Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_NameKey_U32_PairNameKeyU32
  | .PairU32ArcDecl =>
    Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_Arc_Decl_PairU32ArcDecl
  | .PairU32ArcInstalled =>
    Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_Arc_Installed_PairU32ArcInstalled
  | .PairU32ArcStr =>
    Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_Arc_Str_PairU32ArcStr
  | .PairU32U32 =>
    Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_PairU32U32
  | .PairU32VecU32 =>
    Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_Vec_PairU32VecU32
  | .PairUnivU32 =>
    Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_Univ_U32_PairUnivU32
  | .U32 => Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.U32
  | .ArcStr => Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Arc_Str_ArcStr
  | .VecU32 => Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Vec_U32_VecU32
  | .VecU64 => Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Vec_U64_VecU64
  | .OptionArcStr =>
    Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Option_Arc_Str_OptionArcStr

/-- A returning pure run of `Base::index` on a cursor of legal replies reads what the source reads, for a well-formed
flat base. -/
theorem storage.Base.Insts.CoreOpsIndexIndexUsizeT.index_src (g : GetKind) {b : storage.Base g.kind.Elem}
    {i : Usize} {own : Option InputId} {q rest : Cursor pureSignature} {v : g.kind.Elem}
    (hb : FlatBaseOK g.kind.record b)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (twinBaseIndex g b i).eval (twinBaseIndex g b i).entry q = ok (v, rest)) :
    storage.Base.Insts.CoreOpsIndexIndexUsizeT.index g.kind.record b i = ok v := by
  unfold storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
  cases g <;> simp only [twinBaseIndex] at h <;>
    (first
      | rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_Arc_Str_U32_PairArcStrU32.eq_body] at h
      | rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_NameKey_U32_PairNameKeyU32.eq_body] at h
      | rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_Arc_Decl_PairU32ArcDecl.eq_body] at h
      | rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_Arc_Installed_PairU32ArcInstalled.eq_body] at h
      | rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_Arc_Str_PairU32ArcStr.eq_body] at h
      | rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_PairU32U32.eq_body] at h
      | rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_Vec_PairU32VecU32.eq_body] at h
      | rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_Univ_U32_PairUnivU32.eq_body] at h
      | rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.U32.eq_body] at h
      | rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Arc_Str_ArcStr.eq_body] at h
      | rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Vec_U32_VecU32.eq_body] at h
      | rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Vec_U64_VecU64.eq_body] at h
      | rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Option_Arc_Str_OptionArcStr.eq_body] at h) <;>
  · obtain ⟨o, mid, hg, h⟩ := body_bind_ok h
    rw [get_transfer _ hb hq hg, bind_ok]
    exact (body_lift_ok h).1

end Leap.Host.Transfer

end
