module

public import LeapRefinement.Host.Accessors

/-! Transfer lemmas for the `nbe.View` sources: a twin run on a cursor of legal replies is the source equation. -/

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host.Accessors

@[expose] public section

namespace Leap.Host.Transfer

/-- `nbe.View.name` reads the environment's name arena at the view's index. -/
theorem nbe.View.name_src {self : nbe.View} {n : U32} (hw : ArenaWF self.env.names)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Str}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.name self n).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.name self n).entry q = ok (r, rest)) :
    nbe.View.name self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.View.name.eq_body] at h
  unfold nbe.View.name
  obtain ⟨na, hna, h⟩ := body_bind_lift_ok h
  rw [hna, bind_ok]
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  cases Result.ok_injective hna
  obtain ⟨a1, mid, hc, h⟩ := body_bind_ok h
  have hc' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.env.names i = ok a1 :=
    arena_index_transfer .ArcStr hw.base hq hc
  obtain ⟨pre, hpre⟩ := body_prefix _ _ hc
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre ▸ hq)
  rw [hc', bind_ok]
  exact (body_lift_ok h).1

end Leap.Host.Transfer
