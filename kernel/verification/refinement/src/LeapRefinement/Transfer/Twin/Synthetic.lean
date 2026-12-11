module

public import LeapRefinement.Host.Accessors

/-! Transfers for the `synthetic` sources. `is_protected` reads the names arena through
`Arena::try_get` and tests the reply with a site-free closure. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors (arena_try_get_transfer)
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- A returning pure run of `synthetic::is_protected` on a cursor of legal replies gives the source equation. -/
theorem synthetic.is_protected_src {env1 : env.Environment} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF env1.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.synthetic.is_protected env1 n).eval
      (Leap.Host.Twin.Body.Kernel.synthetic.is_protected env1 n).entry q = ok (r, rest)) :
    synthetic.is_protected env1 n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.synthetic.is_protected.eq_body] at h
  unfold synthetic.is_protected
  obtain ⟨a, ha, h⟩ := body_bind_lift_ok h
  rw [ha, bind_ok]
  have hnames : a = env1.names := by
    unfold env.Environment.impl.names at ha
    exact (Result.ok_injective ha).symm
  subst hnames
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  obtain ⟨o, mid, ht, h⟩ := body_bind_ok h
  have ht' : verified_arena.Arena.try_get alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
      env1.names i = ok o := arena_try_get_transfer .ArcStr hw.base hq ht
  rw [ht', bind_ok]
  exact (body_lift_ok h).1

end Leap.Host.Transfer

end
