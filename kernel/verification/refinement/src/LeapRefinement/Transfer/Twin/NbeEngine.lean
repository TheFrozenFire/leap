module

public import LeapRefinement.Transfer.Twin.Env

/-! Transfers for the `nbe.Engine` sources, bottom-up by level. `unknown_decl` is
`Environment::unknown_constant` followed by a site-free `Engine::fail`, so it goes on
`env.Environment.unknown_constant_src`. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors (arena_try_get_transfer)
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- A returning pure run of `Engine::unknown_decl` on a cursor of legal replies gives the source equation. -/
theorem nbe.Engine.unknown_decl_src {self : nbe.Engine} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : nbe.Fail × nbe.Engine}
    (hw : ArenaWF self.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.unknown_decl self n).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.unknown_decl self n).entry q = ok (r, rest)) :
    nbe.Engine.unknown_decl self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.unknown_decl.eq_body] at h
  unfold nbe.Engine.unknown_decl
  obtain ⟨e1, mid, he, h⟩ := body_bind_ok h
  have he' : env.Environment.unknown_constant self.env n = ok e1 :=
    env.Environment.unknown_constant_src hw hq he
  rw [he', bind_ok]
  exact (body_lift_ok h).1

end Leap.Host.Transfer

end
