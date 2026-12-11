module

public import LeapRefinement.Host.Accessors

/-! Transfers for the `env` sources. `Environment::unknown_constant` reads the names arena through
`Arena::try_get`, so its premise is `ArenaWF` and it goes on `Accessors.arena_try_get_transfer`. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors (arena_try_get_transfer arena_index_transfer)
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- A returning pure run of `Environment::unknown_constant` on a cursor of legal replies gives the source equation. -/
theorem env.Environment.unknown_constant_src {self : env.Environment} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : error_ast.Error error.Diagnostic}
    (hw : ArenaWF self.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.env.Environment.unknown_constant self n).eval
      (Leap.Host.Twin.Body.Kernel.env.Environment.unknown_constant self n).entry q = ok (r, rest)) :
    env.Environment.unknown_constant self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.env.Environment.unknown_constant.eq_body] at h
  unfold env.Environment.unknown_constant
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  obtain ⟨o, mid, ht, h⟩ := body_bind_ok h
  have ht' : verified_arena.Arena.try_get alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.names i
      = ok o := arena_try_get_transfer .ArcStr hw.base hq ht
  rw [ht', bind_ok]
  cases o with
  | none => exact (body_lift_ok h).1
  | some nm => exact (body_lift_ok h).1

/-- A returning pure run of `Environment::name_key` on a cursor of legal replies gives the source equation: one
`Arena::index` of the name-key arena, at the end of the run. -/
theorem env.Environment.name_key_src {self : env.Environment} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : env.NameKey}
    (hw : ArenaWF self.name_keys)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.env.Environment.name_key self n).eval
      (Leap.Host.Twin.Body.Kernel.env.Environment.name_key self n).entry q = ok (r, rest)) :
    env.Environment.name_key self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.env.Environment.name_key.eq_body] at h
  unfold env.Environment.name_key
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  exact arena_index_transfer .NameKey hw.base hq h

end Leap.Host.Transfer

end
