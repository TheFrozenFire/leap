module

public import LeapRefinement.Host.Accessors
public import LeapRefinement.Transfer.Twin.Env

/-! Transfers for the `parse` sources. Each is a `keep(a)` row: the twin body's returning run on a cache
of legal replies becomes the source equation. `parse.Input.get_level` reads the level arena through one
`Arena::index`, at the end of its run, so its premise is `ArenaWF self.t.u.levels` and it goes on
`Accessors.arena_index_transfer`. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors (arena_index_transfer)
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- A returning pure run of `parse::Input::get_level` on a cursor of legal replies gives the source
equation: one `Arena::index` of the level arena, at the end of the run. -/
theorem parse.Input.get_level_src {self : parse.Input} {level : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : level_ast.Univ}
    (hw : ArenaWF self.t.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.Input.get_level self level).eval
      (Leap.Host.Twin.Body.Kernel.parse.Input.get_level self level).entry q = ok (r, rest)) :
    parse.Input.get_level self level = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.parse.Input.get_level at h
  unfold parse.Input.get_level
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  exact arena_index_transfer .Univ hw.base hq h

/-- A returning pure run of `parse::Input::name_key` on a cursor of legal replies gives the source
equation: the twin body is the `Environment::name_key` call itself. -/
theorem parse.Input.name_key_src {self : parse.Input} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : env.NameKey}
    (hw : ArenaWF self.env.name_keys)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.Input.name_key self n).eval
      (Leap.Host.Twin.Body.Kernel.parse.Input.name_key self n).entry q = ok (r, rest)) :
    parse.Input.name_key self n = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.parse.Input.name_key at h
  unfold parse.Input.name_key
  exact Leap.Host.Transfer.env.Environment.name_key_src hw hq h

end Leap.Host.Transfer
