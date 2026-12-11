module

public import LeapRefinement.Host.Accessors
public import LeapRefinement.Transfer.Twin.ScopeBackend

/-! Transfers for the `nbe.string_schema` sources (45 rows, bottom-up by level). Each is a `keep(a)` row:
the twin body's returning run on a cursor of legal replies becomes the source equation. `matches_schema`
and `supported` are the two that `nbe.Engine.impl.string_expansion_supported` and
`nbe.Engine.string_type` call, so they are wanted early by the `nbe.Engine` rows. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- A returning pure run of `Schema::Syntax::zero` on a cursor of legal replies gives the source equation:
the cast, one `Arena::index` of the level arena, then the `Univ` match. -/
theorem nbe.string_schema.Syntax.zero_src {self : nbe.string_schema.Syntax} {l : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF self.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.zero self l).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.zero self l).entry q = ok (r, rest)) :
    nbe.string_schema.Syntax.zero self l = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.zero at h
  unfold nbe.string_schema.Syntax.zero
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  obtain ⟨u, mid, hix, h⟩ := body_bind_ok h
  have hix' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      level_ast.Univ.Insts.Leap_kernelStoragePageRecord self.u.levels i = ok u :=
    arena_index_transfer .Univ hw.base hq hix
  rw [hix', bind_ok]
  exact (body_lift_ok h).1

/-- A returning pure run of `Schema::Syntax::bound` on a cursor of legal replies gives the source
equation: the `Terms` deref (which is `ok self.scope`), one `Storage::view_node`, then the `NodeView`
match. The two `ArenaWF` premises are `view_node`'s, on the deref'd store's fields. -/
theorem nbe.string_schema.Syntax.bound_src {self : nbe.string_schema.Syntax} {e i : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF self.scope.packed) (hwe : ArenaWF self.scope.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.bound self e i).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.bound self e i).entry q = ok (r, rest)) :
    nbe.string_schema.Syntax.bound self e i = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.bound at h
  unfold nbe.string_schema.Syntax.bound
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref
  obtain ⟨s, hsd, h⟩ := body_bind_lift_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hsd
  cases Result.ok_injective hsd
  obtain ⟨nv, mid, hv, h⟩ := body_bind_ok h
  have hv' : scope_backend.Storage.view_node self.scope e = ok nv :=
    Leap.Host.Transfer.scope_backend.Storage.view_node_src hw hwe hq hv
  simp only [hv', bind_ok]
  exact (body_lift_ok h).1

end Leap.Host.Transfer
