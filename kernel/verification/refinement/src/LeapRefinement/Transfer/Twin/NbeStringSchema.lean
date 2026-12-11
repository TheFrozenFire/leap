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

/-- A returning pure run of `string_schema::of_list_shape_loop` on a cursor of legal replies gives the source
equation. The twin is a `Body.mutual` that walks `view_node` round a loop, recursing only on the arm that
advances the head, so the proof is the loop recipe with `Body.mutual_spec`. -/
theorem nbe.string_schema.of_list_shape_loop_src {t : term.Terms} {head : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32}
    (hw : ArenaWF t.scope.packed) (hwe : ArenaWF t.scope.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.of_list_shape_loop t head).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.of_list_shape_loop t head).entry q = ok (r, rest)) :
    nbe.string_schema.of_list_shape_loop t head = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.of_list_shape_loop.eq_body] at h
  have key : (∃ used, q = used ++ rest) ∧
      (ArenaWF t.scope.packed → ArenaWF t.scope.extra →
        AllReplies (LegalReply pureClosures own) q →
        nbe.string_schema.of_list_shape_loop t head = ok r) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit) (p : term.Terms × U32) (q : Cursor pureSignature) (w : U32)
        (mid : Cursor pureSignature) =>
        (∃ used, q = used ++ mid) ∧
          (ArenaWF p.1.scope.packed → ArenaWF p.1.scope.extra →
            AllReplies (LegalReply pureClosures own) q →
              nbe.string_schema.of_list_shape_loop p.1 p.2 = ok w)) _ ?_ () (t, head) q r rest h
    intro _ ⟨src, hd⟩ callCore hcall q' w' mid' hrun
    obtain ⟨used, hused⟩ := member_prefix
      (fun j x q0 w0 mid0 hs => (hcall j x q0 w0 mid0 hs).1) _ _ hrun
    refine ⟨⟨used, hused⟩, ?_⟩
    intro hw' hwe' hq'
    rw [Kernel.nbe.string_schema.of_list_shape_loop.eq_def]
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref
    simp only [bind_ok] at ⊢
    dsimp only at hrun
    obtain ⟨a1, ha1, hrun⟩ := bind_lift_ok hrun
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at ha1
    cases Result.ok_injective ha1
    obtain ⟨nv, mid1, hvn, hrun⟩ := bind_body_ok hrun
    have hvn' : scope_backend.Storage.view_node src.scope hd = ok nv :=
      Leap.Host.Transfer.scope_backend.Storage.view_node_src hw' hwe' hq' hvn
    obtain ⟨pre1, hpre1⟩ := body_prefix _ _ hvn
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre1 ▸ hq')
    rw [hvn', bind_ok]
    cases nv with
    | Bound _ => exact (MBody.evalWith_lift_ok hrun).1
    | Free _ => exact (MBody.evalWith_lift_ok hrun).1
    | «Sort» _ => exact (MBody.evalWith_lift_ok hrun).1
    | Const _ _ => exact (MBody.evalWith_lift_ok hrun).1
    | App a b => exact (hcall () (src, a) _ _ _ (MBody.evalWith_call_ok hrun)).2 hw' hwe' hq1
    | Lam _ _ => exact (MBody.evalWith_lift_ok hrun).1
    | Pi _ _ => exact (MBody.evalWith_lift_ok hrun).1
    | Let _ _ _ => exact (MBody.evalWith_lift_ok hrun).1
    | Proj _ _ _ => exact (MBody.evalWith_lift_ok hrun).1
    | Nat => exact (MBody.evalWith_lift_ok hrun).1
    | Str => exact (MBody.evalWith_lift_ok hrun).1
  exact key.2 hw hwe hq

end Leap.Host.Transfer
