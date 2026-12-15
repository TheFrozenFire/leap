module

public import LeapRefinement.Host.Accessors

/-! Transfers for the `declaration` sources. `Input::valid_name` reads the names arena through
`Arena::try_get` (`Environment::impl::names` is `ok self.names`). -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors (arena_try_get_transfer)
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- A returning pure run of `Input::valid_name` on a cursor of legal replies gives the source equation. -/
theorem declaration.Input.valid_name_src {self : parse.Input} {nm : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hw : ArenaWF self.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.declaration.Input.valid_name self nm).eval
      (Leap.Host.Twin.Body.Kernel.declaration.Input.valid_name self nm).entry q = ok (r, rest)) :
    declaration.Input.valid_name self nm = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.declaration.Input.valid_name.eq_body] at h
  unfold declaration.Input.valid_name
  obtain ⟨a, ha, h⟩ := body_bind_lift_ok h
  rw [ha, bind_ok]
  have hnames : a = self.env.names := by
    unfold env.Environment.impl.names at ha
    exact (Result.ok_injective ha).symm
  subst hnames
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  obtain ⟨o, mid, ht, h⟩ := body_bind_ok h
  have ht' : verified_arena.Arena.try_get alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
      (self.env.names) i = ok o := arena_try_get_transfer .ArcStr hw.base hq ht
  rw [ht', bind_ok]
  exact (body_lift_ok h).1


/-- A returning pure run of `declaration::Input::declare`'s `call_mut` closure on a cursor of legal replies
gives the source equation: the captured declaration map is looked up at the argument, and the pair returned
is the answer with the closure itself, so the returned pair already carries the writeback. -/
theorem declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut_src
    {c : declaration.Input.declare.closure} {tupled_args : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool × declaration.Input.declare.closure}
    (hfm : forall m, env.Environment.impl.decls c = ok m -> forall fm, m.flat = some fm ->
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut c tupled_args).eval
      (Leap.Host.Twin.Body.Kernel.declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut c tupled_args).entry q = ok (r, rest)) :
    declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut c tupled_args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut.eq_body] at h
  unfold declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut
  obtain ⟨m1, hm, h⟩ := body_bind_lift_ok h
  rw [hm, bind_ok]
  obtain ⟨b1, mid, hc, h⟩ := body_bind_ok h
  have hc' := Leap.Host.Accessors.mapContainsKey_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl (m := m1) (key := tupled_args) (hfm m1 hm) hq hc
  obtain ⟨p0, hp0⟩ := body_prefix _ _ hc
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hp0 ▸ hq)
  rw [hc', bind_ok]
  exact (body_lift_ok h).1

end Leap.Host.Transfer

end
