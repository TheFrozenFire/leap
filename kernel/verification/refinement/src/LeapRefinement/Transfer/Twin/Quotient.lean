module

public import LeapRefinement.Transfer.Twin.ScopeBackend
public import LeapRefinement.Host.Twin.Bodies.L003_6

/-! Transfer lemmas for the `quotient` sources: a returning twin run on a cursor of legal replies is the
source equation. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host.Accessors
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

abbrev QuotientSeen :=
  std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global

/-- A returning pure run of the `single_constant_loop` body for the `single_inductive` predicate on a cursor of
legal replies gives the source equation. -/
theorem quotient.single_constant_loop.i265976983_src {todo : alloc.vec.Vec U32}
    {input : parse.Input} {wanted : quotient.single_inductive.closure}
    {found : Option U32} {seen : QuotientSeen} {own : Option InputId}
    {q rest : Cursor pureSignature} {out : Option U32}
    (hpacked : ArenaWF input.t.scope.packed) (hextra : ArenaWF input.t.scope.extra)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Leap.Host.Twin.Body.Kernel.quotient.single_constant_loop.i265976983.LeapRefinement.Host.Twin.Bodies.L003_6
        todo input wanted found seen).eval
      (Leap.Host.Twin.Body.Kernel.quotient.single_constant_loop.i265976983.LeapRefinement.Host.Twin.Bodies.L003_6
        todo input wanted found seen).entry q = ok (out, rest)) :
    quotient.single_constant_loop
      quotient.single_inductive.closure.Insts.CoreOpsFunctionFnTupleShared0KindBool
      todo input wanted found seen = ok out := by
  rw [Leap.Host.Twin.Body.Kernel.quotient.single_constant_loop.i265976983.LeapRefinement.Host.Twin.Bodies.L003_6.eq_body] at hrun
  refine (Body.mutual_spec
    (spec := fun (_ : Unit)
      (a : alloc.vec.Vec U32 × parse.Input × quotient.single_inductive.closure × Option U32 × QuotientSeen)
      (q : Cursor pureSignature) (w : Option U32) (mid : Cursor pureSignature) =>
      (∃ front, q = front ++ mid) ∧
        (ArenaWF a.2.1.t.scope.packed → ArenaWF a.2.1.t.scope.extra →
          (∀ fm, (alloc.sync.Arc.deref a.2.1.env.decls).flat = some fm →
            FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord
              (alloc.sync.Arc.deref fm).entries) →
          AllReplies (LegalReply pureClosures own) q →
          quotient.single_constant_loop
            quotient.single_inductive.closure.Insts.CoreOpsFunctionFnTupleShared0KindBool
            a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 = ok w))
    _ ?_ () (todo, input, wanted, found, seen) q out rest hrun).2 hpacked hextra hdecls hq
  intro _ ⟨todo, s, wanted, found, seen⟩ calls ih q out rest hrun
  have prefixOf := fun c a q r tail run => (ih c a q r tail run).1
  refine ⟨member_prefix prefixOf _ _ hrun, ?_⟩
  intro hpacked hextra hdecls hq
  dsimp only at hpacked hextra hdecls hq ⊢
  rw [quotient.single_constant_loop.eq_def]
  obtain ⟨⟨entry, todo⟩, pop, hrun⟩ := bind_lift_ok hrun
  rw [pop, bind_ok]
  cases entry with
  | none => exact (MBody.evalWith_lift_ok hrun).1
  | some term =>
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨⟨fresh, seen⟩, insert, hrun⟩ := bind_lift_ok hrun
    rw [insert, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    by_cases new : fresh = true
    · rw [ite_eq_left new]
      replace hrun := (evalWith_dite_pos new).symm.trans hrun
      obtain ⟨store, derefAt, hrun⟩ := bind_lift_ok hrun
      have storeEq : store = s.t.scope := (Result.ok_injective derefAt).symm
      subst store
      obtain ⟨node, _, view, hrun⟩ := bind_body_ok hrun
      have source := scope_backend.Storage.view_node_src hpacked hextra hq view
      rw [derefAt, bind_ok, source, bind_ok]
      obtain ⟨_, split0⟩ := body_prefix _ _ view
      replace hq := allReplies_suffix (split0 ▸ hq)
      obtain ⟨action, cursor, inspect, hrun⟩ := MBody.evalWith_bind_ok hrun
      obtain ⟨_, split⟩ := member_prefix prefixOf _ _ inspect
      have later := allReplies_suffix (split ▸ hq)
      refine (Leap.Host.Accessors.bind_ok_of (a := action) ?_).trans ?_
      · cases node with
        | Const n _ =>
          obtain ⟨map, mapAt, inspect⟩ := bind_lift_ok inspect
          have mapEq : map = s.env.decls := (Result.ok_injective mapAt).symm
          subst map
          obtain ⟨_, _, fetch, inspect⟩ := bind_body_ok inspect
          refine (Leap.Host.Accessors.bind_ok_of mapAt).trans ?_
          refine (Leap.Host.Accessors.bind_ok_of
            (mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl hdecls hq fetch)).trans ?_
          exact (MBody.evalWith_lift_ok inspect).1
        | App a b1 => exact (MBody.evalWith_lift_ok inspect).1
        | Lam a b1 => exact (MBody.evalWith_lift_ok inspect).1
        | Pi a b1 => exact (MBody.evalWith_lift_ok inspect).1
        | Let a b1 c => exact (MBody.evalWith_lift_ok inspect).1
        | Proj _ _ a => exact (MBody.evalWith_lift_ok inspect).1
        | Bound _ | Free _ | «Sort» _ | Nat | Str => exact (MBody.evalWith_lift_ok inspect).1
      · obtain ⟨stop, step, hrun⟩ := bind_lift_ok hrun
        rw [step, bind_ok]
        cases stop with
        | inl next =>
          exact (ih () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 hpacked hextra hdecls later
        | inr result => exact (MBody.evalWith_lift_ok hrun).1
    · rw [ite_eq_right new]
      replace hrun := (evalWith_dite_neg new).symm.trans hrun
      exact (ih () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 hpacked hextra hdecls hq

/-- A returning pure run of the `single_constant_loop` body for the `family` predicate on a cursor of legal
replies gives the source equation. -/
theorem quotient.single_constant_loop.i833841316_src {todo : alloc.vec.Vec U32}
    {input : parse.Input} {wanted : quotient.family.closure}
    {found : Option U32} {seen : QuotientSeen} {own : Option InputId}
    {q rest : Cursor pureSignature} {out : Option U32}
    (hpacked : ArenaWF input.t.scope.packed) (hextra : ArenaWF input.t.scope.extra)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Leap.Host.Twin.Body.Kernel.quotient.single_constant_loop.i833841316.LeapRefinement.Host.Twin.Bodies.L003_6
        todo input wanted found seen).eval
      (Leap.Host.Twin.Body.Kernel.quotient.single_constant_loop.i833841316.LeapRefinement.Host.Twin.Bodies.L003_6
        todo input wanted found seen).entry q = ok (out, rest)) :
    quotient.single_constant_loop
      quotient.family.closure.Insts.CoreOpsFunctionFnTupleShared0KindBool
      todo input wanted found seen = ok out := by
  rw [Leap.Host.Twin.Body.Kernel.quotient.single_constant_loop.i833841316.LeapRefinement.Host.Twin.Bodies.L003_6.eq_body] at hrun
  refine (Body.mutual_spec
    (spec := fun (_ : Unit)
      (a : alloc.vec.Vec U32 × parse.Input × quotient.family.closure × Option U32 × QuotientSeen)
      (q : Cursor pureSignature) (w : Option U32) (mid : Cursor pureSignature) =>
      (∃ front, q = front ++ mid) ∧
        (ArenaWF a.2.1.t.scope.packed → ArenaWF a.2.1.t.scope.extra →
          (∀ fm, (alloc.sync.Arc.deref a.2.1.env.decls).flat = some fm →
            FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord
              (alloc.sync.Arc.deref fm).entries) →
          AllReplies (LegalReply pureClosures own) q →
          quotient.single_constant_loop
            quotient.family.closure.Insts.CoreOpsFunctionFnTupleShared0KindBool
            a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 = ok w))
    _ ?_ () (todo, input, wanted, found, seen) q out rest hrun).2 hpacked hextra hdecls hq
  intro _ ⟨todo, s, wanted, found, seen⟩ calls ih q out rest hrun
  have prefixOf := fun c a q r tail run => (ih c a q r tail run).1
  refine ⟨member_prefix prefixOf _ _ hrun, ?_⟩
  intro hpacked hextra hdecls hq
  dsimp only at hpacked hextra hdecls hq ⊢
  rw [quotient.single_constant_loop.eq_def]
  obtain ⟨⟨entry, todo⟩, pop, hrun⟩ := bind_lift_ok hrun
  rw [pop, bind_ok]
  cases entry with
  | none => exact (MBody.evalWith_lift_ok hrun).1
  | some term =>
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨⟨fresh, seen⟩, insert, hrun⟩ := bind_lift_ok hrun
    rw [insert, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    by_cases new : fresh = true
    · rw [ite_eq_left new]
      replace hrun := (evalWith_dite_pos new).symm.trans hrun
      obtain ⟨store, derefAt, hrun⟩ := bind_lift_ok hrun
      have storeEq : store = s.t.scope := (Result.ok_injective derefAt).symm
      subst store
      obtain ⟨node, _, view, hrun⟩ := bind_body_ok hrun
      have source := scope_backend.Storage.view_node_src hpacked hextra hq view
      rw [derefAt, bind_ok, source, bind_ok]
      obtain ⟨_, split0⟩ := body_prefix _ _ view
      replace hq := allReplies_suffix (split0 ▸ hq)
      obtain ⟨action, cursor, inspect, hrun⟩ := MBody.evalWith_bind_ok hrun
      obtain ⟨_, split⟩ := member_prefix prefixOf _ _ inspect
      have later := allReplies_suffix (split ▸ hq)
      refine (Leap.Host.Accessors.bind_ok_of (a := action) ?_).trans ?_
      · cases node with
        | Const n _ =>
          obtain ⟨map, mapAt, inspect⟩ := bind_lift_ok inspect
          have mapEq : map = s.env.decls := (Result.ok_injective mapAt).symm
          subst map
          obtain ⟨_, _, fetch, inspect⟩ := bind_body_ok inspect
          refine (Leap.Host.Accessors.bind_ok_of mapAt).trans ?_
          refine (Leap.Host.Accessors.bind_ok_of
            (mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl hdecls hq fetch)).trans ?_
          exact (MBody.evalWith_lift_ok inspect).1
        | App a b1 => exact (MBody.evalWith_lift_ok inspect).1
        | Lam a b1 => exact (MBody.evalWith_lift_ok inspect).1
        | Pi a b1 => exact (MBody.evalWith_lift_ok inspect).1
        | Let a b1 c => exact (MBody.evalWith_lift_ok inspect).1
        | Proj _ _ a => exact (MBody.evalWith_lift_ok inspect).1
        | Bound _ | Free _ | «Sort» _ | Nat | Str => exact (MBody.evalWith_lift_ok inspect).1
      · obtain ⟨stop, step, hrun⟩ := bind_lift_ok hrun
        rw [step, bind_ok]
        cases stop with
        | inl next =>
          exact (ih () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 hpacked hextra hdecls later
        | inr result => exact (MBody.evalWith_lift_ok hrun).1
    · rw [ite_eq_right new]
      replace hrun := (evalWith_dite_neg new).symm.trans hrun
      exact (ih () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 hpacked hextra hdecls hq

/-- A returning pure run of the `single_constant` body for the `family` predicate on a cursor of legal replies
gives the source equation. -/
theorem quotient.single_constant.i1331080636_src {input : parse.Input} {ty : U32}
    {wanted : quotient.family.closure} {own : Option InputId}
    {q rest : Cursor pureSignature} {out : Option U32}
    (hpacked : ArenaWF input.t.scope.packed) (hextra : ArenaWF input.t.scope.extra)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Leap.Host.Twin.Body.Kernel.quotient.single_constant.i1331080636.LeapRefinement.Host.Twin.Bodies.L003_6
        input ty wanted).eval
      (Leap.Host.Twin.Body.Kernel.quotient.single_constant.i1331080636.LeapRefinement.Host.Twin.Bodies.L003_6
        input ty wanted).entry q = ok (out, rest)) :
    quotient.single_constant quotient.family.closure.Insts.CoreOpsFunctionFnTupleShared0KindBool
      input ty wanted = ok out := by
  rw [Leap.Host.Twin.Body.Kernel.quotient.single_constant.i1331080636.LeapRefinement.Host.Twin.Bodies.L003_6.eq_body] at hrun
  unfold quotient.single_constant
  obtain ⟨y, hy, hrun⟩ := body_bind_lift_ok hrun
  rw [hy, bind_ok]
  obtain ⟨seen, hseen, hrun⟩ := body_bind_lift_ok hrun
  rw [hseen, bind_ok]
  exact quotient.single_constant_loop.i833841316_src hpacked hextra hdecls hq hrun

/-- A returning pure run of the `single_constant` body for the `single_inductive` predicate on a cursor of legal
replies gives the source equation. -/
theorem quotient.single_constant.i4278866335_src {input : parse.Input} {ty : U32}
    {wanted : quotient.single_inductive.closure} {own : Option InputId}
    {q rest : Cursor pureSignature} {out : Option U32}
    (hpacked : ArenaWF input.t.scope.packed) (hextra : ArenaWF input.t.scope.extra)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Leap.Host.Twin.Body.Kernel.quotient.single_constant.i4278866335.LeapRefinement.Host.Twin.Bodies.L003_6
        input ty wanted).eval
      (Leap.Host.Twin.Body.Kernel.quotient.single_constant.i4278866335.LeapRefinement.Host.Twin.Bodies.L003_6
        input ty wanted).entry q = ok (out, rest)) :
    quotient.single_constant quotient.single_inductive.closure.Insts.CoreOpsFunctionFnTupleShared0KindBool
      input ty wanted = ok out := by
  rw [Leap.Host.Twin.Body.Kernel.quotient.single_constant.i4278866335.LeapRefinement.Host.Twin.Bodies.L003_6.eq_body] at hrun
  unfold quotient.single_constant
  obtain ⟨y, hy, hrun⟩ := body_bind_lift_ok hrun
  rw [hy, bind_ok]
  obtain ⟨seen, hseen, hrun⟩ := body_bind_lift_ok hrun
  rw [hseen, bind_ok]
  exact quotient.single_constant_loop.i265976983_src hpacked hextra hdecls hq hrun

/-- A returning pure run of `quotient::family` on a cursor of legal replies gives the source equation. -/
theorem quotient.family_src {input : parse.Input} {d : env.Decl} {own : Option InputId}
    {q rest : Cursor pureSignature} {out : Option U32}
    (hpacked : ArenaWF input.t.scope.packed) (hextra : ArenaWF input.t.scope.extra)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Leap.Host.Twin.Body.Kernel.quotient.family input d).eval
      (Leap.Host.Twin.Body.Kernel.quotient.family input d).entry q = ok (out, rest)) :
    quotient.family input d = ok out := by
  rw [Leap.Host.Twin.Body.Kernel.quotient.family.eq_body] at hrun
  unfold quotient.family
  cases kind : d.kind <;> rw [kind] at hrun <;> try exact (body_lift_ok hrun).1
  dsimp only
  obtain ⟨family, read, hrun⟩ := body_bind_lift_ok hrun
  rw [read, bind_ok]
  by_cases type : family = true
  · rw [ite_eq_left type]
    exact (body_lift_ok ((body_dite_pos type).symm.trans hrun)).1
  · rw [ite_eq_right type]
    replace hrun := (body_dite_neg type).symm.trans hrun
    exact quotient.single_constant.i1331080636_src hpacked hextra hdecls hq hrun

/-- A returning pure run of `quotient::single_inductive` on a cursor of legal replies gives the source
equation. -/
theorem quotient.single_inductive_src {input : parse.Input} {ty : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {out : Option U32}
    (hpacked : ArenaWF input.t.scope.packed) (hextra : ArenaWF input.t.scope.extra)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Leap.Host.Twin.Body.Kernel.quotient.single_inductive input ty).eval
      (Leap.Host.Twin.Body.Kernel.quotient.single_inductive input ty).entry q = ok (out, rest)) :
    quotient.single_inductive input ty = ok out := by
  rw [Leap.Host.Twin.Body.Kernel.quotient.single_inductive.eq_body] at hrun
  unfold quotient.single_inductive
  exact quotient.single_constant.i4278866335_src hpacked hextra hdecls hq hrun

end Leap.Host.Transfer
