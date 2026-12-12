module

public import LeapRefinement.Transfer.Twin.DeclarationM4
public import LeapRefinement.Transfer.Twin.ParseViewNames

/-! Source equations for the front checks of an inductive block (m3-inductive §1.7, S0). -/

@[expose] public section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Statement Leap.Host Leap.Host.Accessors Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Refinement.Terms

namespace Leap.Host.Transfer

/-- The name reads of the string-interning transfer: the flat bases of the names, the name keys, and the flat
intern and name maps. -/
def NameReadsOK (ev : env.Environment) : Prop :=
  FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord ev.names.base ∧
  FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord ev.name_keys.base ∧
  (∀ fm, ev.name_intern.flat = some fm →
    FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
  (∀ fm, (alloc.sync.Arc.deref ev.name_map).flat = some fm →
    FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)

/-- `reserved_recursor_names_loop` interns `n.rec` for each remaining former name; a legal twin run is the source's
result. -/
theorem inductive.reserved_recursor_names_loop_src {iter : core.slice.iter.Iter U32} {input : parse.Input}
    {recnames : alloc.vec.Vec U32} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : alloc.vec.Vec U32 × parse.Input}
    (hn : NameReadsOK input.env)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.reserved_recursor_names_loop iter input recnames).eval
      (Leap.Host.Twin.Body.Kernel.inductive.reserved_recursor_names_loop iter input recnames).entry q =
        ok (r, rest)) :
    inductive.reserved_recursor_names_loop iter input recnames = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.reserved_recursor_names_loop.eq_body] at h
  have key : (∃ used, q = used ++ rest) ∧
      (NameReadsOK input.env → AllReplies (LegalReply pureClosures own) q →
        inductive.reserved_recursor_names_loop iter input recnames = ok r) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit)
        (p : core.slice.iter.Iter U32 × parse.Input × alloc.vec.Vec U32)
        (q : Cursor pureSignature) (w : alloc.vec.Vec U32 × parse.Input) (mid : Cursor pureSignature) =>
        (∃ used, q = used ++ mid) ∧
          (NameReadsOK p.2.1.env → AllReplies (LegalReply pureClosures own) q →
            inductive.reserved_recursor_names_loop p.1 p.2.1 p.2.2 = ok w)) _
      ?_ () (iter, input, recnames) q r rest h
    intro _ ⟨it, inp, acc⟩ callCore hcall q0 w0 mid0 hrun
    obtain ⟨used, hused⟩ := member_prefix
      (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun
    refine ⟨⟨used, hused⟩, ?_⟩
    intro hn' hq'
    dsimp only at hn' hrun ⊢
    rw [inductive.reserved_recursor_names_loop]
    obtain ⟨⟨o, it1⟩, hnext, hrun⟩ := bind_lift_ok hrun
    rw [hnext, bind_ok]
    cases o with
    | none =>
      exact (MBody.evalWith_lift_ok hrun).1
    | some n =>
      dsimp only at hrun ⊢
      obtain ⟨⟨i, e⟩, mid1, nameRun, hrun⟩ := bind_body_ok hrun
      obtain ⟨hn1, hn2, hn3, hn4⟩ := hn'
      have nameEq := env.Environment.str_name_src hn1 hn2 hn3 hn4 hq' nameRun
      obtain ⟨pre1, hpre1⟩ := body_prefix _ _ nameRun
      have hq1 : AllReplies (LegalReply pureClosures own) mid1 := by
        rw [hpre1] at hq'; exact allReplies_suffix hq'
      obtain ⟨acc1, hpush, hrun⟩ := bind_lift_ok hrun
      have hcall1 := MBody.evalWith_call_ok hrun
      have frame := str_name_backing nameEq
      obtain ⟨m1, m2, m3, m4⟩ := nameBacking_reads (after := e) (before := inp.env) frame hn1 hn2 hn3 hn4
      have hrec := (hcall () _ _ _ _ hcall1).2 ⟨m1, m2, m3, m4⟩ hq1
      simp [nameEq, hpush]
      exact hrec
  exact key.2 hn hq

/-- `reserved_recursor_names` (`inductive.rs:1014-1020`): a legal twin run is the source's result. -/
theorem inductive.reserved_recursor_names_src {input : parse.Input} {names : Slice U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : alloc.vec.Vec U32 × parse.Input}
    (hn : NameReadsOK input.env)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.reserved_recursor_names input names).eval
      (Leap.Host.Twin.Body.Kernel.inductive.reserved_recursor_names input names).entry q = ok (r, rest)) :
    inductive.reserved_recursor_names input names = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.reserved_recursor_names.eq_body] at h
  obtain ⟨iter, iterEq, h⟩ := body_bind_lift_ok h
  unfold inductive.reserved_recursor_names
  rw [iterEq, bind_ok]
  exact inductive.reserved_recursor_names_loop_src hn hq h

/-- The reads of `Environment::taken`: the flat declaration map and the name keys. -/
def TakenReadsOK (ev : env.Environment) : Prop :=
  (∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
    FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
  FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord ev.name_keys.base

/-- `check_recursor_names_loop` refuses a primary recursor name that is taken, submitted or a constructor's; a legal
twin run is the source's result. -/
theorem inductive.check_recursor_names_loop_src {names : Slice U32} {ctors : Slice inductive.Ctor}
    {iter : core.slice.iter.Iter U32} {input : parse.Input} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (ht : TakenReadsOK input.env)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.check_recursor_names_loop names ctors iter input).eval
      (Leap.Host.Twin.Body.Kernel.inductive.check_recursor_names_loop names ctors iter input).entry q =
        ok (r, rest)) :
    inductive.check_recursor_names_loop names ctors iter input = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.check_recursor_names_loop.eq_body] at h
  have key : (∃ used, q = used ++ rest) ∧
      (TakenReadsOK input.env → AllReplies (LegalReply pureClosures own) q →
        inductive.check_recursor_names_loop names ctors iter input = ok r) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit)
        (p : Slice U32 × Slice inductive.Ctor × core.slice.iter.Iter U32 × parse.Input)
        (q : Cursor pureSignature) (w : core.result.Result Unit (error_ast.Error error.Diagnostic))
        (mid : Cursor pureSignature) =>
        (∃ used, q = used ++ mid) ∧
          (TakenReadsOK p.2.2.2.env → AllReplies (LegalReply pureClosures own) q →
            inductive.check_recursor_names_loop p.1 p.2.1 p.2.2.1 p.2.2.2 = ok w)) _
      ?_ () (names, ctors, iter, input) q r rest h
    intro _ ⟨ns, cs, it, inp⟩ callCore hcall q0 w0 mid0 hrun
    obtain ⟨used, hused⟩ := member_prefix
      (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun
    refine ⟨⟨used, hused⟩, ?_⟩
    intro ht' hq'
    dsimp only at ht' hrun ⊢
    rw [inductive.check_recursor_names_loop]
    obtain ⟨⟨o, it1⟩, hnext, hrun⟩ := bind_lift_ok hrun
    rw [hnext, bind_ok]
    cases o with
    | none => exact (MBody.evalWith_lift_ok hrun).1
    | some n =>
      dsimp only at hrun
      obtain ⟨taken, mid1, takenRun, hrun⟩ := bind_body_ok hrun
      have takenEq := env.Environment.taken_src ht'.1 ht'.2 hq' takenRun
      obtain ⟨pre1, hpre1⟩ := body_prefix _ _ takenRun
      have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre1 ▸ hq')
      by_cases ht1 : taken = true
      · replace hrun := (evalWith_dite_pos ht1).symm.trans hrun
        simp [takenEq, ht1]
        exact (MBody.evalWith_lift_ok hrun).1
      · replace hrun := (evalWith_dite_neg ht1).symm.trans hrun
        obtain ⟨b1, hb1, hrun⟩ := bind_lift_ok hrun
        by_cases hb : b1 = true
        · replace hrun := (evalWith_dite_pos hb).symm.trans hrun
          simp [takenEq, ht1, hb1, hb]
          exact (MBody.evalWith_lift_ok hrun).1
        · replace hrun := (evalWith_dite_neg hb).symm.trans hrun
          obtain ⟨i, hi, hrun⟩ := bind_lift_ok hrun
          obtain ⟨⟨b2, it2⟩, hb2, hrun⟩ := bind_lift_ok hrun
          by_cases hc : b2 = true
          · replace hrun := (evalWith_dite_pos hc).symm.trans hrun
            simp [takenEq, ht1, hb1, hb, hi, hb2, hc]
            exact (MBody.evalWith_lift_ok hrun).1
          · replace hrun := (evalWith_dite_neg hc).symm.trans hrun
            have hrec := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 ht' hq1
            simp [takenEq, ht1, hb1, hb, hi, hb2, hc]
            exact hrec
  exact key.2 ht hq

/-- `check_recursor_names` (`inductive.rs:1021-1036`): a legal twin run is the source's result. -/
theorem inductive.check_recursor_names_src {input : parse.Input} {recnames names : Slice U32}
    {ctors : Slice inductive.Ctor} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (ht : TakenReadsOK input.env)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.check_recursor_names input recnames names ctors).eval
      (Leap.Host.Twin.Body.Kernel.inductive.check_recursor_names input recnames names ctors).entry q =
        ok (r, rest)) :
    inductive.check_recursor_names input recnames names ctors = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.check_recursor_names.eq_body] at h
  obtain ⟨iter, iterEq, h⟩ := body_bind_lift_ok h
  unfold inductive.check_recursor_names
  rw [iterEq, bind_ok]
  exact inductive.check_recursor_names_loop_src ht hq h

/-- `reserve_names_loop` inserts each submitted name into the used set until a name is taken or repeated; a legal
twin run is the source's result. -/
theorem inductive.reserve_names_loop_src
    {iter : core.iter.adapters.chain.Chain (core.iter.adapters.chain.Chain
      (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ind) inductive.reserve_names.closure)
      (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ctor) inductive.reserve_names.closure_1))
      (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Rec) inductive.reserve_names.closure_2)}
    {input : parse.Input}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : _root_.Sum (std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (parse.Input × U32)}
    (ht : TakenReadsOK input.env)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.reserve_names_loop iter input used).eval
      (Leap.Host.Twin.Body.Kernel.inductive.reserve_names_loop iter input used).entry q = ok (r, rest)) :
    inductive.reserve_names_loop iter input used = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.reserve_names_loop.eq_body] at h
  have key : (∃ used, q = used ++ rest) ∧
      (TakenReadsOK input.env → AllReplies (LegalReply pureClosures own) q →
        inductive.reserve_names_loop iter input used = ok r) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit)
        (p : core.iter.adapters.chain.Chain (core.iter.adapters.chain.Chain
          (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ind) inductive.reserve_names.closure)
          (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ctor) inductive.reserve_names.closure_1))
          (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Rec) inductive.reserve_names.closure_2) ×
          parse.Input × std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
        (q : Cursor pureSignature)
        (w : _root_.Sum (std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
          (parse.Input × U32)) (mid : Cursor pureSignature) =>
        (∃ used, q = used ++ mid) ∧
          (TakenReadsOK p.2.1.env → AllReplies (LegalReply pureClosures own) q →
            inductive.reserve_names_loop p.1 p.2.1 p.2.2 = ok w)) _
      ?_ () (iter, input, used) q r rest h
    intro _ ⟨it, inp, us⟩ callCore hcall q0 w0 mid0 hrun
    obtain ⟨u0, hu0⟩ := member_prefix
      (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun
    refine ⟨⟨u0, hu0⟩, ?_⟩
    intro ht' hq'
    dsimp only at ht' hrun ⊢
    rw [inductive.reserve_names_loop]
    obtain ⟨⟨o, it1⟩, hnext, hrun⟩ := bind_lift_ok hrun
    rw [hnext, bind_ok]
    cases o with
    | none => exact (MBody.evalWith_lift_ok hrun).1
    | some n =>
      dsimp only at hrun
      obtain ⟨taken, mid1, takenRun, hrun⟩ := bind_body_ok hrun
      have takenEq := env.Environment.taken_src ht'.1 ht'.2 hq' takenRun
      obtain ⟨pre1, hpre1⟩ := body_prefix _ _ takenRun
      have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre1 ▸ hq')
      obtain ⟨s, hs, hrun⟩ := bind_lift_ok hrun
      cases s with
      | inl _ =>
        have done := (MBody.evalWith_lift_ok hrun).1
        simp [takenEq, hs]
        exact Result.ok_injective done
      | inr t =>
        obtain ⟨i, hs', c⟩ := t
        have hrec := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 ?_ hq1
        · simp [takenEq, hs]
          exact hrec
        · by_cases hb : taken = true
          · simp [hb] at hs
          · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hs
            obtain ⟨⟨b1, us1⟩, _, hs⟩ := bind_eq_ok hs
            by_cases hb1 : b1 = true
            · simp only [hb1] at hs
              cases Result.ok_injective hs
              exact ht'
            · simp [hb1] at hs
  exact key.2 ht hq

/-- `check_block_closed_loop0` checks that each former and constructor type is closed; a legal twin run is the
source's result. -/
theorem inductive.check_block_closed_loop0_src
    {iter : core.iter.adapters.chain.Chain
      (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ind) inductive.check_block_closed.closure)
      (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ctor) inductive.check_block_closed.closure_1)}
    {input : parse.Input} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : _root_.Sum Unit (core.result.Result Unit (error_ast.Error error.Diagnostic))}
    (names : ArenaWF input.env.names) (packed : ArenaWF input.t.scope.packed)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.check_block_closed_loop0 iter input).eval
      (Leap.Host.Twin.Body.Kernel.inductive.check_block_closed_loop0 iter input).entry q = ok (r, rest)) :
    inductive.check_block_closed_loop0 iter input = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.check_block_closed_loop0.eq_body] at h
  refine (Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : core.iter.adapters.chain.Chain
        (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ind) inductive.check_block_closed.closure)
        (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ctor) inductive.check_block_closed.closure_1) ×
        parse.Input)
      (q : Cursor pureSignature)
      (w : _root_.Sum Unit (core.result.Result Unit (error_ast.Error error.Diagnostic))) (mid : Cursor pureSignature) =>
      (∃ used, q = used ++ mid) ∧
        (p.2 = input → AllReplies (LegalReply pureClosures own) q →
          inductive.check_block_closed_loop0 p.1 p.2 = ok w)) _
    ?_ () (iter, input) q r rest h).2 rfl hq
  intro _ ⟨it, inp⟩ callCore hcall q0 w0 mid0 hrun
  obtain ⟨u0, hu0⟩ := member_prefix
    (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun
  refine ⟨⟨u0, hu0⟩, ?_⟩
  intro hinp hq'
  dsimp only at hinp hrun ⊢
  subst hinp
  rw [inductive.check_block_closed_loop0]
  obtain ⟨⟨o, it1⟩, hnext, hrun⟩ := bind_lift_ok hrun
  rw [hnext, bind_ok]
  cases o with
  | none => exact (MBody.evalWith_lift_ok hrun).1
  | some d =>
    dsimp only at hrun
    obtain ⟨res, mid1, closedRun, hrun⟩ := bind_body_ok hrun
    have closedEq := parse.Input.check_closed_src names packed hq' closedRun
    obtain ⟨pre1, hpre1⟩ := body_prefix _ _ closedRun
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre1 ▸ hq')
    cases res with
    | Ok u =>
      have hrec := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl hq1
      simp [closedEq]
      exact hrec
    | Err e =>
      have done := (MBody.evalWith_lift_ok hrun).1
      simp [closedEq]
      exact Result.ok_injective done

/-- `check_block_closed` (`inductive.rs:821-836`) on the `.Generated` route, the only one `check_block` takes
for a session block: a legal twin run is the source's result. -/
theorem inductive.check_block_closed_generated_src {input : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (names : ArenaWF input.env.names) (packed : ArenaWF input.t.scope.packed)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.check_block_closed input inds ctors .Generated).eval
      (Leap.Host.Twin.Body.Kernel.inductive.check_block_closed input inds ctors .Generated).entry q =
        ok (r, rest)) :
    inductive.check_block_closed input inds ctors .Generated = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.check_block_closed.eq_body] at h
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  obtain ⟨m, hm, h⟩ := body_bind_lift_ok h
  obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h
  obtain ⟨m1, hm1, h⟩ := body_bind_lift_ok h
  obtain ⟨c, hc, h⟩ := body_bind_lift_ok h
  obtain ⟨s, mid, loopRun, h⟩ := body_bind_ok h
  have loopEq := inductive.check_block_closed_loop0_src names packed hq loopRun
  unfold inductive.check_block_closed
  rw [hi, bind_ok, hm, bind_ok, hi1, bind_ok, hm1, bind_ok, hc, bind_ok, loopEq, bind_ok]
  cases s with
  | inl _ => exact (body_lift_ok h).1
  | inr e => exact (body_lift_ok h).1

end Leap.Host.Transfer
