module

public import LeapRefinement.Transfer.Twin.DeclarationM4
public import LeapRefinement.Transfer.Twin.FixedInputReplay
public import LeapRefinement.Transfer.Twin.ParseInstallM4
public import LeapRefinement.Transfer.Twin.ParseViewNames
meta import LeapRefinement.Transfer.Derive

/-! Source equations for the front checks of an inductive block (m3-inductive §1.7, S0). -/

@[expose] public section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Statement Leap.Host Leap.Host.Accessors Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Refinement.Terms


derive_transfer_source Leap.Host.Transfer.scope_backend.Storage.with_const_universe_args_from_packed.i34551488_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.with_const_universe_args_from_packed.i34551488.LeapRefinement.Host.Twin.Bodies.L006_2
  with "0.2.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.Storage.with_const_universe_args.i3737062785_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.with_const_universe_args.i3737062785.LeapRefinement.Host.Twin.Bodies.L006_2
  with "0.0.0" "0.2.0"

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
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (hintern : ∀ fm, input.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, (alloc.sync.Arc.deref input.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.reserved_recursor_names_loop iter input recnames).eval
      (Leap.Host.Twin.Body.Kernel.inductive.reserved_recursor_names_loop iter input recnames).entry q =
        ok (r, rest)) :
    inductive.reserved_recursor_names_loop iter input recnames = ok r := by
  have hn : NameReadsOK input.env := ⟨hnames, hkeys, hintern, hmap⟩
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
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (hintern : ∀ fm, input.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, (alloc.sync.Arc.deref input.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.reserved_recursor_names input names).eval
      (Leap.Host.Twin.Body.Kernel.inductive.reserved_recursor_names input names).entry q = ok (r, rest)) :
    inductive.reserved_recursor_names input names = ok r := by
  have hn : NameReadsOK input.env := ⟨hnames, hkeys, hintern, hmap⟩
  rw [Leap.Host.Twin.Body.Kernel.inductive.reserved_recursor_names.eq_body] at h
  obtain ⟨iter, iterEq, h⟩ := body_bind_lift_ok h
  unfold inductive.reserved_recursor_names
  rw [iterEq, bind_ok]
  exact inductive.reserved_recursor_names_loop_src hnames hkeys hintern hmap hq h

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
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.check_recursor_names_loop names ctors iter input).eval
      (Leap.Host.Twin.Body.Kernel.inductive.check_recursor_names_loop names ctors iter input).entry q =
        ok (r, rest)) :
    inductive.check_recursor_names_loop names ctors iter input = ok r := by
  have ht : TakenReadsOK input.env := ⟨hdecls, hkeys⟩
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
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.check_recursor_names input recnames names ctors).eval
      (Leap.Host.Twin.Body.Kernel.inductive.check_recursor_names input recnames names ctors).entry q =
        ok (r, rest)) :
    inductive.check_recursor_names input recnames names ctors = ok r := by
  have ht : TakenReadsOK input.env := ⟨hdecls, hkeys⟩
  rw [Leap.Host.Twin.Body.Kernel.inductive.check_recursor_names.eq_body] at h
  obtain ⟨iter, iterEq, h⟩ := body_bind_lift_ok h
  unfold inductive.check_recursor_names
  rw [iterEq, bind_ok]
  exact inductive.check_recursor_names_loop_src hdecls hkeys hq h

/-- `reserve_names_loop` inserts each submitted name into the used set until a name is taken or repeated; a legal
twin run is the source's result, and a stop at a name returns the input it was given. -/
private theorem reserve_names_loop_src_input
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
    inductive.reserve_names_loop iter input used = ok r ∧ ∀ i n, r = .inr (i, n) → i = input := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.reserve_names_loop.eq_body] at h
  refine (Body.mutual_spec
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
          inductive.reserve_names_loop p.1 p.2.1 p.2.2 = ok w ∧ ∀ i n, w = .inr (i, n) → i = p.2.1)) _
    ?_ () (iter, input, used) q r rest h).2 ht hq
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
  | none =>
    have done := (MBody.evalWith_lift_ok hrun).1
    refine ⟨done, fun i n hw => ?_⟩
    cases (Result.ok_injective done).trans hw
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
      refine ⟨?_, fun i n' hw => ?_⟩
      · simp [takenEq, hs]
        exact Result.ok_injective done
      · have := (Result.ok_injective done).trans hw
        cases this
        rfl
    | inr t =>
      obtain ⟨i, hs', c⟩ := t
      have same : i = inp := by
        by_cases hb : taken = true
        · simp [hb] at hs
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hs
          obtain ⟨⟨b1, us1⟩, _, hs⟩ := bind_eq_ok hs
          by_cases hb1 : b1 = true
          · simp only [hb1] at hs
            cases Result.ok_injective hs
            rfl
          · simp [hb1] at hs
      subst same
      obtain ⟨hrec, hin⟩ := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 ht' hq1
      refine ⟨?_, hin⟩
      simp [takenEq, hs]
      exact hrec

/-- `reserve_names_loop`: a legal twin run is the source's result. -/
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
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.reserve_names_loop iter input used).eval
      (Leap.Host.Twin.Body.Kernel.inductive.reserve_names_loop iter input used).entry q = ok (r, rest)) :
    inductive.reserve_names_loop iter input used = ok r :=
  (reserve_names_loop_src_input ⟨hdecls, hkeys⟩ hq h).1

/-- `reserve_names` (`inductive.rs:942-964`): a legal twin run is the source's result. -/
theorem inductive.reserve_names_src {input : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {recs : Slice inductive.Rec} {own : Option InputId}
    {q rest : Cursor pureSignature}
    {r : core.result.Result (std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (error_ast.Error error.Diagnostic)}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.reserve_names input inds ctors recs).eval
      (Leap.Host.Twin.Body.Kernel.inductive.reserve_names input inds ctors recs).entry q = ok (r, rest)) :
    inductive.reserve_names input inds ctors recs = ok r := by
  have ht : TakenReadsOK input.env := ⟨hdecls, hkeys⟩
  rw [Leap.Host.Twin.Body.Kernel.inductive.reserve_names.eq_body] at h
  obtain ⟨used, hused, h⟩ := body_bind_lift_ok h
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  obtain ⟨m, hm, h⟩ := body_bind_lift_ok h
  obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h
  obtain ⟨m1, hm1, h⟩ := body_bind_lift_ok h
  obtain ⟨c, hc, h⟩ := body_bind_lift_ok h
  obtain ⟨i2, hi2, h⟩ := body_bind_lift_ok h
  obtain ⟨m2, hm2, h⟩ := body_bind_lift_ok h
  obtain ⟨it, hit, h⟩ := body_bind_lift_ok h
  obtain ⟨s, mid, loopRun, h⟩ := body_bind_ok h
  obtain ⟨loopEq, loopInput⟩ := reserve_names_loop_src_input ht hq loopRun
  obtain ⟨pre1, hpre1⟩ := body_prefix _ _ loopRun
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre1 ▸ hq)
  unfold inductive.reserve_names
  cases s with
  | inl hs =>
    simp [Aeneas.Std.bind_tc_ok, hused, hi, hm, hi1, hm1, hc, hi2, hm2, hit, loopEq]
    exact Result.ok_injective (body_lift_ok h).1
  | inr p =>
    obtain ⟨i3, n⟩ := p
    cases loopInput i3 n rfl
    dsimp only at h
    obtain ⟨taken, mid2, takenRun, h⟩ := body_bind_ok h
    have takenEq := env.Environment.taken_src ht.1 ht.2 hq1 takenRun
    obtain ⟨pre2, hpre2⟩ := body_prefix _ _ takenRun
    have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hpre2 ▸ hq1)
    by_cases hb : taken = true
    · replace h := (body_dite_pos hb).symm.trans h
      simp [Aeneas.Std.bind_tc_ok, hused, hi, hm, hi1, hm1, hc, hi2, hm2, hit, loopEq, takenEq, hb]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg hb).symm.trans h
      obtain ⟨i4, hi4, h⟩ := body_bind_lift_ok h
      cases Result.ok_injective (hi4.symm.trans hi)
      obtain ⟨⟨b1, i4'⟩, hb1, h⟩ := body_bind_lift_ok h
      by_cases hb1' : b1 = true
      · replace h := (body_dite_pos hb1').symm.trans h
        simp [Aeneas.Std.bind_tc_ok, hused, hi, hm, hi1, hm1, hc, hi2, hm2, hit, loopEq, takenEq, hb, hb1, hb1']
        exact (body_lift_ok h).1
      · replace h := (body_dite_neg hb1').symm.trans h
        obtain ⟨i5, hi5, h⟩ := body_bind_lift_ok h
        cases Result.ok_injective (hi5.symm.trans hi1)
        obtain ⟨f, hf, h⟩ := body_bind_lift_ok h
        obtain ⟨i6, hi6, h⟩ := body_bind_lift_ok h
        by_cases hgt : i6 > 1#usize
        · replace h := (body_dite_pos hgt).symm.trans h
          have hgt' : 1 < (↑i6 : ℕ) := by simpa using hgt
          obtain ⟨a, ha, h⟩ := body_bind_lift_ok h
          have aEq : a = input.env.names := (Result.ok_injective ha).symm
          subst aEq
          obtain ⟨i7, hi7, h⟩ := body_bind_lift_ok h
          obtain ⟨args, mid3, argsRun, h⟩ := body_bind_ok h
          have argsEq : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
              alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names i7 = ok args :=
            arena_index_transfer .ArcStr hnames hq2 argsRun
          simp [Aeneas.Std.bind_tc_ok, hused, hi, hm, hi1, hm1, hc, hi2, hm2, hit, loopEq, takenEq, hb, hb1, hb1', hf, hi6, hgt', ha, hi7, argsEq]
          exact (body_lift_ok h).1
        · replace h := (body_dite_neg hgt).symm.trans h
          have hgt' : ¬ 1 < (↑i6 : ℕ) := by simpa using hgt
          simp [Aeneas.Std.bind_tc_ok, hused, hi, hm, hi1, hm1, hc, hi2, hm2, hit, loopEq, takenEq, hb, hb1, hb1', hf, hi6, hgt']
          exact (body_lift_ok h).1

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
for a session block: a legal twin run is the source's result. The `Export` loops are not covered. -/
theorem inductive.check_block_closed_generated_src {input : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {records : inductive.BlockRecords} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hgen : records = .Generated) (names : ArenaWF input.env.names) (packed : ArenaWF input.t.scope.packed)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.check_block_closed input inds ctors records).eval
      (Leap.Host.Twin.Body.Kernel.inductive.check_block_closed input inds ctors records).entry q =
        ok (r, rest)) :
    inductive.check_block_closed input inds ctors records = ok r := by
  subst hgen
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

/-- `literal_has_occ_loop` looks each literal's text up in the name map and asks whether the name is one of the
block's; a legal twin run is the source's result. -/
theorem inductive.literal_has_occ_loop_src {names : Slice U32} {iter : core.slice.iter.Iter Str}
    {env1 : env.Environment} {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hmap : ∀ fm, (alloc.sync.Arc.deref env1.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.literal_has_occ_loop names iter env1).eval
      (Leap.Host.Twin.Body.Kernel.inductive.literal_has_occ_loop names iter env1).entry q = ok (r, rest)) :
    inductive.literal_has_occ_loop names iter env1 = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.literal_has_occ_loop.eq_body] at h
  refine (Body.mutual_spec
    (spec := fun (_ : Unit) (p : Slice U32 × core.slice.iter.Iter Str × env.Environment)
      (q : Cursor pureSignature) (w : Bool) (mid : Cursor pureSignature) =>
      (∃ used, q = used ++ mid) ∧
        (p.2.2 = env1 → AllReplies (LegalReply pureClosures own) q →
          inductive.literal_has_occ_loop p.1 p.2.1 p.2.2 = ok w)) _
    ?_ () (names, iter, env1) q r rest h).2 rfl hq
  intro _ ⟨ns, it, ev⟩ callCore hcall q0 w0 mid0 hrun
  obtain ⟨u0, hu0⟩ := member_prefix
    (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun
  refine ⟨⟨u0, hu0⟩, ?_⟩
  intro hev hq'
  dsimp only at hev hrun ⊢
  subst ev
  rw [inductive.literal_has_occ_loop]
  obtain ⟨⟨o, it1⟩, hnext, hrun⟩ := bind_lift_ok hrun
  rw [hnext, bind_ok]
  cases o with
  | none => exact (MBody.evalWith_lift_ok hrun).1
  | some text =>
    dsimp only at hrun
    obtain ⟨m, hm, hrun⟩ := bind_lift_ok hrun
    have mEq : m = alloc.sync.Arc.deref env1.name_map := by
      simpa [env.Environment.impl.name_map] using (Result.ok_injective hm).symm
    subst mEq
    obtain ⟨o1, mid1, getRun, hrun⟩ := bind_body_ok hrun
    have getEq := mapGet_Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32 hmap hq' getRun
    obtain ⟨pre1, hpre1⟩ := body_prefix _ _ getRun
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre1 ▸ hq')
    cases o1 with
    | none =>
      have hrec := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl hq1
      simp [hm, getEq]
      exact hrec
    | some n =>
      dsimp only at hrun
      obtain ⟨b, hb, hrun⟩ := bind_lift_ok hrun
      by_cases hbt : b = true
      · replace hrun := (evalWith_dite_pos hbt).symm.trans hrun
        simp [hm, getEq, hb, hbt]
        exact (Result.ok_injective (MBody.evalWith_lift_ok hrun).1).symm
      · replace hrun := (evalWith_dite_neg hbt).symm.trans hrun
        have hrec := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl hq1
        simp [hm, getEq, hb, hbt]
        exact hrec

/-- `literal_has_occ` (`inductive.rs:205-214`): a legal twin run is the source's result. -/
theorem inductive.literal_has_occ_src {env1 : env.Environment} {literals : Slice Str} {names : Slice U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hmap : ∀ fm, (alloc.sync.Arc.deref env1.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.literal_has_occ env1 literals names).eval
      (Leap.Host.Twin.Body.Kernel.inductive.literal_has_occ env1 literals names).entry q = ok (r, rest)) :
    inductive.literal_has_occ env1 literals names = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.literal_has_occ.eq_body] at h
  obtain ⟨iter, iterEq, h⟩ := body_bind_lift_ok h
  unfold inductive.literal_has_occ
  rw [iterEq, bind_ok]
  exact inductive.literal_has_occ_loop_src hmap hq h

/-- The reads of `reject_nested_names`: the packed and extra arenas of the terms' scope, the name keys and the
names. -/
def NestedReadsOK (input : parse.Input) : Prop :=
  ArenaWF input.t.scope.packed ∧ ArenaWF input.t.scope.extra ∧ ArenaWF input.env.name_keys ∧
  ArenaWF input.env.names

/-- `reject_nested_names_loop` walks the subterms of a type and refuses a constant or projection owner under the
reserved root `_nested`; a legal twin run is the source's result. -/
theorem inductive.reject_nested_names_loop_src {todo : alloc.vec.Vec U32} {input : parse.Input} {nm : U32}
    {seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic) ×
      std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global × alloc.vec.Vec U32}
    (hpacked : ArenaWF input.t.scope.packed) (hextra : ArenaWF input.t.scope.extra)
    (hkeys : ArenaWF input.env.name_keys) (hnames : ArenaWF input.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.reject_nested_names_loop todo input nm seen).eval
      (Leap.Host.Twin.Body.Kernel.inductive.reject_nested_names_loop todo input nm seen).entry q = ok (r, rest)) :
    inductive.reject_nested_names_loop todo input nm seen = ok r := by
  have hn : NestedReadsOK input := ⟨hpacked, hextra, hkeys, hnames⟩
  obtain ⟨packed, extra, keys, names⟩ := hn
  rw [Leap.Host.Twin.Body.Kernel.inductive.reject_nested_names_loop.eq_body] at h
  refine (Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : alloc.vec.Vec U32 × parse.Input × U32 ×
        std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (q : Cursor pureSignature)
      (w : core.result.Result Unit (error_ast.Error error.Diagnostic) ×
        std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global × alloc.vec.Vec U32)
      (mid : Cursor pureSignature) =>
      (∃ used, q = used ++ mid) ∧
        (p.2.1 = input → AllReplies (LegalReply pureClosures own) q →
          inductive.reject_nested_names_loop p.1 p.2.1 p.2.2.1 p.2.2.2 = ok w)) _
    ?_ () (todo, input, nm, seen) q r rest h).2 rfl hq
  clear h
  intro _ ⟨td, inp, nm', sn⟩ callCore hcall q0 w0 mid0 hrun
  obtain ⟨u0, hu0⟩ := member_prefix
    (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun
  refine ⟨⟨u0, hu0⟩, ?_⟩
  intro hinp hq'
  dsimp only at hinp hrun ⊢
  subst inp
  rw [inductive.reject_nested_names_loop]
  obtain ⟨⟨o, td1⟩, hpop, hrun⟩ := bind_lift_ok hrun
  cases o with
  | none =>
    simp [hpop]
    exact Result.ok_injective (MBody.evalWith_lift_ok hrun).1
  | some e =>
    dsimp only at hrun
    obtain ⟨⟨b, sn1⟩, hins, hrun⟩ := bind_lift_ok hrun
    by_cases hb : b = true
    · replace hrun := (evalWith_dite_pos hb).symm.trans hrun
      obtain ⟨sc, hsc, hrun⟩ := bind_lift_ok hrun
      have scEq : sc = input.t.scope := (Result.ok_injective hsc).symm
      subst scEq
      obtain ⟨nv, mid1, viewRun, hrun⟩ := bind_body_ok hrun
      have viewEq := scope_backend.Storage.view_node_src packed extra hq' viewRun
      obtain ⟨pre1, hpre1⟩ := body_prefix _ _ viewRun
      have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre1 ▸ hq')
      cases nv with
      | Bound _ =>
        dsimp only at hrun
        obtain ⟨s1, mid2, s1Run, hrun⟩ := MBody.evalWith_bind_ok hrun
        obtain ⟨hs1, hmid2⟩ := MBody.evalWith_lift_ok s1Run
        subst hmid2
        obtain ⟨s2, hs2, hrun⟩ := bind_lift_ok hrun
        obtain ⟨s3, hs3, hrun⟩ := bind_lift_ok hrun
        obtain ⟨s4, hs4, hrun⟩ := bind_lift_ok hrun
        first | (simp only [Result.ok.injEq] at hs1; subst hs1) | (simp at hs1; subst hs1)
        first | (simp only [Result.ok.injEq] at hs2; subst hs2) | (simp at hs2; subst hs2)
        first | (simp only [Result.ok.injEq] at hs3; subst hs3) | (simp at hs3; subst hs3)
        cases s4 with
        | inl p =>
          have hrec := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl hq1
          simp at hs4
          try (subst hs4; simp [hpop, hins, hb, viewEq, term.Terms.Insts.CoreOpsDerefDerefStorage.deref]; exact hrec)
        | inr r4 =>
          have done := (MBody.evalWith_lift_ok hrun).1
          simp at hs4
          try (subst hs4; simp [hpop, hins, hb, viewEq, term.Terms.Insts.CoreOpsDerefDerefStorage.deref]; exact Result.ok_injective done)
      | Free _ =>
        dsimp only at hrun
        obtain ⟨s1, mid2, s1Run, hrun⟩ := MBody.evalWith_bind_ok hrun
        obtain ⟨hs1, hmid2⟩ := MBody.evalWith_lift_ok s1Run
        subst hmid2
        obtain ⟨s2, hs2, hrun⟩ := bind_lift_ok hrun
        obtain ⟨s3, hs3, hrun⟩ := bind_lift_ok hrun
        obtain ⟨s4, hs4, hrun⟩ := bind_lift_ok hrun
        first | (simp only [Result.ok.injEq] at hs1; subst hs1) | (simp at hs1; subst hs1)
        first | (simp only [Result.ok.injEq] at hs2; subst hs2) | (simp at hs2; subst hs2)
        first | (simp only [Result.ok.injEq] at hs3; subst hs3) | (simp at hs3; subst hs3)
        cases s4 with
        | inl p =>
          have hrec := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl hq1
          simp at hs4
          try (subst hs4; simp [hpop, hins, hb, viewEq, term.Terms.Insts.CoreOpsDerefDerefStorage.deref]; exact hrec)
        | inr r4 =>
          have done := (MBody.evalWith_lift_ok hrun).1
          simp at hs4
          try (subst hs4; simp [hpop, hins, hb, viewEq, term.Terms.Insts.CoreOpsDerefDerefStorage.deref]; exact Result.ok_injective done)
      | «Sort» _ =>
        dsimp only at hrun
        obtain ⟨s1, mid2, s1Run, hrun⟩ := MBody.evalWith_bind_ok hrun
        obtain ⟨hs1, hmid2⟩ := MBody.evalWith_lift_ok s1Run
        subst hmid2
        obtain ⟨s2, hs2, hrun⟩ := bind_lift_ok hrun
        obtain ⟨s3, hs3, hrun⟩ := bind_lift_ok hrun
        obtain ⟨s4, hs4, hrun⟩ := bind_lift_ok hrun
        first | (simp only [Result.ok.injEq] at hs1; subst hs1) | (simp at hs1; subst hs1)
        first | (simp only [Result.ok.injEq] at hs2; subst hs2) | (simp at hs2; subst hs2)
        first | (simp only [Result.ok.injEq] at hs3; subst hs3) | (simp at hs3; subst hs3)
        cases s4 with
        | inl p =>
          have hrec := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl hq1
          simp at hs4
          try (subst hs4; simp [hpop, hins, hb, viewEq, term.Terms.Insts.CoreOpsDerefDerefStorage.deref]; exact hrec)
        | inr r4 =>
          have done := (MBody.evalWith_lift_ok hrun).1
          simp at hs4
          try (subst hs4; simp [hpop, hins, hb, viewEq, term.Terms.Insts.CoreOpsDerefDerefStorage.deref]; exact Result.ok_injective done)
      | Const n u =>
        dsimp only at hrun
        obtain ⟨s1, mid2, s1Run, hrun⟩ := MBody.evalWith_bind_ok hrun
        obtain ⟨rooted, mid3, rootRun, s1Run⟩ := bind_body_ok s1Run
        have rootEq := env.Environment.has_root_src keys hq1 rootRun
        obtain ⟨pre3, hpre3⟩ := body_prefix _ _ rootRun
        have hq3 : AllReplies (LegalReply pureClosures own) mid3 := allReplies_suffix (hpre3 ▸ hq1)
        by_cases hr : rooted = true
        · replace s1Run := (evalWith_dite_pos hr).symm.trans s1Run
          obtain ⟨a, ha, s1Run⟩ := bind_lift_ok s1Run
          have aEq : a = input.env.names := (Result.ok_injective ha).symm
          subst aEq
          obtain ⟨i7, hi7, s1Run⟩ := bind_lift_ok s1Run
          obtain ⟨args, mid4, argsRun, s1Run⟩ := bind_body_ok s1Run
          have argsEq : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
              alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names i7 = ok args :=
            arena_index_transfer .ArcStr names.base hq3 argsRun
          obtain ⟨pre4, hpre4⟩ := body_prefix _ _ argsRun
          have hq4 : AllReplies (LegalReply pureClosures own) mid4 := allReplies_suffix (hpre4 ▸ hq3)
          obtain ⟨hs1, hmid2⟩ := MBody.evalWith_lift_ok s1Run
          subst hmid2
          obtain ⟨s2, hs2, hrun⟩ := bind_lift_ok hrun
          obtain ⟨s3, hs3, hrun⟩ := bind_lift_ok hrun
          obtain ⟨u0, hu0, hs1⟩ := bind_eq_ok hs1
          obtain ⟨u1, hu1, hs1⟩ := bind_eq_ok hs1
          obtain ⟨u2, hu2, hs1⟩ := bind_eq_ok hs1
          obtain ⟨u3, hu3, hs1⟩ := bind_eq_ok hs1
          obtain ⟨u4, hu4, hs1⟩ := bind_eq_ok hs1
          simp only [core.convert.IntoFrom.into] at hu4
          first | (simp only [Result.ok.injEq] at hs1; subst hs1) | (simp at hs1; subst hs1)
          first | (simp only [Result.ok.injEq] at hs2; subst hs2) | (simp at hs2; subst hs2)
          cases s3 with
          | inl p =>
            have hrec := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl hq4
            simp at hs3
            try (subst hs3; simp [hpop, hins, hb, viewEq, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, rootEq, hr, ha, hi7, argsEq, hu0, hu1, hu2, hu3, hu4]; exact hrec)
          | inr r4 =>
            have done := (MBody.evalWith_lift_ok hrun).1
            simp at hs3
            try (subst hs3; simp [hpop, hins, hb, viewEq, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, rootEq, hr, ha, hi7, argsEq, hu0, hu1, hu2, hu3, hu4]; exact Result.ok_injective done)
        · replace s1Run := (evalWith_dite_neg hr).symm.trans s1Run
          obtain ⟨hs1, hmid2⟩ := MBody.evalWith_lift_ok s1Run
          subst hmid2
          obtain ⟨s2, hs2, hrun⟩ := bind_lift_ok hrun
          obtain ⟨s3, hs3, hrun⟩ := bind_lift_ok hrun
          first | (simp only [Result.ok.injEq] at hs1; subst hs1) | (simp at hs1; subst hs1)
          first | (simp only [Result.ok.injEq] at hs2; subst hs2) | (simp at hs2; subst hs2)
          cases s3 with
          | inl p =>
            have hrec := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl hq3
            simp at hs3
            try (subst hs3; simp [hpop, hins, hb, viewEq, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, rootEq, hr]; exact hrec)
          | inr r4 =>
            have done := (MBody.evalWith_lift_ok hrun).1
            simp at hs3
            try (subst hs3; simp [hpop, hins, hb, viewEq, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, rootEq, hr]; exact Result.ok_injective done)
      | App x y =>
        dsimp only at hrun
        obtain ⟨s1, mid2, s1Run, hrun⟩ := MBody.evalWith_bind_ok hrun
        obtain ⟨hs1, hmid2⟩ := MBody.evalWith_lift_ok s1Run
        subst hmid2
        obtain ⟨s2, hs2, hrun⟩ := bind_lift_ok hrun
        obtain ⟨s3, hs3, hrun⟩ := bind_lift_ok hrun
        obtain ⟨s4, hs4, hrun⟩ := bind_lift_ok hrun
        first | (simp only [Result.ok.injEq] at hs1; subst hs1) | (simp at hs1; subst hs1)
        first | (simp only [Result.ok.injEq] at hs2; subst hs2) | (simp at hs2; subst hs2)
        obtain ⟨v0, hv0, hs3⟩ := bind_eq_ok hs3
        obtain ⟨v1, hv1, hs3⟩ := bind_eq_ok hs3
        first | (simp only [Result.ok.injEq] at hs3; subst hs3) | (simp at hs3; subst hs3)
        cases s4 with
        | inl p =>
          have hrec := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl hq1
          simp at hs4
          try (subst hs4; simp [hpop, hins, hb, viewEq, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, hv0, hv1]; exact hrec)
        | inr r4 =>
          have done := (MBody.evalWith_lift_ok hrun).1
          simp at hs4
          try (subst hs4; simp [hpop, hins, hb, viewEq, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, hv0, hv1]; exact Result.ok_injective done)
      | Lam x y =>
        dsimp only at hrun
        obtain ⟨s1, mid2, s1Run, hrun⟩ := MBody.evalWith_bind_ok hrun
        obtain ⟨hs1, hmid2⟩ := MBody.evalWith_lift_ok s1Run
        subst hmid2
        obtain ⟨s2, hs2, hrun⟩ := bind_lift_ok hrun
        obtain ⟨s3, hs3, hrun⟩ := bind_lift_ok hrun
        obtain ⟨s4, hs4, hrun⟩ := bind_lift_ok hrun
        first | (simp only [Result.ok.injEq] at hs1; subst hs1) | (simp at hs1; subst hs1)
        first | (simp only [Result.ok.injEq] at hs2; subst hs2) | (simp at hs2; subst hs2)
        obtain ⟨v0, hv0, hs3⟩ := bind_eq_ok hs3
        obtain ⟨v1, hv1, hs3⟩ := bind_eq_ok hs3
        first | (simp only [Result.ok.injEq] at hs3; subst hs3) | (simp at hs3; subst hs3)
        cases s4 with
        | inl p =>
          have hrec := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl hq1
          simp at hs4
          try (subst hs4; simp [hpop, hins, hb, viewEq, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, hv0, hv1]; exact hrec)
        | inr r4 =>
          have done := (MBody.evalWith_lift_ok hrun).1
          simp at hs4
          try (subst hs4; simp [hpop, hins, hb, viewEq, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, hv0, hv1]; exact Result.ok_injective done)
      | Pi x y =>
        dsimp only at hrun
        obtain ⟨s1, mid2, s1Run, hrun⟩ := MBody.evalWith_bind_ok hrun
        obtain ⟨hs1, hmid2⟩ := MBody.evalWith_lift_ok s1Run
        subst hmid2
        obtain ⟨s2, hs2, hrun⟩ := bind_lift_ok hrun
        obtain ⟨s3, hs3, hrun⟩ := bind_lift_ok hrun
        obtain ⟨s4, hs4, hrun⟩ := bind_lift_ok hrun
        first | (simp only [Result.ok.injEq] at hs1; subst hs1) | (simp at hs1; subst hs1)
        first | (simp only [Result.ok.injEq] at hs2; subst hs2) | (simp at hs2; subst hs2)
        obtain ⟨v0, hv0, hs3⟩ := bind_eq_ok hs3
        obtain ⟨v1, hv1, hs3⟩ := bind_eq_ok hs3
        first | (simp only [Result.ok.injEq] at hs3; subst hs3) | (simp at hs3; subst hs3)
        cases s4 with
        | inl p =>
          have hrec := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl hq1
          simp at hs4
          try (subst hs4; simp [hpop, hins, hb, viewEq, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, hv0, hv1]; exact hrec)
        | inr r4 =>
          have done := (MBody.evalWith_lift_ok hrun).1
          simp at hs4
          try (subst hs4; simp [hpop, hins, hb, viewEq, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, hv0, hv1]; exact Result.ok_injective done)
      | Let x y z =>
        dsimp only at hrun
        obtain ⟨s1, mid2, s1Run, hrun⟩ := MBody.evalWith_bind_ok hrun
        obtain ⟨hs1, hmid2⟩ := MBody.evalWith_lift_ok s1Run
        subst hmid2
        obtain ⟨s2, hs2, hrun⟩ := bind_lift_ok hrun
        obtain ⟨s3, hs3, hrun⟩ := bind_lift_ok hrun
        obtain ⟨s4, hs4, hrun⟩ := bind_lift_ok hrun
        obtain ⟨u0, hu0, hs1⟩ := bind_eq_ok hs1
        obtain ⟨u1, hu1, hs1⟩ := bind_eq_ok hs1
        obtain ⟨u2, hu2, hs1⟩ := bind_eq_ok hs1
        first | (simp only [Result.ok.injEq] at hs1; subst hs1) | (simp at hs1; subst hs1)
        simp only [hu0, hu1, hu2, bind_ok, Result.ok.injEq] at hs2
        subst hs2
        first | (simp only [Result.ok.injEq] at hs3; subst hs3) | (simp at hs3; subst hs3)
        cases s4 with
        | inl p =>
          have hrec := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl hq1
          simp at hs4
          try (subst hs4; simp [hpop, hins, hb, viewEq, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, hu0, hu1, hu2]; exact hrec)
        | inr r4 =>
          have done := (MBody.evalWith_lift_ok hrun).1
          simp at hs4
          try (subst hs4; simp [hpop, hins, hb, viewEq, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, hu0, hu1, hu2]; exact Result.ok_injective done)
      | Proj n i x =>
        dsimp only at hrun
        obtain ⟨s1, mid2, s1Run, hrun⟩ := MBody.evalWith_bind_ok hrun
        obtain ⟨rooted, mid3, rootRun, s1Run⟩ := bind_body_ok s1Run
        have rootEq := env.Environment.has_root_src keys hq1 rootRun
        obtain ⟨pre3, hpre3⟩ := body_prefix _ _ rootRun
        have hq3 : AllReplies (LegalReply pureClosures own) mid3 := allReplies_suffix (hpre3 ▸ hq1)
        by_cases hr : rooted = true
        · replace s1Run := (evalWith_dite_pos hr).symm.trans s1Run
          obtain ⟨a, ha, s1Run⟩ := bind_lift_ok s1Run
          have aEq : a = input.env.names := (Result.ok_injective ha).symm
          subst aEq
          obtain ⟨i7, hi7, s1Run⟩ := bind_lift_ok s1Run
          obtain ⟨args, mid4, argsRun, s1Run⟩ := bind_body_ok s1Run
          have argsEq : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
              alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names i7 = ok args :=
            arena_index_transfer .ArcStr names.base hq3 argsRun
          obtain ⟨pre4, hpre4⟩ := body_prefix _ _ argsRun
          have hq4 : AllReplies (LegalReply pureClosures own) mid4 := allReplies_suffix (hpre4 ▸ hq3)
          obtain ⟨hs1, hmid2⟩ := MBody.evalWith_lift_ok s1Run
          subst hmid2
          obtain ⟨s2, hs2, hrun⟩ := bind_lift_ok hrun
          obtain ⟨s3, hs3, hrun⟩ := bind_lift_ok hrun
          obtain ⟨u0, hu0, hs1⟩ := bind_eq_ok hs1
          obtain ⟨u1, hu1, hs1⟩ := bind_eq_ok hs1
          obtain ⟨u2, hu2, hs1⟩ := bind_eq_ok hs1
          obtain ⟨u3, hu3, hs1⟩ := bind_eq_ok hs1
          obtain ⟨u4, hu4, hs1⟩ := bind_eq_ok hs1
          simp only [core.convert.IntoFrom.into] at hu4
          first | (simp only [Result.ok.injEq] at hs1; subst hs1) | (simp at hs1; subst hs1)
          first | (simp only [Result.ok.injEq] at hs2; subst hs2) | (simp at hs2; subst hs2)
          cases s3 with
          | inl p =>
            have hrec := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl hq4
            simp at hs3
            try (subst hs3; simp [hpop, hins, hb, viewEq, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, rootEq, hr, ha, hi7, argsEq, hu0, hu1, hu2, hu3, hu4]; exact hrec)
          | inr r4 =>
            have done := (MBody.evalWith_lift_ok hrun).1
            simp at hs3
            try (subst hs3; simp [hpop, hins, hb, viewEq, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, rootEq, hr, ha, hi7, argsEq, hu0, hu1, hu2, hu3, hu4]; exact Result.ok_injective done)
        · replace s1Run := (evalWith_dite_neg hr).symm.trans s1Run
          obtain ⟨hs1, hmid2⟩ := MBody.evalWith_lift_ok s1Run
          subst hmid2
          obtain ⟨s2, hs2, hrun⟩ := bind_lift_ok hrun
          obtain ⟨s3, hs3, hrun⟩ := bind_lift_ok hrun
          obtain ⟨u0, hu0, hs1⟩ := bind_eq_ok hs1
          first | (simp only [Result.ok.injEq] at hs1; subst hs1) | (simp at hs1; subst hs1)
          first | (simp only [Result.ok.injEq] at hs2; subst hs2) | (simp at hs2; subst hs2)
          cases s3 with
          | inl p =>
            have hrec := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl hq3
            simp at hs3
            try (subst hs3; simp [hpop, hins, hb, viewEq, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, rootEq, hr, hu0]; exact hrec)
          | inr r4 =>
            have done := (MBody.evalWith_lift_ok hrun).1
            simp at hs3
            try (subst hs3; simp [hpop, hins, hb, viewEq, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, rootEq, hr, hu0]; exact Result.ok_injective done)
      | Nat =>
        dsimp only at hrun
        obtain ⟨s1, mid2, s1Run, hrun⟩ := MBody.evalWith_bind_ok hrun
        obtain ⟨hs1, hmid2⟩ := MBody.evalWith_lift_ok s1Run
        subst hmid2
        obtain ⟨s2, hs2, hrun⟩ := bind_lift_ok hrun
        obtain ⟨s3, hs3, hrun⟩ := bind_lift_ok hrun
        obtain ⟨s4, hs4, hrun⟩ := bind_lift_ok hrun
        first | (simp only [Result.ok.injEq] at hs1; subst hs1) | (simp at hs1; subst hs1)
        first | (simp only [Result.ok.injEq] at hs2; subst hs2) | (simp at hs2; subst hs2)
        first | (simp only [Result.ok.injEq] at hs3; subst hs3) | (simp at hs3; subst hs3)
        cases s4 with
        | inl p =>
          have hrec := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl hq1
          simp at hs4
          try (subst hs4; simp [hpop, hins, hb, viewEq, term.Terms.Insts.CoreOpsDerefDerefStorage.deref]; exact hrec)
        | inr r4 =>
          have done := (MBody.evalWith_lift_ok hrun).1
          simp at hs4
          try (subst hs4; simp [hpop, hins, hb, viewEq, term.Terms.Insts.CoreOpsDerefDerefStorage.deref]; exact Result.ok_injective done)
      | Str =>
        dsimp only at hrun
        obtain ⟨s1, mid2, s1Run, hrun⟩ := MBody.evalWith_bind_ok hrun
        obtain ⟨hs1, hmid2⟩ := MBody.evalWith_lift_ok s1Run
        subst hmid2
        obtain ⟨s2, hs2, hrun⟩ := bind_lift_ok hrun
        obtain ⟨s3, hs3, hrun⟩ := bind_lift_ok hrun
        obtain ⟨s4, hs4, hrun⟩ := bind_lift_ok hrun
        first | (simp only [Result.ok.injEq] at hs1; subst hs1) | (simp at hs1; subst hs1)
        first | (simp only [Result.ok.injEq] at hs2; subst hs2) | (simp at hs2; subst hs2)
        first | (simp only [Result.ok.injEq] at hs3; subst hs3) | (simp at hs3; subst hs3)
        cases s4 with
        | inl p =>
          have hrec := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl hq1
          simp at hs4
          try (subst hs4; simp [hpop, hins, hb, viewEq, term.Terms.Insts.CoreOpsDerefDerefStorage.deref]; exact hrec)
        | inr r4 =>
          have done := (MBody.evalWith_lift_ok hrun).1
          simp at hs4
          try (subst hs4; simp [hpop, hins, hb, viewEq, term.Terms.Insts.CoreOpsDerefDerefStorage.deref]; exact Result.ok_injective done)
    · replace hrun := (evalWith_dite_neg hb).symm.trans hrun
      have hrec := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl hq'
      simp [hpop, hins, hb]
      exact hrec

/-- `reject_nested_names` (`inductive.rs:1097-1132`): a legal twin run is the source's result. -/
theorem inductive.reject_nested_names_src {input : parse.Input} {nm e : U32}
    {seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {todo : alloc.vec.Vec U32} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic) ×
      std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global × alloc.vec.Vec U32}
    (hpacked : ArenaWF input.t.scope.packed) (hextra : ArenaWF input.t.scope.extra)
    (hkeys : ArenaWF input.env.name_keys) (hnames : ArenaWF input.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.reject_nested_names input nm e seen todo).eval
      (Leap.Host.Twin.Body.Kernel.inductive.reject_nested_names input nm e seen todo).entry q = ok (r, rest)) :
    inductive.reject_nested_names input nm e seen todo = ok r := by
  have hn : NestedReadsOK input := ⟨hpacked, hextra, hkeys, hnames⟩
  rw [Leap.Host.Twin.Body.Kernel.inductive.reject_nested_names.eq_body] at h
  obtain ⟨t1, ht1, h⟩ := body_bind_lift_ok h
  obtain ⟨t2, ht2, h⟩ := body_bind_lift_ok h
  unfold inductive.reject_nested_names
  rw [ht1, bind_ok, ht2, bind_ok]
  exact inductive.reject_nested_names_loop_src hpacked hextra hkeys hnames hq h

/-- The reads of `reject_block_nested_names`: those of `reject_nested_names` and the idle copy and minted views
`reject_copy_name` reads. -/
def BlockNestedReadsOK (input : parse.Input) : Prop :=
  NestedReadsOK input ∧ input.views.minted.flat = none ∧ input.views.copy_of.flat = none

/-- `reject_block_nested_names_loop` refuses a former or constructor named under `_nested`, a copy name, or a
type mentioning a `_nested` constant; a legal twin run is the source's result. -/
theorem inductive.reject_block_nested_names_loop_src
    {iter : core.iter.adapters.chain.Chain
      (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ind) inductive.reject_block_nested_names.closure)
      (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ctor)
        inductive.reject_block_nested_names.closure_1)}
    {input : parse.Input}
    {seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {todo : alloc.vec.Vec U32} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hn : BlockNestedReadsOK input)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.reject_block_nested_names_loop iter input seen todo).eval
      (Leap.Host.Twin.Body.Kernel.inductive.reject_block_nested_names_loop iter input seen todo).entry q =
        ok (r, rest)) :
    inductive.reject_block_nested_names_loop iter input seen todo = ok r := by
  obtain ⟨hnest, minted, copyOf⟩ := hn
  obtain ⟨packed, extra, keys, names⟩ := id hnest
  rw [Leap.Host.Twin.Body.Kernel.inductive.reject_block_nested_names_loop.eq_body] at h
  refine (Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : core.iter.adapters.chain.Chain
        (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ind) inductive.reject_block_nested_names.closure)
        (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ctor)
          inductive.reject_block_nested_names.closure_1) × parse.Input ×
        std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global × alloc.vec.Vec U32)
      (q : Cursor pureSignature) (w : core.result.Result Unit (error_ast.Error error.Diagnostic))
      (mid : Cursor pureSignature) =>
      (∃ used, q = used ++ mid) ∧
        (p.2.1 = input → AllReplies (LegalReply pureClosures own) q →
          inductive.reject_block_nested_names_loop p.1 p.2.1 p.2.2.1 p.2.2.2 = ok w)) _
    ?_ () (iter, input, seen, todo) q r rest h).2 rfl hq
  clear h
  intro _ ⟨it, inp, sn, td⟩ callCore hcall q0 w0 mid0 hrun
  obtain ⟨u0, hu0⟩ := member_prefix
    (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun
  refine ⟨⟨u0, hu0⟩, ?_⟩
  intro hinp hq'
  dsimp only at hinp hrun ⊢
  subst inp
  rw [inductive.reject_block_nested_names_loop]
  obtain ⟨⟨o, it1⟩, hnext, hrun⟩ := bind_lift_ok hrun
  rw [hnext, bind_ok]
  cases o with
  | none => exact (MBody.evalWith_lift_ok hrun).1
  | some d =>
    dsimp only at hrun
    obtain ⟨rooted, mid1, rootRun, hrun⟩ := bind_body_ok hrun
    have rootEq := env.Environment.has_root_src keys hq' rootRun
    obtain ⟨pre1, hpre1⟩ := body_prefix _ _ rootRun
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre1 ▸ hq')
    by_cases hr : rooted = true
    · replace hrun := (evalWith_dite_pos hr).symm.trans hrun
      obtain ⟨a, ha, hrun⟩ := bind_lift_ok hrun
      have aEq : a = input.env.names := (Result.ok_injective ha).symm
      subst aEq
      obtain ⟨i7, hi7, hrun⟩ := bind_lift_ok hrun
      obtain ⟨args, mid4, argsRun, hrun⟩ := bind_body_ok hrun
      have argsEq : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names i7 = ok args :=
        arena_index_transfer .ArcStr names.base hq1 argsRun
      have done := (MBody.evalWith_lift_ok hrun).1
      simp only [core.convert.IntoFrom.into] at done ⊢
      simp [rootEq, hr, ha, hi7, argsEq]
      exact done
    · replace hrun := (evalWith_dite_neg hr).symm.trans hrun
      obtain ⟨copy, mid2, copyRun, hrun⟩ := bind_body_ok hrun
      have copyEq := parse.views.Input.reject_copy_name_src keys names minted copyOf hq1 copyRun
      obtain ⟨pre2, hpre2⟩ := body_prefix _ _ copyRun
      have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hpre2 ▸ hq1)
      cases copy with
      | Err err =>
        have done := (MBody.evalWith_lift_ok hrun).1
        simp [rootEq, hr, copyEq]
        exact Result.ok_injective done
      | Ok u =>
        dsimp only at hrun
        obtain ⟨⟨r1, sn1, td1⟩, mid3, nestRun, hrun⟩ := bind_body_ok hrun
        have nestEq := inductive.reject_nested_names_src hnest.1 hnest.2.1 hnest.2.2.1 hnest.2.2.2 hq2 nestRun
        obtain ⟨pre3, hpre3⟩ := body_prefix _ _ nestRun
        have hq3 : AllReplies (LegalReply pureClosures own) mid3 := allReplies_suffix (hpre3 ▸ hq2)
        cases r1 with
        | Ok u' =>
          have hrec := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl hq3
          simp [rootEq, hr, copyEq, nestEq]
          exact hrec
        | Err err =>
          have done := (MBody.evalWith_lift_ok hrun).1
          simp [rootEq, hr, copyEq, nestEq]
          exact Result.ok_injective done

/-- `reject_block_nested_names` (`inductive.rs:997-1012`): a legal twin run is the source's result. -/
theorem inductive.reject_block_nested_names_src {input : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hn : BlockNestedReadsOK input)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.reject_block_nested_names input inds ctors).eval
      (Leap.Host.Twin.Body.Kernel.inductive.reject_block_nested_names input inds ctors).entry q = ok (r, rest)) :
    inductive.reject_block_nested_names input inds ctors = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.reject_block_nested_names.eq_body] at h
  obtain ⟨sn, hsn, h⟩ := body_bind_lift_ok h
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  obtain ⟨m, hm, h⟩ := body_bind_lift_ok h
  obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h
  obtain ⟨m1, hm1, h⟩ := body_bind_lift_ok h
  obtain ⟨c, hc, h⟩ := body_bind_lift_ok h
  unfold inductive.reject_block_nested_names
  rw [hsn, bind_ok, hi, bind_ok, hm, bind_ok, hi1, bind_ok, hm1, bind_ok, hc, bind_ok]
  exact inductive.reject_block_nested_names_loop_src hn hq h

/-- The state of `uniform_loop`. -/
abbrev UniformLoopState :=
  core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32) × term.Terms × env.Environment × U32 × Usize ×
    U32 × std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global × U32 ×
    small_args.Arguments × U32 × Bool × scope_backend.Storage × U32 × Bool × Bool × Slice U32

/-- `uniform_loop` checks that each of a constant's leading arguments is the bound variable of the matching
parameter; a legal twin run is the source's result. -/
theorem inductive.uniform_loop_src
    {iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)} {t : term.Terms}
    {env1 : env.Environment} {e : U32} {np : Usize} {depth : U32}
    {seen : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {f : U32} {args : small_args.Arguments} {n : U32} {empty : Bool} {s : scope_backend.Storage} {n1 : U32}
    {empty1 levelsMatch : Bool} {s1 : Slice U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra) (names : ArenaWF env1.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.uniform_loop iter t env1 e np depth seen f args n empty s n1 empty1
        levelsMatch s1).eval
      (Leap.Host.Twin.Body.Kernel.inductive.uniform_loop iter t env1 e np depth seen f args n empty s n1 empty1
        levelsMatch s1).entry q = ok (r, rest)) :
    inductive.uniform_loop iter t env1 e np depth seen f args n empty s n1 empty1 levelsMatch s1 = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.uniform_loop.eq_body] at h
  refine (Body.mutual_spec
    (spec := fun (_ : Unit) (p : UniformLoopState) (q : Cursor pureSignature)
      (w : core.result.Result Unit (error_ast.Error error.Diagnostic)) (mid : Cursor pureSignature) =>
      (∃ used, q = used ++ mid) ∧
        (p.2.1 = t → p.2.2.1 = env1 → AllReplies (LegalReply pureClosures own) q →
          inductive.uniform_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
            p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.1
            p.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 = ok w)) _
    ?_ () (iter, t, env1, e, np, depth, seen, f, args, n, empty, s, n1, empty1, levelsMatch, s1) q r rest h).2
    rfl rfl hq
  clear h
  intro _ ⟨it, t', ev, e', np', depth', sn, f', args', n', em, s', n1', em1, lm, s1'⟩ callCore hcall q0 w0 mid0 hrun
  obtain ⟨u0, hu0⟩ := member_prefix
    (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun
  refine ⟨⟨u0, hu0⟩, ?_⟩
  intro ht hev hq'
  dsimp only at ht hev hrun ⊢
  subst t' ev
  rw [inductive.uniform_loop]
  obtain ⟨⟨o, it1⟩, hnext, hrun⟩ := bind_lift_ok hrun
  rw [hnext, bind_ok]
  cases o with
  | none => exact (MBody.evalWith_lift_ok hrun).1
  | some pr =>
    obtain ⟨i, a⟩ := pr
    dsimp only at hrun
    obtain ⟨sc, hsc, hrun⟩ := bind_lift_ok hrun
    have scEq : sc = t.scope := (Result.ok_injective hsc).symm
    subst scEq
    obtain ⟨nv, mid1, viewRun, hrun⟩ := bind_body_ok hrun
    have viewEq := scope_backend.Storage.view_node_src packed extra hq' viewRun
    obtain ⟨pre1, hpre1⟩ := body_prefix _ _ viewRun
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre1 ▸ hq')
    obtain ⟨i1, hi1, hrun⟩ := bind_lift_ok hrun
    obtain ⟨i2, hi2, hrun⟩ := bind_lift_ok hrun
    obtain ⟨i3, hi3, hrun⟩ := bind_lift_ok hrun
    obtain ⟨b, hb, hrun⟩ := bind_lift_ok hrun
    by_cases hbt : b = true
    · replace hrun := (evalWith_dite_pos hbt).symm.trans hrun
      obtain ⟨na, hna, hrun⟩ := bind_lift_ok hrun
      have naEq : na = env1.names := (Result.ok_injective hna).symm
      subst naEq
      obtain ⟨i4, hi4, hrun⟩ := bind_lift_ok hrun
      obtain ⟨args1, mid2, argsRun, hrun⟩ := bind_body_ok hrun
      have argsEq : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord env1.names i4 = ok args1 :=
        arena_index_transfer .ArcStr names.base hq1 argsRun
      have done := (MBody.evalWith_lift_ok hrun).1
      simp only [core.convert.IntoFrom.into] at done ⊢
      simp [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, viewEq, hi1, hi2, hi3, hb, hbt, hna, hi4, argsEq]
      exact done
    · replace hrun := (evalWith_dite_neg hbt).symm.trans hrun
      have hrec := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl rfl hq1
      simp [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, viewEq, hi1, hi2, hi3, hb, hbt]
      exact hrec

private theorem result_bind_ok_of {α β : Type} {x : Result α} {f : α → Result β} {a : α} {w : β}
    (hx : x = ok a) (hf : f a = ok w) : (x >>= f) = ok w := by
  subst hx; simpa using hf

/-- The state of `uniform`. -/
abbrev UniformState :=
  term.Terms × env.Environment × U32 × Slice U32 × Slice U32 × Usize × U32 ×
    std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global

/-- `uniform` (`inductive.rs:337-397`) checks that the block's own formers occur only applied to the block
parameters and outside literal expansions and projection owners; a legal twin run is the source's result. -/
theorem inductive.uniform_src {t : term.Terms} {env1 : env.Environment} {e : U32} {names levels : Slice U32}
    {np : Usize} {depth : U32}
    {seen : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic) ×
      std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra) (levelArgs : ArenaWF t.scope.level_args)
    (hnames : ArenaWF env1.names)
    (hmap : ∀ fm, (alloc.sync.Arc.deref env1.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.uniform t env1 e names levels np depth seen).eval
      (Leap.Host.Twin.Body.Kernel.inductive.uniform t env1 e names levels np depth seen).entry q = ok (r, rest)) :
    inductive.uniform t env1 e names levels np depth seen = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.uniform.eq_body] at h
  refine (Body.mutual_spec
    (spec := fun (_ : Unit) (p : UniformState) (q : Cursor pureSignature)
      (w : core.result.Result Unit (error_ast.Error error.Diagnostic) ×
        std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global)
      (mid : Cursor pureSignature) =>
      (∃ used, q = used ++ mid) ∧
        (p.1 = t → p.2.1 = env1 → AllReplies (LegalReply pureClosures own) q →
          inductive.uniform p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
            p.2.2.2.2.2.2.2 = ok w)) _
    ?_ () (t, env1, e, names, levels, np, depth, seen) q r rest h).2 rfl rfl hq
  clear h
  intro _ ⟨t', ev, e', ns, lv, np', dp, sn⟩ callCore hcall q0 w0 mid0 hrun
  obtain ⟨u0, hu0⟩ := member_prefix
    (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun
  refine ⟨⟨u0, hu0⟩, ?_⟩
  intro ht hev hq'
  dsimp only at ht hev hrun ⊢
  subst t' ev
  rw [inductive.uniform]
  obtain ⟨⟨b, sn1⟩, hins, hrun⟩ := bind_lift_ok hrun
  by_cases hb : b = true
  · replace hrun := (evalWith_dite_pos hb).symm.trans hrun
    obtain ⟨⟨f, args⟩, mid1, spineRun, hrun⟩ := bind_body_ok hrun
    have spineEq := term.Terms.spine_src packed.base extra.base hq' spineRun
    obtain ⟨pre1, hpre1⟩ := body_prefix _ _ spineRun
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre1 ▸ hq')
    obtain ⟨sc, hsc, hrun⟩ := bind_lift_ok hrun
    have scEq : sc = t.scope := (Result.ok_injective hsc).symm
    subst scEq
    obtain ⟨nv, mid2, viewRun, hrun⟩ := bind_body_ok hrun
    have viewEq := scope_backend.Storage.view_node_src packed extra hq1 viewRun
    obtain ⟨pre2, hpre2⟩ := body_prefix _ _ viewRun
    have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hpre2 ▸ hq1)
    obtain ⟨s1, mid3, s1Run, hrun⟩ := MBody.evalWith_bind_ok hrun
    obtain ⟨pre3, hpre3⟩ := member_prefix (fun j x a b c hs => (hcall j x a b c hs).1) _ _ s1Run
    have hq3 : AllReplies (LegalReply pureClosures own) mid3 := allReplies_suffix (hpre3 ▸ hq2)
    simp [hins, hb, spineEq, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, viewEq]
    refine result_bind_ok_of (a := s1) ?_ ?_
    · cases nv with
      | Const n emp =>
        dsimp only at s1Run
        obtain ⟨c, hc, s1Run⟩ := bind_lift_ok s1Run
        by_cases hct : c = true
        · replace s1Run := (evalWith_dite_pos hct).symm.trans s1Run
          obtain ⟨a3, ha3, s1Run⟩ := bind_lift_ok s1Run
          by_cases hle : a3.len ≤ np'
          · replace s1Run := (evalWith_dite_pos hle).symm.trans s1Run
            have hleN : a3.val.length ≤ np'.val := by simpa using hle
            obtain ⟨lm, mlm, lmRun, s1Run⟩ := MBody.evalWith_bind_ok s1Run
            obtain ⟨plm, hplm⟩ := member_prefix (fun j x a b c hs => (hcall j x a b c hs).1) _ _ lmRun
            have hqlm : AllReplies (LegalReply pureClosures own) mlm := allReplies_suffix (hplm ▸ hq2)
            have lmEq : (if emp = true then core.slice.Slice.is_empty lv else
                scope_backend.Storage.with_const_universe_args
                  inductive.uniform.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool t.scope f lv) =
                ok lm := by
              by_cases he : emp = true
              · replace lmRun := (evalWith_dite_pos he).symm.trans lmRun
                rw [if_pos he]
                exact (MBody.evalWith_lift_ok lmRun).1
              · replace lmRun := (evalWith_dite_neg he).symm.trans lmRun
                rw [if_neg he]
                obtain ⟨sc3, hsc3, lmRun⟩ := bind_lift_ok lmRun
                have sc3Eq : sc3 = t.scope := (Result.ok_injective hsc3).symm
                subst sc3Eq
                exact scope_backend.Storage.with_const_universe_args.i3737062785_src packed.base levelArgs.base hq2
                  (MBody.evalWith_ofBody_ok lmRun)
            have lmN := lmEq
            simp at lmN
            obtain ⟨a5, ha5, s1Run⟩ := bind_lift_ok s1Run
            cases Result.ok_injective (ha5.symm.trans ha3)
            by_cases hne : (a3.len != np') = true
            · replace s1Run := (evalWith_dite_pos hne).symm.trans s1Run
              have hneN : ¬ a3.val.length = np'.val := by simpa using hne
              obtain ⟨na, hna, s1Run⟩ := bind_lift_ok s1Run
              have naEq : na = env1.names := (Result.ok_injective hna).symm
              subst naEq
              obtain ⟨i2, hi2, s1Run⟩ := bind_lift_ok s1Run
              obtain ⟨args1, ma1, argsRun, s1Run⟩ := bind_body_ok s1Run
              have argsEq : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
                  alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord env1.names i2 = ok args1 :=
                arena_index_transfer .ArcStr hnames.base hqlm argsRun
              have done := (MBody.evalWith_lift_ok s1Run).1
              simp only [core.convert.IntoFrom.into] at done ⊢
              simp [hc, hct, ha3, hleN, lmN, hneN, hna, hi2, argsEq]
              exact done
            · replace s1Run := (evalWith_dite_neg hne).symm.trans s1Run
              have hneN : a3.val.length = np'.val := by simpa using hne
              by_cases hlm : lm = true
              · replace s1Run := (evalWith_dite_pos hlm).symm.trans s1Run
                obtain ⟨a10, ha10, s1Run⟩ := bind_lift_ok s1Run
                by_cases hdp : dp < a10
                · replace s1Run := (evalWith_dite_pos hdp).symm.trans s1Run
                  have hdpN : dp.val < a10.val := by simpa using hdp
                  obtain ⟨na, hna, s1Run⟩ := bind_lift_ok s1Run
                  have naEq : na = env1.names := (Result.ok_injective hna).symm
                  subst naEq
                  obtain ⟨i2, hi2, s1Run⟩ := bind_lift_ok s1Run
                  obtain ⟨args1, ma1, argsRun, s1Run⟩ := bind_body_ok s1Run
                  have argsEq : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
                      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord env1.names i2 = ok args1 :=
                    arena_index_transfer .ArcStr hnames.base hqlm argsRun
                  have done := (MBody.evalWith_lift_ok s1Run).1
                  simp only [core.convert.IntoFrom.into] at done ⊢
                  simp [hc, hct, ha3, lmN, hneN, hlm, ha10, hdpN, hna, hi2, argsEq]
                  exact done
                · replace s1Run := (evalWith_dite_neg hdp).symm.trans s1Run
                  have hdpN : ¬ dp.val < a10.val := by simpa using hdp
                  obtain ⟨a11, ha11, s1Run⟩ := bind_lift_ok s1Run
                  cases Result.ok_injective (ha11.symm.trans ha3)
                  obtain ⟨a12, ha12, s1Run⟩ := bind_lift_ok s1Run
                  obtain ⟨a13, ha13, s1Run⟩ := bind_lift_ok s1Run
                  obtain ⟨rl, ml, loopRun, s1Run⟩ := bind_body_ok s1Run
                  have loopEq := inductive.uniform_loop_src packed extra hnames hqlm loopRun
                  have done := (MBody.evalWith_lift_ok s1Run).1
                  subst hlm
                  simp [hc, hct, ha3, lmN, hneN, ha10, hdpN, ha12, ha13, loopEq]
                  exact Result.ok_injective done
              · replace s1Run := (evalWith_dite_neg hlm).symm.trans s1Run
                obtain ⟨na, hna, s1Run⟩ := bind_lift_ok s1Run
                have naEq : na = env1.names := (Result.ok_injective hna).symm
                subst naEq
                obtain ⟨i2, hi2, s1Run⟩ := bind_lift_ok s1Run
                obtain ⟨args1, ma1, argsRun, s1Run⟩ := bind_body_ok s1Run
                have argsEq : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
                    alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord env1.names i2 = ok args1 :=
                  arena_index_transfer .ArcStr hnames.base hqlm argsRun
                have done := (MBody.evalWith_lift_ok s1Run).1
                simp only [core.convert.IntoFrom.into] at done ⊢
                simp [hc, hct, ha3, hleN, lmN, hneN, hlm, hna, hi2, argsEq]
                exact done
          · replace s1Run := (evalWith_dite_neg hle).symm.trans s1Run
            have hleN : ¬ a3.val.length ≤ np'.val := by simpa using hle
            have done := (MBody.evalWith_lift_ok s1Run).1
            simp [hc, hct, ha3, hleN]
            exact Result.ok_injective done
        · replace s1Run := (evalWith_dite_neg hct).symm.trans s1Run
          have done := (MBody.evalWith_lift_ok s1Run).1
          simp [hc, hct]
          exact Result.ok_injective done
      | _ =>
        exact (Result.ok_injective (MBody.evalWith_lift_ok s1Run).1) ▸ rfl
    · cases s1 with
      | inr pr =>
        dsimp only at hrun ⊢
        exact (MBody.evalWith_lift_ok hrun).1
      | inl seen2 =>
        dsimp only at hrun ⊢
        obtain ⟨sc2, hsc2, hrun⟩ := bind_lift_ok hrun
        have sc2Eq : sc2 = t.scope := (Result.ok_injective hsc2).symm
        subst sc2Eq
        obtain ⟨nv1, mv1, view1Run, hrun⟩ := bind_body_ok hrun
        have view1Eq := scope_backend.Storage.view_node_src packed extra hq3 view1Run
        obtain ⟨pv1, hpv1⟩ := body_prefix _ _ view1Run
        have hqv : AllReplies (LegalReply pureClosures own) mv1 := allReplies_suffix (hpv1 ▸ hq3)
        obtain ⟨s3, mb3, s3Run, hrun⟩ := MBody.evalWith_bind_ok hrun
        obtain ⟨pre4, hpre4⟩ := member_prefix (fun j x a b c hs => (hcall j x a b c hs).1) _ _ s3Run
        have hq4 : AllReplies (LegalReply pureClosures own) mb3 := allReplies_suffix (hpre4 ▸ hqv)
        simp [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, view1Eq]
        refine result_bind_ok_of (a := s3) ?_ ?_
        · cases nv1 with
          | App x y =>
            dsimp only at s3Run
            obtain ⟨⟨rr1, ss1⟩, mc1, callRun1, s3Run⟩ := bind_call_ok s3Run
            obtain ⟨⟨pc1, hpc1⟩, specC1⟩ := hcall () _ _ _ _ callRun1
            have hrec1 := specC1 rfl rfl hqv
            have hqc1 : AllReplies (LegalReply pureClosures own) mc1 := allReplies_suffix (hpc1 ▸ hqv)
            cases rr1 with
            | Ok u1 =>
              dsimp only at s3Run
              obtain ⟨⟨rr2, ss2⟩, mc2, callRun2, s3Run⟩ := bind_call_ok s3Run
              obtain ⟨⟨pc2, hpc2⟩, specC2⟩ := hcall () _ _ _ _ callRun2
              have hrec2 := specC2 rfl rfl hqc1
              have done := (MBody.evalWith_lift_ok s3Run).1
              simp [hrec1, hrec2]
              cases rr2 <;> simpa using done
            | Err e1 =>
              have done := (MBody.evalWith_lift_ok s3Run).1
              simp [hrec1]
              simpa using done
          | Let x y z =>
            dsimp only at s3Run
            obtain ⟨⟨rr1, ss1⟩, mc1, callRun1, s3Run⟩ := bind_call_ok s3Run
            obtain ⟨⟨pc1, hpc1⟩, specC1⟩ := hcall () _ _ _ _ callRun1
            have hrec1 := specC1 rfl rfl hqv
            have hqc1 : AllReplies (LegalReply pureClosures own) mc1 := allReplies_suffix (hpc1 ▸ hqv)
            cases rr1 with
            | Ok u1 =>
              dsimp only at s3Run
              obtain ⟨⟨rr2, ss2⟩, mc2, callRun2, s3Run⟩ := bind_call_ok s3Run
              obtain ⟨⟨pc2, hpc2⟩, specC2⟩ := hcall () _ _ _ _ callRun2
              have hrec2 := specC2 rfl rfl hqc1
              have hqc2 : AllReplies (LegalReply pureClosures own) mc2 := allReplies_suffix (hpc2 ▸ hqc1)
              cases rr2 with
              | Ok u2 =>
                dsimp only at s3Run
                obtain ⟨d3, hd3, s3Run⟩ := bind_lift_ok s3Run
                obtain ⟨⟨rr3, ss3⟩, mc3, callRun3, s3Run⟩ := bind_call_ok s3Run
                obtain ⟨⟨pc3, hpc3⟩, specC3⟩ := hcall () _ _ _ _ callRun3
                have hrec3 := specC3 rfl rfl hqc2
                have done := (MBody.evalWith_lift_ok s3Run).1
                simp [hrec1, hrec2, hd3, hrec3]
                cases rr3 <;> simpa using done
              | Err e2 =>
                have done := (MBody.evalWith_lift_ok s3Run).1
                simp [hrec1, hrec2]
                simpa using done
            | Err e1 =>
              have done := (MBody.evalWith_lift_ok s3Run).1
              simp [hrec1]
              simpa using done
          | Proj n i x =>
            dsimp only at s3Run
            obtain ⟨c, hc, s3Run⟩ := bind_lift_ok s3Run
            by_cases hct : c = true
            · replace s3Run := (evalWith_dite_pos hct).symm.trans s3Run
              have done := (MBody.evalWith_lift_ok s3Run).1
              simp only [core.convert.IntoFrom.into] at done ⊢
              simp [hc, hct]
              exact done
            · replace s3Run := (evalWith_dite_neg hct).symm.trans s3Run
              obtain ⟨⟨rr1, ss1⟩, mc1, callRun1, s3Run⟩ := bind_call_ok s3Run
              obtain ⟨⟨pc1, hpc1⟩, specC1⟩ := hcall () _ _ _ _ callRun1
              have hrec1 := specC1 rfl rfl hqv
              have done := (MBody.evalWith_lift_ok s3Run).1
              simp [hc, hct, hrec1]
              cases rr1 <;> simpa using done
          | Nat =>
            dsimp only at s3Run
            obtain ⟨lits, hlits, s3Run⟩ := bind_lift_ok s3Run
            obtain ⟨occ, mo, occRun, s3Run⟩ := bind_body_ok s3Run
            have occEq := inductive.literal_has_occ_src hmap hqv occRun
            have done := (MBody.evalWith_lift_ok s3Run).1
            simp only [core.convert.IntoFrom.into] at done ⊢
            simp [hlits, occEq]
            exact done
          | Str =>
            dsimp only at s3Run
            obtain ⟨lits, hlits, s3Run⟩ := bind_lift_ok s3Run
            obtain ⟨occ, mo, occRun, s3Run⟩ := bind_body_ok s3Run
            have occEq := inductive.literal_has_occ_src hmap hqv occRun
            have done := (MBody.evalWith_lift_ok s3Run).1
            simp only [core.convert.IntoFrom.into] at done ⊢
            simp [hlits, occEq]
            exact done
          | _ =>
            exact (Result.ok_injective (MBody.evalWith_lift_ok s3Run).1) ▸ rfl
        · cases s3 with
          | inr pr =>
            dsimp only at hrun ⊢
            exact (MBody.evalWith_lift_ok hrun).1
          | inl ab =>
            obtain ⟨ax, bx⟩ := ab
            dsimp only at hrun ⊢
            obtain ⟨⟨rr7, ss7⟩, mc7, callRun7, hrun⟩ := bind_call_ok hrun
            obtain ⟨⟨pc7, hpc7⟩, specC7⟩ := hcall () _ _ _ _ callRun7
            have hrec7 := specC7 rfl rfl hq4
            have hqc7 : AllReplies (LegalReply pureClosures own) mc7 := allReplies_suffix (hpc7 ▸ hq4)
            cases rr7 with
            | Ok u7 =>
              dsimp only at hrun
              obtain ⟨d8, hd8, hrun⟩ := bind_lift_ok hrun
              obtain ⟨⟨rr8, ss8⟩, mc8, callRun8, hrun⟩ := bind_call_ok hrun
              obtain ⟨⟨pc8, hpc8⟩, specC8⟩ := hcall () _ _ _ _ callRun8
              have hrec8 := specC8 rfl rfl hqc7
              have done := (MBody.evalWith_lift_ok hrun).1
              simp [hrec7, hd8, hrec8]
              cases rr8 <;> simpa using done
            | Err e7 =>
              have done := (MBody.evalWith_lift_ok hrun).1
              simp [hrec7] at done ⊢
              exact done
  · replace hrun := (evalWith_dite_neg hb).symm.trans hrun
    simp [hins, hb]
    exact Result.ok_injective (MBody.evalWith_lift_ok hrun).1


/-- `check_ctor_params_loop` checks each constructor's safety, universe parameters, parameter count and the
uniform occurrences of the block's formers in its type; a legal twin run is the source's result. -/
theorem inductive.check_ctor_params_loop_src {ps names levels : Slice U32} {iter : core.slice.iter.Iter inductive.Ctor}
    {input : parse.Input} {np : Usize} {unsafe_ : Bool}
    {seen : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (packed : ArenaWF input.t.scope.packed) (extra : ArenaWF input.t.scope.extra)
    (levelArgs : ArenaWF input.t.scope.level_args) (hnames : ArenaWF input.env.names)
    (hmap : ∀ fm, (alloc.sync.Arc.deref input.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.check_ctor_params_loop ps names levels iter input np unsafe_ seen).eval
      (Leap.Host.Twin.Body.Kernel.inductive.check_ctor_params_loop ps names levels iter input np unsafe_ seen).entry
        q = ok (r, rest)) :
    inductive.check_ctor_params_loop ps names levels iter input np unsafe_ seen = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.check_ctor_params_loop.eq_body] at h
  refine (Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : Slice U32 × Slice U32 × Slice U32 × core.slice.iter.Iter inductive.Ctor × parse.Input × Usize × Bool ×
        std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global)
      (q : Cursor pureSignature) (w : core.result.Result Unit (error_ast.Error error.Diagnostic))
      (mid : Cursor pureSignature) =>
      (∃ used, q = used ++ mid) ∧
        (p.2.2.2.2.1 = input → AllReplies (LegalReply pureClosures own) q →
          inductive.check_ctor_params_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
            p.2.2.2.2.2.2.2 = ok w)) _
    ?_ () (ps, names, levels, iter, input, np, unsafe_, seen) q r rest h).2 rfl hq
  clear h
  intro _ ⟨ps', ns, lv, it, inp, np', us, sn⟩ callCore hcall q0 w0 mid0 hrun
  obtain ⟨u0, hu0⟩ := member_prefix
    (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun
  refine ⟨⟨u0, hu0⟩, ?_⟩
  intro hinp hq'
  dsimp only at hinp hrun ⊢
  subst inp
  rw [inductive.check_ctor_params_loop]
  obtain ⟨⟨o, it1⟩, hnext, hrun⟩ := bind_lift_ok hrun
  rw [hnext, bind_ok]
  cases o with
  | none => exact (MBody.evalWith_lift_ok hrun).1
  | some c =>
    dsimp only at hrun
    by_cases hu : (c.d.unsafe_ != us) = true
    · replace hrun := (evalWith_dite_pos hu).symm.trans hrun
      have huN : ¬ c.d.unsafe_ = us := by simpa using hu
      have done := (MBody.evalWith_lift_ok hrun).1
      simp only [core.convert.IntoFrom.into] at done ⊢
      simp [huN]
      exact done
    · replace hrun := (evalWith_dite_neg hu).symm.trans hrun
      have huN : c.d.unsafe_ = us := by simpa using hu
      obtain ⟨pn, hpn, hrun⟩ := bind_lift_ok hrun
      by_cases hp : pn = true
      · replace hrun := (evalWith_dite_pos hp).symm.trans hrun
        have done := (MBody.evalWith_lift_ok hrun).1
        simp only [core.convert.IntoFrom.into] at done ⊢
        simp [huN, hpn, hp]
        exact done
      · replace hrun := (evalWith_dite_neg hp).symm.trans hrun
        by_cases hc : (c.params != np') = true
        · replace hrun := (evalWith_dite_pos hc).symm.trans hrun
          have hcN : ¬ c.params.val = np'.val := by simpa using hc
          have done := (MBody.evalWith_lift_ok hrun).1
          simp only [core.convert.IntoFrom.into] at done ⊢
          simp [huN, hpn, hp, hcN]
          exact done
        · replace hrun := (evalWith_dite_neg hc).symm.trans hrun
          have hcN : c.params.val = np'.val := by simpa using hc
          obtain ⟨⟨ru, sn1⟩, mid1, uniRun, hrun⟩ := bind_body_ok hrun
          have uniEq := inductive.uniform_src packed extra levelArgs hnames hmap hq' uniRun
          obtain ⟨pre1, hpre1⟩ := body_prefix _ _ uniRun
          have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre1 ▸ hq')
          cases ru with
          | Ok u =>
            have hrec := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl hq1
            simp [huN, hpn, hp, hcN, uniEq]
            exact hrec
          | Err err =>
            have done := (MBody.evalWith_lift_ok hrun).1
            simp [huN, hpn, hp, hcN, uniEq]
            exact Result.ok_injective done

/-- `check_ctor_params` (`inductive.rs:976-996`): a legal twin run is the source's result. -/
theorem inductive.check_ctor_params_src {input : parse.Input} {ctors : Slice inductive.Ctor} {ps : Slice U32}
    {np : Usize} {names levels : Slice U32} {unsafe_ : Bool} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (packed : ArenaWF input.t.scope.packed) (extra : ArenaWF input.t.scope.extra)
    (levelArgs : ArenaWF input.t.scope.level_args) (hnames : ArenaWF input.env.names)
    (hmap : ∀ fm, (alloc.sync.Arc.deref input.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.check_ctor_params input ctors ps np names levels unsafe_).eval
      (Leap.Host.Twin.Body.Kernel.inductive.check_ctor_params input ctors ps np names levels unsafe_).entry q =
        ok (r, rest)) :
    inductive.check_ctor_params input ctors ps np names levels unsafe_ = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.check_ctor_params.eq_body] at h
  obtain ⟨sn, hsn, h⟩ := body_bind_lift_ok h
  obtain ⟨it, hit, h⟩ := body_bind_lift_ok h
  unfold inductive.check_ctor_params
  rw [hsn, bind_ok, hit, bind_ok]
  exact inductive.check_ctor_params_loop_src packed extra levelArgs hnames hmap hq h

end Leap.Host.Transfer
