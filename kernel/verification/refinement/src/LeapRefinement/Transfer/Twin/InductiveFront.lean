module

public import LeapRefinement.Transfer.Twin.DeclarationM4
public import LeapRefinement.Transfer.Twin.ParseInstallM4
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

end Leap.Host.Transfer
