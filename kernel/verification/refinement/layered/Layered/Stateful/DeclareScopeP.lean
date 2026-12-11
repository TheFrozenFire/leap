import Layered.Check.UniverseScopeFrame
import Layered.Check.Unwind
import LeapRefinement.Transfer.Twin.DeclarationM4
import LeapRefinement.Transfer.Twin.VerifiedLevelScope
import LeapRefinement.Transfer.Twin.ScopeBackend

/-! Replay universe-mask reads and both fast universe-scope closures. -/

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors

private abbrev Masks := node_memo.NodeMemo (Option U128)
private abbrev ParamIds :=
  std.collections.hash.map.HashMap U32 U8 rustc_hash.FxBuildHasher alloc.alloc.Global

set_option maxHeartbeats 1500000 in
private theorem parse.level_mask_of_loop_src {levels : verified_arena.Arena level_ast.Univ}
    {masks : Masks} {ids : ParamIds} {todo : alloc.vec.Vec U32} {out : Masks × ParamIds}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : ArenaWF levels) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.level_mask_of_loop levels masks ids todo).eval
      (Twin.Body.Kernel.parse.level_mask_of_loop levels masks ids todo).entry q = Result.ok (out, rest)) :
    parse.level_mask_of_loop levels masks ids todo = Result.ok out := by
  rw [Twin.Body.Kernel.parse.level_mask_of_loop.eq_body] at run
  let spec (_ : Unit) (p : verified_arena.Arena level_ast.Univ × Masks × ParamIds × alloc.vec.Vec U32)
      (cursor : Cursor pureSignature) (result : Masks × ParamIds) (_ : Cursor pureSignature) :=
    ArenaWF p.1 → AllReplies (LegalReply pureSessionProgram.closures o) cursor →
      parse.level_mask_of_loop p.1 p.2.1 p.2.2.1 p.2.2.2 = Result.ok result
  refine Body.mutual_spec (spec := spec) _ ?_ () (levels, masks, ids, todo) q out rest run wf legal
  intro _ ⟨levels, masks, ids, todo⟩ _ ih cursor result tail run wf legal
  dsimp only at run wf ⊢
  rw [parse.level_mask_of_loop.eq_def]
  dsimp only
  obtain ⟨last, peek, run⟩ := bind_lift_ok run
  rw [peek, bind_ok]
  cases last with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some l =>
    dsimp only at run ⊢
    obtain ⟨index, firstCast, run⟩ := bind_lift_ok run
    obtain ⟨hit, get, run⟩ := bind_lift_ok run
    rw [firstCast, bind_ok, get, bind_ok]
    by_cases cached : core.option.Option.is_some hit = true
    · rw [ite_eq_left cached]
      replace run := (evalWith_dite_pos cached).symm.trans run
      obtain ⟨⟨_, todo'⟩, pop, run⟩ := bind_lift_ok run
      simp only [pop, bind_ok, Aeneas.Std.uncurry_apply_pair]
      exact ih () (levels, masks, ids, todo') _ _ _ (MBody.evalWith_call_ok run) wf legal
    rw [ite_eq_right cached]
    replace run := (evalWith_dite_neg cached).symm.trans run
    obtain ⟨indexAgain, cast, run⟩ := bind_lift_ok run
    have same : indexAgain = index := Result.ok_injective (cast.symm.trans firstCast)
    subst indexAgain
    simp only [bind_ok]
    obtain ⟨_, _, read, run⟩ := bind_body_ok run
    erw [arena_index_transfer .Univ wf.base legal read, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ read
    replace legal := allReplies_suffix (pre ▸ legal)
    obtain ⟨_, choose, run⟩ := bind_lift_ok run
    rw [choose, bind_ok]
    obtain ⟨⟨ids', todo', next⟩, step, run⟩ := bind_lift_ok run
    simp only [step, bind_ok, Aeneas.Std.uncurry_apply_pair]
    cases next with
    | none => exact ih () (levels, masks, ids', todo') _ _ _ (MBody.evalWith_call_ok run) wf legal
    | some mask =>
      dsimp only at run ⊢
      obtain ⟨indexAgain, cast, run⟩ := bind_lift_ok run
      have same : indexAgain = index := Result.ok_injective (cast.symm.trans firstCast)
      subst indexAgain
      obtain ⟨⟨_, masks'⟩, memo, run⟩ := bind_lift_ok run
      obtain ⟨⟨_, todo''⟩, pop, run⟩ := bind_lift_ok run
      simp only [memo, pop, bind_ok, Aeneas.Std.uncurry_apply_pair]
      exact ih () (levels, masks', ids', todo'') _ _ _ (MBody.evalWith_call_ok run) wf legal

private theorem parse.level_mask_of_src {levels : verified_arena.Arena level_ast.Univ}
    {masks : Masks} {ids : ParamIds} {l : U32} {out : U128 × Masks × ParamIds}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : ArenaWF levels) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.level_mask_of levels masks ids l).eval
      (Twin.Body.Kernel.parse.level_mask_of levels masks ids l).entry q = Result.ok (out, rest)) :
    parse.level_mask_of levels masks ids l = Result.ok out := by
  rw [Twin.Body.Kernel.parse.level_mask_of.eq_body] at run
  rw [parse.level_mask_of.eq_def]
  iterate 2
    obtain ⟨_, source, run⟩ := body_bind_lift_ok run
    rw [source, bind_ok]
  obtain ⟨_, index, run⟩ := body_bind_lift_ok run
  rw [index, bind_ok]
  obtain ⟨hit, source, run⟩ := body_bind_lift_ok run
  rw [source, bind_ok]
  cases hit with
  | some mask => exact (body_lift_ok run).1
  | none =>
    dsimp only at run ⊢
    obtain ⟨_, singleton, run⟩ := body_bind_lift_ok run
    rw [singleton, bind_ok]
    obtain ⟨⟨_, _⟩, _, scan, run⟩ := body_bind_ok run
    simp only [parse.level_mask_of_loop_src wf legal scan, bind_ok, Aeneas.Std.uncurry_apply_pair]
    simpa only [index, bind_ok, Aeneas.Std.uncurry_apply_pair] using (body_lift_ok run).1

private theorem parse.check_level_masks_loop_src {us : Slice U32}
    {levels : verified_arena.Arena level_ast.Univ} {masks : Masks} {ids : ParamIds}
    {declMask combined : U128} {i : Usize} {out : Bool × Bool × U128 × Masks × ParamIds}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : ArenaWF levels) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.check_level_masks_loop us levels masks ids declMask combined i).eval
      (Twin.Body.Kernel.parse.check_level_masks_loop us levels masks ids declMask combined i).entry q =
        Result.ok (out, rest)) :
    parse.check_level_masks_loop us levels masks ids declMask combined i = Result.ok out := by
  rw [Twin.Body.Kernel.parse.check_level_masks_loop.eq_body] at run
  let spec (_ : Unit) (p : Slice U32 × verified_arena.Arena level_ast.Univ × Masks × ParamIds × U128 × U128 × Usize)
      (cursor : Cursor pureSignature) (result : Bool × Bool × U128 × Masks × ParamIds) (_ : Cursor pureSignature) :=
    let (us, levels, masks, ids, declMask, combined, i) := p
    ArenaWF levels → AllReplies (LegalReply pureSessionProgram.closures o) cursor →
      parse.check_level_masks_loop us levels masks ids declMask combined i = Result.ok result
  refine Body.mutual_spec (spec := spec) _ ?_ () (us, levels, masks, ids, declMask, combined, i) q out rest run wf legal
  intro _ ⟨us, levels, masks, ids, declMask, combined, i⟩ _ ih cursor result tail run wf legal
  dsimp only at run wf ⊢
  rw [parse.check_level_masks_loop.eq_def]
  by_cases inRange : i < us.len
  · rw [ite_eq_left inRange]
    replace run := (evalWith_dite_pos inRange).symm.trans run
    obtain ⟨_, index, run⟩ := bind_lift_ok run
    rw [index, bind_ok]
    obtain ⟨⟨_, masks', ids'⟩, _, maskRun, run⟩ := bind_body_ok run
    simp only [parse.level_mask_of_src wf legal maskRun, bind_ok, Aeneas.Std.uncurry_apply_pair]
    obtain ⟨_, pre⟩ := body_prefix _ _ maskRun
    replace legal := allReplies_suffix (pre ▸ legal)
    obtain ⟨_, limit, run⟩ := bind_lift_ok run
    obtain ⟨flags, flagsRun, run⟩ := bind_lift_ok run
    rw [limit, bind_ok, flagsRun, bind_ok]
    by_cases overflow : (flags != 0#u128) = true
    · rw [ite_eq_left overflow]
      exact (MBody.evalWith_lift_ok ((evalWith_dite_pos overflow).symm.trans run)).1
    rw [ite_eq_right overflow]
    replace run := (evalWith_dite_neg overflow).symm.trans run
    obtain ⟨_, complement, run⟩ := bind_lift_ok run
    obtain ⟨bits, intersect, run⟩ := bind_lift_ok run
    rw [complement, bind_ok, intersect, bind_ok]
    by_cases forbidden : (bits != 0#u128) = true
    · rw [ite_eq_left forbidden]
      exact (MBody.evalWith_lift_ok ((evalWith_dite_pos forbidden).symm.trans run)).1
    rw [ite_eq_right forbidden]
    replace run := (evalWith_dite_neg forbidden).symm.trans run
    obtain ⟨acc, combine, run⟩ := bind_lift_ok run
    obtain ⟨step, advance, run⟩ := bind_lift_ok run
    rw [combine, bind_ok, advance, bind_ok]
    exact ih () (us, levels, masks', ids', declMask, acc, step) _ _ _ (MBody.evalWith_call_ok run) wf legal
  · rw [ite_eq_right inRange]
    exact (MBody.evalWith_lift_ok ((evalWith_dite_neg inRange).symm.trans run)).1

private theorem parse.check_level_masks_src {us : Slice U32}
    {levels : verified_arena.Arena level_ast.Univ} {masks : Masks} {ids : ParamIds}
    {declMask : U128} {out : (Bool × Bool × U128) × Masks × ParamIds}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : ArenaWF levels) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.check_level_masks us levels masks ids declMask).eval
      (Twin.Body.Kernel.parse.check_level_masks us levels masks ids declMask).entry q =
        Result.ok (out, rest)) :
    parse.check_level_masks us levels masks ids declMask = Result.ok out := by
  rw [Twin.Body.Kernel.parse.check_level_masks.eq_body] at run
  rw [parse.check_level_masks.eq_def]
  obtain ⟨⟨_, _, _, _, _⟩, _, scan, run⟩ := body_bind_ok run
  simp only [parse.check_level_masks_loop_src wf legal scan, bind_ok, Aeneas.Std.uncurry_apply_pair]
  exact (body_lift_ok run).1

private abbrev FastMaskClosure := parse.Input.params_within_fast.closure
private abbrev FastMaskResult := (Bool × Bool × U128) × FastMaskClosure × FastMaskClosure

private theorem fast_mask_call_src {f : FastMaskClosure} {us : Slice U32} {out : FastMaskResult}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : ArenaWF f.1) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.params_within_fast.closure.Insts.CoreOpsFunctionFnOnceTupleShared4SliceU32TupleBoolBoolU128.call_once f us).eval
      (Twin.Body.Kernel.parse.Input.params_within_fast.closure.Insts.CoreOpsFunctionFnOnceTupleShared4SliceU32TupleBoolBoolU128.call_once f us).entry q = Result.ok (out, rest)) :
    parse.Input.params_within_fast.closure.Insts.CoreOpsFunctionFnOnceTupleShared4SliceU32TupleBoolBoolU128.call_once f us = Result.ok out := by
  rw [Twin.Body.Kernel.parse.Input.params_within_fast.closure.Insts.CoreOpsFunctionFnOnceTupleShared4SliceU32TupleBoolBoolU128.call_once.eq_body] at run
  rcases f with ⟨arena, ids, masks, mask⟩
  erw [parse.Input.params_within_fast.closure.Insts.CoreOpsFunctionFnOnceTupleShared4SliceU32TupleBoolBoolU128.call_once.eq_def]
  try dsimp only at run
  change (Aeneas.Std.bind (parse.check_level_masks us arena masks ids mask) _) = _
  obtain ⟨⟨_, _, _⟩, _, scan, run⟩ := body_bind_ok run
  erw [parse.check_level_masks_src wf legal scan, bind_ok]
  exact (body_lift_ok run).1

private theorem fast_mask_packed_src {s : scope_backend.Storage} {p : scope_backend.PackedNode}
    {f : FastMaskClosure} {out : FastMaskResult} {o : Option InputId} {q rest : Cursor pureSignature}
    (levels : ArenaWF f.1) (args : ArenaWF s.level_args)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.with_const_universe_args_from_packed0TupleBoolBoolU128params_within_fastclosure s p f).eval
      (Twin.Body.Kernel.scope_backend.Storage.with_const_universe_args_from_packed0TupleBoolBoolU128params_within_fastclosure s p f).entry q = Result.ok (out, rest)) :
    scope_backend.Storage.with_const_universe_args_from_packed0TupleBoolBoolU128params_within_fastclosure s p f = Result.ok out := by
  rw [Twin.Body.Kernel.scope_backend.Storage.with_const_universe_args_from_packed0TupleBoolBoolU128params_within_fastclosure.eq_body] at run
  rcases f with ⟨arena, ids, masks, mask⟩
  erw [scope_backend.Storage.with_const_universe_args_from_packed0TupleBoolBoolU128params_within_fastclosure.eq_def]
  try dsimp only at run
  change (Aeneas.Std.bind (p.decode_const_levels) _) = _
  obtain ⟨tag, decode, run⟩ := body_bind_lift_ok run
  erw [decode, bind_ok]
  cases tag <;> dsimp only at run ⊢
  case' Pooled =>
    obtain ⟨_, _, read, run⟩ := body_bind_ok run
    erw [scope_backend.Storage.level_args_at_src args legal read, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ read
    replace legal := allReplies_suffix (pre ▸ legal)
  all_goals
    obtain ⟨_, slice, run⟩ := body_bind_lift_ok run
    erw [slice, bind_ok]
    obtain ⟨_, _, scan, run⟩ := body_bind_ok run
    erw [fast_mask_call_src levels legal scan, bind_ok]
    exact (body_lift_ok run).1

/-- Compute the constant’s universe mask from its levels using the fast scope-check closure. -/
theorem fast_mask_view_src {s : scope_backend.StorageView} {e : U32}
    {f : FastMaskClosure} {out : FastMaskResult} {o : Option InputId} {q rest : Cursor pureSignature}
    (levels : ArenaWF f.1) (packed : ArenaWF s.storage.packed) (args : ArenaWF s.storage.level_args)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.StorageView.with_const_universe_args0TupleBoolBoolU128params_within_fastclosure s e f).eval
      (Twin.Body.Kernel.scope_backend.StorageView.with_const_universe_args0TupleBoolBoolU128params_within_fastclosure s e f).entry q = Result.ok (out, rest)) :
    scope_backend.StorageView.with_const_universe_args0TupleBoolBoolU128params_within_fastclosure s e f = Result.ok out := by
  rw [Twin.Body.Kernel.scope_backend.StorageView.with_const_universe_args0TupleBoolBoolU128params_within_fastclosure.eq_body] at run
  rcases f with ⟨arena, ids, masks, mask⟩
  erw [scope_backend.StorageView.with_const_universe_args0TupleBoolBoolU128params_within_fastclosure.eq_def]
  try dsimp only at run
  change (Aeneas.Std.bind (scope_backend.StorageView.packed_ref s e) _) = _
  obtain ⟨_, _, read, run⟩ := body_bind_ok run
  erw [scope_backend.StorageView.packed_ref_src packed legal read, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ read
  obtain ⟨_, _, scan, run⟩ := body_bind_ok run
  erw [fast_mask_packed_src levels args (allReplies_suffix (pre ▸ legal)) scan, bind_ok]
  exact (body_lift_ok run).1

/-- Replay the same mask computation in the other fast scope-check loop. -/
theorem fast_mask_view_alt_src {s : scope_backend.StorageView} {e : U32}
    {f : parse.Input.params_within_fast.closure_1} {out : FastMaskResult} {o : Option InputId} {q rest : Cursor pureSignature}
    (levels : ArenaWF f.1) (packed : ArenaWF s.storage.packed) (args : ArenaWF s.storage.level_args)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.StorageView.with_const_universe_args0TupleBoolBoolU128params_within_fastclosure_1 s e f).eval
      (Twin.Body.Kernel.scope_backend.StorageView.with_const_universe_args0TupleBoolBoolU128params_within_fastclosure_1 s e f).entry q = Result.ok (out, rest)) :
    scope_backend.StorageView.with_const_universe_args0TupleBoolBoolU128params_within_fastclosure_1 s e f = Result.ok out := by
  exact fast_mask_view_src levels packed args legal run

/-- Read the polymorphic bit and dispatch to the parameter mask loop. -/
theorem parse.Input.params_within_fast_of_loop_src
    {s : parse.Input} {root : U32} {params : Slice U32} {out : Bool × parse.Input}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (packed : ArenaWF s.t.scope.packed)
    (loopSrc : ∀ {it : core.slice.iter.Iter U32} {x : Sum (Bool × parse.Input) parse.Input}
        {q rest : Cursor pureSignature}, AllReplies (LegalReply pureSessionProgram.closures o) q →
      (Twin.Body.Kernel.parse.Input.params_within_fast_loop0 params s root 0#u128 it).eval
        (Twin.Body.Kernel.parse.Input.params_within_fast_loop0 params s root 0#u128 it).entry q =
        Result.ok (x, rest) →
      parse.Input.params_within_fast_loop0 params s root 0#u128 it = Result.ok x)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.params_within_fast s root params).eval
      (Twin.Body.Kernel.parse.Input.params_within_fast s root params).entry q = Result.ok (out, rest)) :
    s.params_within_fast root params = Result.ok out := by
  rw [Twin.Body.Kernel.parse.Input.params_within_fast.eq_body] at run
  rw [parse.Input.params_within_fast.eq_def]
  obtain ⟨storage, derefRun, run⟩ := body_bind_lift_ok run
  have eq : storage = s.t.scope := (Result.ok_injective derefRun).symm
  subst storage
  rw [derefRun, bind_ok]
  obtain ⟨poly, _, read, run⟩ := body_bind_ok run
  rw [scope_backend.Storage.polymorphic_at_src packed legal read, bind_ok]
  by_cases polymorphic : poly = true
  · rw [ite_eq_left polymorphic]
    replace run := (body_dite_pos polymorphic).symm.trans run
    obtain ⟨_, pre⟩ := body_prefix _ _ read
    obtain ⟨_, iter, run⟩ := body_bind_lift_ok run
    rw [iter, bind_ok]
    obtain ⟨_, _, scan, run⟩ := body_bind_ok run
    rw [loopSrc (allReplies_suffix (pre ▸ legal)) scan, bind_ok]
    exact (body_lift_ok run).1
  · rw [ite_eq_right polymorphic]
    exact (body_lift_ok ((body_dite_neg polymorphic).symm.trans run)).1

private abbrev Seen := std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global
private abbrev Todo := alloc.vec.Vec U32

private abbrev ParamsConstSrc (o : Option InputId) :=
  ∀ {s : scope_backend.Storage} {t : term.Terms} {ps : Slice U32} {e : U32}
    {out : Bool} {q rest : Cursor pureSignature},
    TermStoreWF s → ArenaWF t.u.levels → AllReplies (LegalReply pureSessionProgram.closures o) q →
    (Twin.Body.Kernel.scope_backend.Storage.with_const_universe_args.i1914011973.LeapRefinement.Host.Twin.Bodies.L005_1
      s e (t, ps)).eval
      (Twin.Body.Kernel.scope_backend.Storage.with_const_universe_args.i1914011973.LeapRefinement.Host.Twin.Bodies.L005_1
        s e (t, ps)).entry q = Result.ok (out, rest) →
    scope_backend.Storage.with_const_universe_args
      inductive.params_within.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool s e (t, ps) = Result.ok out

private abbrev ParamsCheck := inductive.params_within.closure.closure
private abbrev ParamIter := core.slice.iter.Iter U32

private theorem params_check_src {t : term.Terms} {params : Slice U32} {u : U32}
    {out : Bool × ParamsCheck} {o : Option InputId} {q rest : Cursor pureSignature}
    (levels : ArenaWF t.u.levels) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.inductive.params_within.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut (t, params) u).eval
      (Twin.Body.Kernel.inductive.params_within.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut (t, params) u).entry q =
        Result.ok (out, rest)) :
    inductive.params_within.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut (t, params) u =
      Result.ok out ∧ out.2 = (t, params) := by
  erw [Twin.Body.Kernel.inductive.params_within.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut.eq_body] at run
  erw [inductive.params_within.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut.eq_def]
  obtain ⟨_, _, allowed, run⟩ := body_bind_ok run
  change (Aeneas.Std.bind (t.u.level_allowed u params) _) = _ ∧ _
  erw [term.Universes.level_allowed_src levels legal allowed, bind_ok]
  have finish := (body_lift_ok run).1
  cases Result.ok_injective finish
  exact ⟨rfl, rfl⟩

private noncomputable abbrev ParamsAny (it : ParamIter) (c : ParamsCheck) :=
  StdModel.any (core.iter.traits.iterator.IteratorSliceIter U32)
    inductive.params_within.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool it c

set_option maxHeartbeats 1200000 in
private theorem params_any_src {c : ParamsCheck} {it : ParamIter}
    {out : Bool × ParamIter} {o : Option InputId} {q rest : Cursor pureSignature}
    (levels : ArenaWF c.1.u.levels) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.StdModel.any.i1532174455.LeapRefinement.Host.Twin.Bodies.L004_1 it c).eval
      (Twin.Body.StdModel.any.i1532174455.LeapRefinement.Host.Twin.Bodies.L004_1 it c).entry q = Result.ok (out, rest)) :
    ParamsAny it c = Result.ok out := by
  erw [Twin.Body.StdModel.any.i1532174455.LeapRefinement.Host.Twin.Bodies.L004_1.eq_body] at run
  let spec (_ : Unit) (p : ParamIter × ParamsCheck)
      (q : Cursor pureSignature) (out : Bool × ParamIter) (_ : Cursor pureSignature) :=
    ArenaWF p.2.1.u.levels → AllReplies (LegalReply pureSessionProgram.closures o) q →
      ParamsAny p.1 p.2 = Result.ok out
  refine Body.mutual_spec (spec := spec) _ ?_ () (it, c) q out rest run levels legal
  intro _ ⟨it, t, params⟩ cc ih cursor out tail run levels legal
  unfold ParamsAny
  erw [StdModel.any.eq_def]
  obtain ⟨⟨entry, it'⟩, next, run⟩ := bind_lift_ok run
  erw [next, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases entry with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some u =>
    dsimp only at run ⊢
    obtain ⟨⟨rejected, c'⟩, _, check, run⟩ := bind_body_ok run
    obtain ⟨checkEq, rfl⟩ := params_check_src levels legal check
    erw [checkEq, bind_ok]
    change (if rejected = true then Result.ok (true, it') else ParamsAny it' (t, params)) = _
    by_cases bad : rejected = true
    · rw [ite_eq_left bad]
      exact (MBody.evalWith_lift_ok ((evalWith_dite_pos bad).symm.trans run)).1
    · rw [ite_eq_right bad]
      obtain ⟨_, pre⟩ := body_prefix _ _ check
      exact ih () (it', t, params) _ _ _ (MBody.evalWith_call_ok ((evalWith_dite_neg bad).symm.trans run))
        levels (allReplies_suffix (pre ▸ legal))

private theorem params_once_src {c : inductive.params_within.closure} {us : Slice U32}
    {out : Bool} {o : Option InputId} {q rest : Cursor pureSignature}
    (levels : ArenaWF c.1.u.levels) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.inductive.params_within.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once c us).eval
      (Twin.Body.Kernel.inductive.params_within.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once c us).entry q =
        Result.ok (out, rest)) :
    inductive.params_within.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once c us =
      Result.ok out := by
  erw [Twin.Body.Kernel.inductive.params_within.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once.eq_body] at run
  erw [inductive.params_within.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once.eq_def]
  rcases c with ⟨t, ps⟩
  dsimp only at run ⊢
  obtain ⟨it, iter, run⟩ := body_bind_lift_ok run
  change (Aeneas.Std.bind (core.slice.Slice.iter us) _) = _
  erw [iter, bind_ok]
  obtain ⟨_, _, scan, run⟩ := body_bind_ok run
  change (Aeneas.Std.bind (ParamsAny it (t, ps)) _) = _
  erw [params_any_src levels legal scan, bind_ok]
  exact (body_lift_ok run).1

private theorem params_const_src {o : Option InputId} : ParamsConstSrc o := by
  intro s t ps e out q rest wf levels legal run
  erw [Twin.Body.Kernel.scope_backend.Storage.with_const_universe_args.i1914011973.LeapRefinement.Host.Twin.Bodies.L005_1.eq_body] at run
  erw [scope_backend.Storage.with_const_universe_args.eq_def]
  obtain ⟨_, cast, run⟩ := body_bind_lift_ok run
  erw [cast, bind_ok]
  obtain ⟨_, _, read, run⟩ := body_bind_ok run
  erw [arena_index_transfer .PackedNode wf.packed.base legal read, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ read
  replace legal := allReplies_suffix (pre ▸ legal)
  erw [Twin.Body.Kernel.scope_backend.Storage.with_const_universe_args_from_packed.i3651017524.LeapRefinement.Host.Twin.Bodies.L005_1.eq_body] at run
  erw [scope_backend.Storage.with_const_universe_args_from_packed.eq_def]
  obtain ⟨tag, decode, run⟩ := body_bind_lift_ok run
  erw [decode, bind_ok]
  cases tag <;> dsimp only at run ⊢
  case' Pooled =>
    obtain ⟨_, _, read, run⟩ := body_bind_ok run
    erw [scope_backend.Storage.level_args_at_src wf.level_args legal read, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ read
    replace legal := allReplies_suffix (pre ▸ legal)
  all_goals
    obtain ⟨_, slice, run⟩ := body_bind_lift_ok run
    erw [slice, bind_ok]
    exact params_once_src levels legal run

set_option hygiene false in
local macro "params_tail" : tactic => `(tactic| (
  obtain ⟨stepEq, rfl⟩ := MBody.evalWith_lift_ok stepRun
  first
  | (have e : Result.ok _ = Result.ok branch := stepEq
     change Aeneas.Std.bind (Result.ok _) _ = _
     rw [e, bind_ok])
  | erw [stepEq, bind_ok]
  obtain ⟨action, finish, tailRun⟩ := bind_lift_ok tailRun
  first
  | (have e : Result.ok _ = Result.ok action := finish
     change Aeneas.Std.bind (Result.ok _) _ = _
     rw [e, bind_ok])
  | erw [finish, bind_ok]
  cases action with
  | inl triple =>
    obtain ⟨terms, todo', seen'⟩ := triple
    have e : terms = t := by
      unwind stepEq
      all_goals
        cases Result.ok_injective stepEq
        first
        | (cases Result.ok_injective finish <;> rfl)
        | (unwind finish; all_goals (cases Result.ok_injective finish <;> rfl))
    subst terms
    exact ih () (ps, todo', t, seen') _ _ _ (MBody.evalWith_call_ok tailRun) wf levels legal
  | inr b =>
    exact (MBody.evalWith_lift_ok tailRun).1
))

set_option maxHeartbeats 2500000 in
private theorem params_within_loop_src {ps : Slice U32} {t : term.Terms}
    {todo : Todo} {seen : Seen} {out : Bool} {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF t.scope) (levels : ArenaWF t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.inductive.params_within_loop ps todo t seen).eval
      (Twin.Body.Kernel.inductive.params_within_loop ps todo t seen).entry q = Result.ok (out, rest)) :
    inductive.params_within_loop ps todo t seen = Result.ok out := by
  erw [Twin.Body.Kernel.inductive.params_within_loop.eq_body] at run
  let spec (_ : Unit) (p : Slice U32 × Todo × term.Terms × Seen)
      (q : Cursor pureSignature) (out : Bool) (_ : Cursor pureSignature) :=
    let (ps, todo, t, seen) := p
    TermStoreWF t.scope → ArenaWF t.u.levels → AllReplies (LegalReply pureSessionProgram.closures o) q →
      inductive.params_within_loop ps todo t seen = Result.ok out
  refine Body.mutual_spec (spec := spec) _ ?_ () (ps, todo, t, seen) q out rest run wf levels legal
  intro _ ⟨ps, todo, t, seen⟩ cc ih cursor out tail run wf levels legal
  erw [inductive.params_within_loop.eq_def]
  obtain ⟨⟨entry, todo⟩, pop, run⟩ := bind_lift_ok run
  erw [pop, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases entry with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some e =>
    dsimp only at run ⊢
    obtain ⟨store, derefRun, run⟩ := bind_lift_ok run
    have eq : store = t.scope := (Result.ok_injective derefRun).symm
    subst store
    erw [derefRun, bind_ok]
    obtain ⟨poly, _, inspect, run⟩ := bind_body_ok run
    erw [scope_backend.Storage.polymorphic_at_src wf.packed legal inspect, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ inspect
    replace legal := allReplies_suffix (pre ▸ legal)
    by_cases polymorphic : poly = true
    · rw [ite_eq_left polymorphic]
      replace run := (evalWith_dite_pos polymorphic).symm.trans run
      obtain ⟨⟨fresh, seen'⟩, inserted, run⟩ := bind_lift_ok run
      erw [inserted, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      by_cases isFresh : fresh = true
      · rw [ite_eq_left isFresh]
        replace run := (evalWith_dite_pos isFresh).symm.trans run
        obtain ⟨store, derefRun, run⟩ := bind_lift_ok run
        have eq : store = t.scope := (Result.ok_injective derefRun).symm
        subst store
        simp only [bind_ok]
        obtain ⟨node, _, view, run⟩ := bind_body_ok run
        erw [scope_backend.Storage.view_node_src wf.packed wf.extra legal view, bind_ok]
        obtain ⟨_, pre⟩ := body_prefix _ _ view
        replace legal := allReplies_suffix (pre ▸ legal)
        cases node
        all_goals dsimp only at run ⊢
        all_goals obtain ⟨branch, _, stepRun, tailRun⟩ := MBody.evalWith_bind_ok run
        case «Sort» l =>
          obtain ⟨allowed, _, check, stepRun⟩ := bind_body_ok stepRun
          rw [term.Universes.level_allowed_src levels legal check, bind_ok]
          obtain ⟨_, pre⟩ := body_prefix _ _ check
          replace legal := allReplies_suffix (pre ▸ legal)
          cases allowed
          all_goals params_tail
        case Const n empty _ =>
          by_cases isEmpty : empty = true
          · rw [ite_eq_left isEmpty]
            replace stepRun := (evalWith_dite_pos isEmpty).symm.trans stepRun
            params_tail
          · rw [ite_eq_right isEmpty]
            replace stepRun := (evalWith_dite_neg isEmpty).symm.trans stepRun
            obtain ⟨store, derefRun, stepRun⟩ := bind_lift_ok stepRun
            have eq : store = t.scope := (Result.ok_injective derefRun).symm
            subst store
            change (Aeneas.Std.bind (Aeneas.Std.bind
              (scope_backend.Storage.with_const_universe_args
                inductive.params_within.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool
                t.scope e (t, ps)) _) _) = _
            obtain ⟨bad, _, inspect, stepRun⟩ := bind_body_ok stepRun
            erw [params_const_src wf levels legal inspect, bind_ok]
            obtain ⟨_, pre⟩ := body_prefix _ _ inspect
            replace legal := allReplies_suffix (pre ▸ legal)
            params_tail
        all_goals params_tail
      · rw [ite_eq_right isFresh]
        exact ih () (ps, todo, t, seen') _ _ _
          (MBody.evalWith_call_ok ((evalWith_dite_neg isFresh).symm.trans run)) wf levels legal
    · rw [ite_eq_right polymorphic]
      exact ih () (ps, todo, t, seen) _ _ _
        (MBody.evalWith_call_ok ((evalWith_dite_neg polymorphic).symm.trans run)) wf levels legal

/-- Replay the structural parameter check used when the mask cache cannot encode all parameters. -/
theorem inductive.params_within_src {t : term.Terms} {e : U32} {ps : Slice U32}
    {out : Bool} {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF t.scope) (levels : ArenaWF t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.inductive.params_within t e ps).eval
      (Twin.Body.Kernel.inductive.params_within t e ps).entry q = Result.ok (out, rest)) :
    inductive.params_within t e ps = Result.ok out := by
  erw [Twin.Body.Kernel.inductive.params_within.eq_body] at run
  erw [inductive.params_within.eq_def]
  obtain ⟨_, slice, run⟩ := body_bind_lift_ok run
  erw [slice, bind_ok]
  obtain ⟨_, empty, run⟩ := body_bind_lift_ok run
  erw [empty, bind_ok]
  exact params_within_loop_src wf levels legal run

private abbrev FastLoopArgs :=
  parse.Input × U32 × U128 × U16 × Bool × Usize × scope_backend.StorageView × U16 × U16 × U128 × U16 × scope_backend.Storage

private theorem bind_nested_ok {A B C : Type} {step : Result A} {a : A}
    {inner : A → Result B} {outer : B → Result C} (source : step = Result.ok a) :
    Aeneas.Std.bind (Aeneas.Std.bind step inner) outer = Aeneas.Std.bind (inner a) outer := by
  rw [source, bind_ok]

set_option hygiene false in
local macro "fast_view_poly " read:ident : tactic => `(tactic| (
  obtain ⟨_, _, inspect, $read⟩ := bind_body_ok $read
  have source := scope_backend.StorageView.polymorphic_at_src wf.packed legal inspect
  first | erw [source, bind_ok] | refine (bind_nested_ok source).trans ?_
  obtain ⟨_, pre⟩ := body_prefix _ _ inspect
  replace legal := allReplies_suffix (pre ▸ legal)
))

set_option hygiene false in
local macro "fast_loop_finish " frame:tacticSeq : tactic => `(tactic| (
  cases outerRoute with
  | inl done =>
    dsimp only at tailRun ⊢
    exact (MBody.evalWith_lift_ok tailRun).1
  | inr next =>
    rcases next with ⟨next, root', mask', maskId', flat', count', view', prev', inter', leaf', leafId', storage'⟩
    dsimp only at tailRun ⊢
    have same : next.t = s.t ∧ view' = sv := by
      $frame
    obtain ⟨hTerms, hView⟩ := same
    subst view'
    exact ih () (next, root', mask', maskId', flat', count', sv, prev', inter', leaf', leafId', storage') _ _ _
      (MBody.evalWith_call_ok tailRun) wf (hTerms.symm ▸ levels) legal
))

set_option maxHeartbeats 6000000 in
private theorem params_within_fast_idle_loop_src
    {s : parse.Input} {root : U32} {mask : U128} {maskId : U16} {flat : Bool}
    {count : Usize} {sv : scope_backend.StorageView} {prev inter : U16}
    {leaf : U128} {leafId : U16} {storage : scope_backend.Storage}
    {out : parse.Input × Bool × Bool} {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF sv.storage) (levels : ArenaWF s.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.params_within_fast_loop0_loop1 s root mask maskId flat count sv
      prev inter leaf leafId storage).eval
      (Twin.Body.Kernel.parse.Input.params_within_fast_loop0_loop1 s root mask maskId flat count sv
        prev inter leaf leafId storage).entry q = Result.ok (out, rest)) :
    s.params_within_fast_loop0_loop1 root mask maskId flat count sv prev inter leaf leafId storage =
      Result.ok out := by
  rw [Twin.Body.Kernel.parse.Input.params_within_fast_loop0_loop1.eq_body] at run
  let spec (_ : Unit) (p : FastLoopArgs) (q : Cursor pureSignature)
      (out : parse.Input × Bool × Bool) (_ : Cursor pureSignature) :=
    let (s, root, mask, maskId, flat, count, sv, prev, inter, leaf, leafId, storage) := p
    TermStoreWF sv.storage → ArenaWF s.t.u.levels →
      AllReplies (LegalReply pureSessionProgram.closures o) q →
      s.params_within_fast_loop0_loop1 root mask maskId flat count sv prev inter leaf leafId storage = Result.ok out
  refine Body.mutual_spec (spec := spec) _ ?_ ()
    (s, root, mask, maskId, flat, count, sv, prev, inter, leaf, leafId, storage) q out rest run wf levels legal
  intro _ ⟨s, root, mask, maskId, flat, count, sv, prev, inter, leaf, leafId, storage⟩ cc ih cursor out tail run wf levels legal
  rw [parse.Input.params_within_fast_loop0_loop1.eq_def]
  obtain ⟨⟨entry, todo⟩, pop, run⟩ := bind_lift_ok run
  rw [pop, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases entry with
  | none =>
    obtain ⟨route, finish, run⟩ := bind_lift_ok run
    rw [finish, bind_ok]
    cases Result.ok_injective finish
    exact (MBody.evalWith_lift_ok run).1
  | some e =>
    obtain ⟨outerRoute, _, work, tailRun⟩ := MBody.evalWith_bind_ok run
    dsimp only at work ⊢
    obtain ⟨idx, cast, work⟩ := bind_lift_ok work
    obtain ⟨cached, memo, work⟩ := bind_lift_ok work
    obtain ⟨cachedRoute, reused, work⟩ := bind_lift_ok work
    rw [cast, bind_ok, memo, bind_ok, reused, bind_ok]
    cases cachedRoute with
    | inr kept =>
      dsimp only at work ⊢
      obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok work
      rw [finish, bind_ok]
      fast_loop_finish
        clear tailRun
        cases Sum.inr.inj (Result.ok_injective finish)
        unwind reused
        all_goals cases Result.ok_injective reused <;> exact ⟨rfl, rfl⟩
    | inl todos =>
      dsimp only at work ⊢
      obtain ⟨⟨table, ids, prev', inter', key⟩, select, work⟩ := bind_lift_ok work
      obtain ⟨⟨_, nm⟩, bump, work⟩ := bind_lift_ok work
      erw [select, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      erw [bump, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      obtain ⟨node, _, read, work⟩ := bind_body_ok work
      rw [scope_backend.StorageView.view_node_src wf.packed wf.extra legal read, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ read
      replace legal := allReplies_suffix (pre ▸ legal)
      cases node
      all_goals dsimp only at work ⊢
      all_goals obtain ⟨scan, _, scanRun, afterScan⟩ := MBody.evalWith_bind_ok work
      case' «Sort» =>
        obtain ⟨⟨_, _, _⟩, _, read, scanRun⟩ := bind_body_ok scanRun
        erw [parse.level_mask_of_src levels legal read, bind_ok]
        obtain ⟨_, pre⟩ := body_prefix _ _ read
        replace legal := allReplies_suffix (pre ▸ legal)
      case' Let =>
        fast_view_poly scanRun
        obtain ⟨_, pushed, scanRun⟩ := bind_lift_ok scanRun
        erw [pushed, bind_ok]
        fast_view_poly scanRun
        obtain ⟨_, pushed, scanRun⟩ := bind_lift_ok scanRun
        erw [pushed, bind_ok]
        fast_view_poly scanRun
      case' Proj =>
        fast_view_poly scanRun
      case' Const nm isLeaf _ =>
        obtain ⟨route, _, read, nextScan⟩ := MBody.evalWith_bind_ok scanRun
        clear scanRun
        have scanRun := nextScan
        clear nextScan
        by_cases isEmpty : isLeaf = true
        case' pos =>
          erw [ite_eq_left isEmpty]
          replace read := (evalWith_dite_pos isEmpty).symm.trans read
          obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok read
          erw [eq, bind_ok]
          have constTerms : Sum.elim (fun x => x.1) (fun x => x.1) route = s.t := by
            cases Result.ok_injective eq
            rfl
        case' neg =>
          erw [ite_eq_right isEmpty]
          replace read := (evalWith_dite_neg isEmpty).symm.trans read
          obtain ⟨⟨⟨allowed, overflow, bits⟩, ⟨ls₁, ids₁, masks₁, mask₁⟩, ⟨ls₂, ids₂, masks₂, mask₂⟩⟩, _, levelsRead, read⟩ := bind_body_ok read
          erw [fast_mask_view_alt_src levels wf.packed wf.level_args legal levelsRead, bind_ok]
          obtain ⟨_, pre⟩ := body_prefix _ _ levelsRead
          replace legal := allReplies_suffix (pre ▸ legal)
          obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok read
          erw [eq, bind_ok]
          have constTerms : Sum.elim (fun x => x.1) (fun x => x.1) route = s.t := by
            change (if overflow = true then _ else _) = Result.ok route at eq
            unwind eq
            all_goals try (dsimp only at eq; unwind eq)
            all_goals cases Result.ok_injective eq <;> rfl
      all_goals
        obtain ⟨scanEq, rfl⟩ := MBody.evalWith_lift_ok scanRun
        erw [scanEq, bind_ok]
        try simp only [Aeneas.Std.bind_assoc]
        obtain ⟨dispatch, dispatchEq, work⟩ := bind_lift_ok afterScan
        refine (bind_ok_of (a := dispatch) dispatchEq).trans ?_
        cases dispatch with
        | inl pair =>
          rcases pair with ⟨memo, left, right⟩
          dsimp only at work ⊢
          obtain ⟨action, _, read, afterAction⟩ := MBody.evalWith_bind_ok work
          fast_view_poly read
          obtain ⟨_, push, read⟩ := bind_lift_ok read
          first | erw [push, bind_ok] | refine (bind_nested_ok push).trans ?_
          fast_view_poly read
          obtain ⟨result, rfl⟩ := MBody.evalWith_lift_ok read
          refine (bind_ok_of result).trans ?_
          obtain ⟨finish, cursorEq⟩ := MBody.evalWith_lift_ok afterAction
          refine (bind_ok_of finish).trans ?_
          have routeReady : ∃ p, action = .inl p ∧ p.1 = s.t := by
            unwind result
            all_goals exact ⟨_, (Result.ok_injective result).symm, rfl⟩
          obtain ⟨⟨nextTerms, _, _, _, _, _, _, _, _⟩, actionEq, termEq⟩ := routeReady
          rw [actionEq] at finish
          have outEq := (Result.ok_injective finish).symm
          rw [outEq] at tailRun ⊢
          dsimp only at tailRun ⊢
          have levelWF : ArenaWF nextTerms.u.levels := by
            change nextTerms = s.t at termEq
            rw [termEq]
            exact levels
          exact ih () _ _ _ _ (MBody.evalWith_call_ok tailRun) wf levelWF (cursorEq ▸ legal)
        | inr output =>
          dsimp only at work ⊢
          obtain ⟨_, action, work⟩ := bind_lift_ok work
          refine (bind_ok_of action).trans ?_
          obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok work
          refine (bind_ok_of finish).trans ?_
          fast_loop_finish
            clear tailRun work afterScan
            all_goals unwind scanEq
            all_goals cases Result.ok_injective scanEq
            all_goals unwind dispatchEq
            all_goals cases Result.ok_injective dispatchEq
            all_goals unwind action
            all_goals cases Result.ok_injective action
            all_goals cases Result.ok_injective finish
            all_goals subst_vars
            all_goals first | exact ⟨rfl, rfl⟩ | exact ⟨constTerms, rfl⟩

private theorem level_param_bit_fields {s s' : parse.Input} {p : U32} {bit : Option U128}
    (call : s.level_param_bit p = Result.ok (bit, s')) :
    s'.t = s.t ∧ s'.recording_deps = s.recording_deps := by
  unfold parse.Input.level_param_bit at call
  obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨rfl, rfl⟩

private theorem bind_nested3_ok {A B C D : Type} {step : Result A} {a : A}
    {first : A → Result B} {second : B → Result C} {third : C → Result D}
    (source : step = Result.ok a) :
    Aeneas.Std.bind (Aeneas.Std.bind (Aeneas.Std.bind step first) second) third =
      Aeneas.Std.bind (Aeneas.Std.bind (first a) second) third := by
  rw [source, bind_ok]

private theorem bind_nested4_ok {A B C D E : Type} {step : Result A} {a : A}
    {first : A → Result B} {second : B → Result C} {third : C → Result D} {fourth : D → Result E}
    (source : step = Result.ok a) :
    Aeneas.Std.bind (Aeneas.Std.bind (Aeneas.Std.bind (Aeneas.Std.bind step first) second) third) fourth =
      Aeneas.Std.bind (Aeneas.Std.bind (Aeneas.Std.bind (first a) second) third) fourth := by
  rw [source, bind_ok]

private abbrev FastOuterResult := Sum (Bool × parse.Input) parse.Input
private abbrev FastOuterArgs := Slice U32 × parse.Input × U32 × U128 × core.slice.iter.Iter U32

set_option maxHeartbeats 6000000 in
private theorem params_outer_idle_src
    {s : parse.Input} {params : Slice U32} {root : U32} {mask : U128}
    {iter : core.slice.iter.Iter U32} {out : FastOuterResult}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (idle : s.recording_deps = false) (wf : TermStoreWF s.t.scope) (levels : ArenaWF s.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.params_within_fast_loop0 params s root mask iter).eval
      (Twin.Body.Kernel.parse.Input.params_within_fast_loop0 params s root mask iter).entry q =
        Result.ok (out, rest)) :
    parse.Input.params_within_fast_loop0 params s root mask iter = Result.ok out := by
  rw [Twin.Body.Kernel.parse.Input.params_within_fast_loop0.eq_body] at run
  let spec (_ : Unit) (p : FastOuterArgs) (q : Cursor pureSignature) (out : FastOuterResult) (_ : Cursor pureSignature) :=
    let (params, s, root, mask, iter) := p
    s.recording_deps = false → TermStoreWF s.t.scope → ArenaWF s.t.u.levels →
      AllReplies (LegalReply pureSessionProgram.closures o) q →
      parse.Input.params_within_fast_loop0 params s root mask iter = Result.ok out
  refine Body.mutual_spec (spec := spec) _ ?_ () (params, s, root, mask, iter) q out rest run idle wf levels legal
  intro _ ⟨params, s, root, mask, iter⟩ cc ih cursor out tail run idle wf levels legal
  rw [parse.Input.params_within_fast_loop0.eq_def]
  obtain ⟨⟨entry, iter⟩, next, run⟩ := bind_lift_ok run
  rw [next, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases entry with
  | none =>
    obtain ⟨phase, _, work, finish⟩ := MBody.evalWith_bind_ok run
    dsimp only at work ⊢
    obtain ⟨_, isEmpty, work⟩ := bind_lift_ok work
    rw [isEmpty, bind_ok]
    obtain ⟨table, prepare, work⟩ := bind_lift_ok work
    rw [prepare, bind_ok]
    obtain ⟨cached, lookup, work⟩ := bind_lift_ok work
    rw [lookup, bind_ok]
    obtain ⟨route, _, work, rest⟩ := MBody.evalWith_bind_ok work
    cases cached <;> dsimp only at work ⊢
    case' none =>
      by_cases fits : table.len < 65536#usize
      case' pos =>
        rw [ite_eq_left fits]
        replace work := (evalWith_dite_pos fits).symm.trans work
      case' neg =>
        rw [ite_eq_right fits]
        replace work := (evalWith_dite_neg fits).symm.trans work
        obtain ⟨_, _, slow, work⟩ := bind_body_ok work
        rw [inductive.params_within_src wf levels legal slow, bind_ok]
        obtain ⟨_, pre⟩ := body_prefix _ _ slow
        replace legal := allReplies_suffix (pre ▸ legal)
    all_goals
      obtain ⟨routeEq, rfl⟩ := MBody.evalWith_lift_ok work
      refine (bind_nested_ok routeEq).trans ?_
      cases route with
      | inr checked =>
        dsimp only at rest ⊢
        obtain ⟨step, handed, rest⟩ := bind_lift_ok rest
        refine (bind_nested_ok handed).trans ?_
        cases Result.ok_injective handed
        obtain ⟨completion, rfl⟩ := MBody.evalWith_lift_ok rest
        refine (bind_ok_of completion).trans ?_
        cases Result.ok_injective completion
        exact (MBody.evalWith_lift_ok finish).1
      | inl slot =>
        rcases slot with ⟨table', ids, maskId⟩
        dsimp only at rest ⊢
        obtain ⟨step, _, scan, rest⟩ := MBody.evalWith_bind_ok rest
        obtain ⟨storage, dereference, scan⟩ := bind_lift_ok scan
        have stored : storage = s.t.scope := (Result.ok_injective dereference).symm
        subst storage
        first | erw [dereference, bind_ok] | refine (bind_nested3_ok dereference).trans ?_
        obtain ⟨_, size, scan⟩ := bind_lift_ok scan
        erw [size, bind_ok]
        obtain ⟨route, cache, scan⟩ := bind_lift_ok scan
        erw [cache, bind_ok]
        obtain ⟨route', prepared, scan⟩ := bind_lift_ok scan
        erw [prepared, bind_ok]
        cases route' with
        | inr cached =>
          dsimp only at scan ⊢
          obtain ⟨_, phaseEq, scan⟩ := bind_lift_ok scan
          refine (bind_nested3_ok phaseEq).trans ?_
          cases Result.ok_injective phaseEq
          obtain ⟨matchEq, rfl⟩ := MBody.evalWith_lift_ok scan
          refine (bind_nested_ok matchEq).trans ?_
          cases Result.ok_injective matchEq
          obtain ⟨complete, rfl⟩ := MBody.evalWith_lift_ok rest
          refine (bind_ok_of complete).trans ?_
          cases Result.ok_injective complete
          exact (MBody.evalWith_lift_ok finish).1
        | inl pending =>
          rcases pending with ⟨sm, nm⟩
          dsimp only at scan ⊢
          obtain ⟨_, _, scan, remainder⟩ := MBody.evalWith_bind_ok scan
          obtain ⟨_, cleared, scan⟩ := bind_lift_ok scan
          first | erw [cleared, bind_ok] | refine (bind_nested4_ok cleared).trans ?_
          obtain ⟨_, todo, scan⟩ := bind_lift_ok scan
          erw [todo, bind_ok]
          obtain ⟨storage, derefRun, scan⟩ := bind_lift_ok scan
          have stored : storage = s.t.scope := (Result.ok_injective derefRun).symm
          subst storage
          erw [derefRun, bind_ok]
          obtain ⟨view, viewRun, scan⟩ := bind_lift_ok scan
          erw [viewRun, bind_ok]
          have notRecording : ¬s.recording_deps = true := by simp [idle]
          rw [ite_eq_right notRecording]
          replace scan := (evalWith_dite_neg notRecording).symm.trans scan
          obtain ⟨⟨scanned, accepted, overflow⟩, _, inner, scan⟩ := bind_body_ok scan
          have viewStorage : view.storage = s.t.scope := by
            unfold scope_backend.Storage.unfrozen_view at viewRun
            obtain ⟨_, _, viewRun⟩ := bind_eq_ok viewRun
            obtain ⟨_, _, viewRun⟩ := bind_eq_ok viewRun
            cases Result.ok_injective viewRun
            rfl
          have replay := params_within_fast_idle_loop_src (viewStorage.symm ▸ wf) (by exact levels) legal inner
          erw [replay, bind_ok]
          obtain ⟨_, front⟩ := body_prefix _ _ inner
          replace legal := allReplies_suffix (front ▸ legal)
          obtain ⟨result, branch, scan⟩ := bind_lift_ok scan
          refine (bind_nested4_ok branch).trans ?_
          cases result with
          | inl _ =>
            dsimp only at scan ⊢
            obtain ⟨_, clearMemo, scan⟩ := bind_lift_ok scan
            refine (bind_nested4_ok clearMemo).trans ?_
            by_cases over : overflow = true
            · rw [ite_eq_left over]
              replace scan := (evalWith_dite_pos over).symm.trans scan
              obtain ⟨_, _, slow, scan⟩ := bind_body_ok scan
              have sameTerms : scanned.t = s.t :=
                Layered.Check.params_within_fast_scan_terms replay
              have sourceSlow := inductive.params_within_src (sameTerms.symm ▸ wf)
                (sameTerms.symm ▸ levels) legal slow
              refine (bind_nested4_ok sourceSlow).trans ?_
              obtain ⟨answer, rfl⟩ := MBody.evalWith_lift_ok scan
              refine (bind_nested3_ok answer).trans ?_
              cases Result.ok_injective answer
              obtain ⟨passed, rfl⟩ := MBody.evalWith_lift_ok remainder
              refine (bind_nested_ok passed).trans ?_
              cases Result.ok_injective passed
              obtain ⟨complete, rfl⟩ := MBody.evalWith_lift_ok rest
              refine (bind_ok_of complete).trans ?_
              cases Result.ok_injective complete
              exact (MBody.evalWith_lift_ok finish).1
            · rw [ite_eq_right over]
              replace scan := (evalWith_dite_neg over).symm.trans scan
              obtain ⟨answer, rfl⟩ := MBody.evalWith_lift_ok scan
              refine (bind_nested3_ok answer).trans ?_
              cases Result.ok_injective answer
              obtain ⟨passed, rfl⟩ := MBody.evalWith_lift_ok remainder
              refine (bind_nested_ok passed).trans ?_
              cases Result.ok_injective passed
              obtain ⟨complete, rfl⟩ := MBody.evalWith_lift_ok rest
              refine (bind_ok_of complete).trans ?_
              cases Result.ok_injective complete
              exact (MBody.evalWith_lift_ok finish).1
          | inr scanned =>
            dsimp only at scan ⊢
            obtain ⟨answer, rfl⟩ := MBody.evalWith_lift_ok scan
            refine (bind_nested3_ok answer).trans ?_
            cases Result.ok_injective answer
            obtain ⟨passed, rfl⟩ := MBody.evalWith_lift_ok remainder
            refine (bind_nested_ok passed).trans ?_
            cases Result.ok_injective passed
            obtain ⟨complete, rfl⟩ := MBody.evalWith_lift_ok rest
            refine (bind_ok_of complete).trans ?_
            cases Result.ok_injective complete
            exact (MBody.evalWith_lift_ok finish).1
  | some p =>
    obtain ⟨phase, _, work, finish⟩ := MBody.evalWith_bind_ok run
    dsimp only at work ⊢
    obtain ⟨⟨bit, s'⟩, update, work⟩ := bind_lift_ok work
    have ⟨sameTerms, sameRecording⟩ := level_param_bit_fields update
    rw [update, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases bit with
    | none =>
      dsimp only at work ⊢
      obtain ⟨_, _, slow, work⟩ := bind_body_ok work
      rw [inductive.params_within_src (sameTerms.symm ▸ wf) (sameTerms.symm ▸ levels) legal slow, bind_ok]
      obtain ⟨phaseEq, rfl⟩ := MBody.evalWith_lift_ok work
      refine (bind_ok_of phaseEq).trans ?_
      cases Result.ok_injective phaseEq
      exact (MBody.evalWith_lift_ok finish).1
    | some bit =>
      dsimp only at work ⊢
      obtain ⟨phaseEq, rfl⟩ := MBody.evalWith_lift_ok work
      refine (bind_ok_of phaseEq).trans ?_
      obtain ⟨mask', _, phaseEq⟩ := bind_eq_ok phaseEq
      cases Result.ok_injective phaseEq
      exact ih () (params, s', root, mask', iter) _ _ _ (MBody.evalWith_call_ok finish)
        (sameRecording.trans idle) (sameTerms.symm ▸ wf) (sameTerms.symm ▸ levels) legal

/-- Replay the universe-scope parameter check in a session that uses the node memo. -/
theorem parse.Input.params_within_fast_idle_src
    {s : parse.Input} {root : U32} {params : Slice U32} {out : Bool × parse.Input}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (idle : s.recording_deps = false) (terms : TermStoreWF s.t.scope)
    (levels : ArenaWF s.t.u.levels) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.params_within_fast s root params).eval
      (Twin.Body.Kernel.parse.Input.params_within_fast s root params).entry q =
        Result.ok (out, rest)) :
    s.params_within_fast root params = Result.ok out :=
  parse.Input.params_within_fast_of_loop_src terms.packed
    (params_outer_idle_src idle terms levels) legal run

end Leap.Host.Transfer
