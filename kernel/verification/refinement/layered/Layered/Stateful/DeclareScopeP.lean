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

end Leap.Host.Transfer
