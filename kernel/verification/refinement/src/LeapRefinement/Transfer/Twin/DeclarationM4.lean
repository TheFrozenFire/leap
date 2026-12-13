module

public import LeapRefinement.Terms.Store
public import LeapRefinement.Transfer.Twin.Declaration
public import LeapRefinement.Transfer.Twin.Env
public import LeapRefinement.Transfer.Twin.ProjectionReplay
public import LeapRefinement.Transfer.Twin.ScopeBackendM4

/-! Source transfers for the checks that lower and validate declarations. -/

@[expose] public section

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors

private theorem try_meta_at_src {s : scope_backend.Storage} {e : U32}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Option scope_backend.Meta}
    (wf : TermStoreWF s) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.try_meta_at s e).eval
      (Twin.Body.Kernel.scope_backend.Storage.try_meta_at s e).entry q = ok (out, rest)) :
    s.try_meta_at e = ok out := by
  rw [Twin.Body.Kernel.scope_backend.Storage.try_meta_at.eq_body] at run
  rw [scope_backend.Storage.try_meta_at.eq_def]
  obtain ⟨i, castRun, afterCast⟩ := body_bind_lift_ok run
  obtain ⟨node, mid, readRun, afterRead⟩ := body_bind_ok afterCast
  have sourceRead : verified_arena.Arena.try_get
      scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord s.packed i = ok node :=
    arena_try_get_transfer .PackedNode wf.packed.base legal readRun
  have legalMid : AllReplies (LegalReply pureSessionProgram.closures o) mid := by
    obtain ⟨_, rfl⟩ := body_prefix _ _ readRun
    exact allReplies_suffix legal
  obtain ⟨copied, copyRun, afterCopy⟩ := body_bind_lift_ok afterRead
  rw [castRun, bind_ok, sourceRead, bind_ok, copyRun, bind_ok]
  cases copied with
  | none => exact (body_lift_ok afterCopy).1
  | some node =>
    obtain ⟨_, _, viewRun, finish⟩ := body_bind_ok afterCopy
    have result :=
      scope_backend.Storage.try_meta_at.closure.Insts.CoreOpsFunctionFnOnceTuplePackedNodeMeta.call_once_src
        wf.packed wf.free_bounds wf.wide_masks legalMid viewRun
    change (do
      let v ← scope_backend.Storage.try_meta_at.closure.Insts.CoreOpsFunctionFnOnceTuplePackedNodeMeta.call_once
        (s, e) node
      ok (some v)) = ok out
    rw [result, bind_ok]
    exact (body_lift_ok finish).1

/-- Replay validation of the expression handle and its metadata. -/
theorem declaration.Input.valid_expr_src {s : parse.Input} {e : U32}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (wf : TermStoreWF s.t.scope)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.declaration.Input.valid_expr s e).eval
      (Twin.Body.Kernel.declaration.Input.valid_expr s e).entry q = ok (out, rest)) :
    declaration.Input.valid_expr s e = ok out := by
  rw [Twin.Body.Kernel.declaration.Input.valid_expr.eq_body] at run
  rw [declaration.Input.valid_expr.eq_def]
  obtain ⟨sc, derefRun, afterDeref⟩ := body_bind_lift_ok run
  obtain ⟨node, mid, readRun, afterRead⟩ := body_bind_ok afterDeref
  have scopeEq : sc = s.t.scope := (Result.ok_injective derefRun).symm
  subst sc
  rw [derefRun, bind_ok, scope_backend.Storage.try_view_node_src wf.packed wf.extra legal readRun, bind_ok]
  by_cases missing : core.option.Option.is_none node = true
  · replace afterRead := (body_dite_pos missing).symm.trans afterRead
    simp only [missing, ↓reduceIte]
    exact (body_lift_ok afterRead).1
  · replace afterRead := (body_dite_neg missing).symm.trans afterRead
    simp only [missing, ↓reduceIte, bind_ok]
    have legalMid : AllReplies (LegalReply pureSessionProgram.closures o) mid := by
      obtain ⟨_, rfl⟩ := body_prefix _ _ readRun
      exact allReplies_suffix legal
    obtain ⟨sc, derefMeta, metaBody⟩ := body_bind_lift_ok afterRead
    have scopeEq : sc = s.t.scope := (Result.ok_injective derefMeta).symm
    subst sc
    obtain ⟨_, _, metaRun, finish⟩ := body_bind_ok metaBody
    rw [try_meta_at_src wf legalMid metaRun, bind_ok]
    exact (body_lift_ok finish).1

private theorem duplicate_universe_loop_src {ev : env.Environment} {params : Slice U32}
    {iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : error_ast.Error error.Diagnostic}
    (names : ArenaWF ev.names) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.error.duplicate_universe_loop params iter ev).eval
      (Twin.Body.Kernel.error.duplicate_universe_loop params iter ev).entry q = ok (out, rest)) :
    error.duplicate_universe_loop params iter ev = ok out := by
  rw [Twin.Body.Kernel.error.duplicate_universe_loop.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : Slice U32 ×
      core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32) × env.Environment)
      q (out : error_ast.Error error.Diagnostic) (_ : Cursor pureSignature) =>
      ArenaWF p.2.2.names → AllReplies (LegalReply pureSessionProgram.closures o) q →
        error.duplicate_universe_loop p.1 p.2.1 p.2.2 = ok out)
    _ ?_ () (params, iter, ev) q out rest run names legal
  intro _ ⟨params, iter, ev⟩ cc ih cursor out tail run names legal
  obtain ⟨⟨step, it⟩, iterRun, afterIter⟩ := bind_lift_ok run
  rw [error.duplicate_universe_loop.eq_def, iterRun, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases step with
  | none => exact (MBody.evalWith_lift_ok afterIter).1
  | some item =>
    rcases item with ⟨idx, nm⟩
    obtain ⟨_, increment, afterInc⟩ := bind_lift_ok afterIter
    obtain ⟨_, suffix, afterSuffix⟩ := bind_lift_ok afterInc
    obtain ⟨found, contains, afterContains⟩ := bind_lift_ok afterSuffix
    simp only [Aeneas.Std.uncurry_apply_pair, increment, suffix, contains, bind_ok]
    by_cases duplicate : found = true
    · replace afterContains := (evalWith_dite_pos duplicate).symm.trans afterContains
      rw [ite_eq_left duplicate]
      obtain ⟨arena, arenaRun, afterArena⟩ := bind_lift_ok afterContains
      obtain ⟨i, castRun, afterCast⟩ := bind_lift_ok afterArena
      obtain ⟨text, _, textRun, finish⟩ := bind_body_ok afterCast
      have arenaEq : arena = ev.names := (Result.ok_injective arenaRun).symm
      subst arena
      have sourceText : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord ev.names i = ok text :=
        arena_index_transfer .ArcStr names.base legal textRun
      rw [arenaRun, bind_ok, castRun, bind_ok, sourceText, bind_ok]
      exact (MBody.evalWith_lift_ok finish).1
    · replace afterContains := (evalWith_dite_neg duplicate).symm.trans afterContains
      rw [ite_eq_right duplicate]
      exact ih () (params, it, ev) _ _ _ (MBody.evalWith_call_ok afterContains) names legal

private theorem duplicate_universe_src {ev : env.Environment} {params : Slice U32}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : error_ast.Error error.Diagnostic}
    (names : ArenaWF ev.names) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.error.duplicate_universe ev params).eval
      (Twin.Body.Kernel.error.duplicate_universe ev params).entry q = ok (out, rest)) :
    error.duplicate_universe ev params = ok out := by
  rw [Twin.Body.Kernel.error.duplicate_universe.eq_body] at run
  rw [error.duplicate_universe.eq_def]
  obtain ⟨_, iterRun, afterIter⟩ := body_bind_lift_ok run
  obtain ⟨_, enumRun, scan⟩ := body_bind_lift_ok afterIter
  rw [iterRun, bind_ok, enumRun, bind_ok]
  exact duplicate_universe_loop_src names legal scan

private abbrev LoweredDecl := core.result.Result env.Decl (error_ast.Error error.Diagnostic)
private abbrev DeclLowerResult := Sum LoweredDecl (U32 × U32 × Bool × Bool)

private theorem into_decl_loop_src {s : parse.Input} {sig : declaration.Signature}
    {iter : core.slice.iter.Iter U32} {unsafety partialFlag : Bool}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : DeclLowerResult}
    (names : ArenaWF s.env.names) (wf : TermStoreWF s.t.scope)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.declaration.Signature.into_decl_loop iter sig s unsafety partialFlag).eval
      (Twin.Body.Kernel.declaration.Signature.into_decl_loop iter sig s unsafety partialFlag).entry q =
        ok (out, rest)) :
    declaration.Signature.into_decl_loop iter sig s unsafety partialFlag = ok out := by
  rw [Twin.Body.Kernel.declaration.Signature.into_decl_loop.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : core.slice.iter.Iter U32 × declaration.Signature × parse.Input × Bool × Bool)
      q (out : DeclLowerResult) (_ : Cursor pureSignature) =>
      ArenaWF p.2.2.1.env.names → TermStoreWF p.2.2.1.t.scope →
      AllReplies (LegalReply pureSessionProgram.closures o) q →
      declaration.Signature.into_decl_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = ok out)
    _ ?_ () (iter, sig, s, unsafety, partialFlag) q out rest run names wf legal
  intro _ ⟨iter, sig, s, unsafety, partialFlag⟩ cc ih cursor out tail run names wf legal
  obtain ⟨⟨item, it⟩, iterRun, afterIter⟩ := bind_lift_ok run
  rw [declaration.Signature.into_decl_loop.eq_def, iterRun, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases item with
  | none =>
    obtain ⟨duplicates, dupRun, afterDup⟩ := bind_lift_ok afterIter
    dsimp only at dupRun ⊢
    rw [dupRun, bind_ok]
    by_cases duplicate : duplicates = true
    · replace afterDup := (evalWith_dite_pos duplicate).symm.trans afterDup
      obtain ⟨_, _, diagnostic, finish⟩ := bind_body_ok afterDup
      rw [ite_eq_left duplicate, duplicate_universe_src names legal diagnostic, bind_ok]
      exact (MBody.evalWith_lift_ok finish).1
    · replace afterDup := (evalWith_dite_neg duplicate).symm.trans afterDup
      obtain ⟨_, _, valid, finish⟩ := bind_body_ok afterDup
      rw [ite_eq_right duplicate, declaration.Input.valid_expr_src wf legal valid, bind_ok]
      exact (MBody.evalWith_lift_ok finish).1
  | some param =>
    obtain ⟨valid, mid, validRun, finish⟩ := bind_body_ok afterIter
    dsimp only
    rw [declaration.Input.valid_name_src names legal validRun, bind_ok]
    cases valid with
    | Err _ => exact (MBody.evalWith_lift_ok finish).1
    | Ok _ =>
      have legalMid : AllReplies (LegalReply pureSessionProgram.closures o) mid := by
        obtain ⟨_, rfl⟩ := body_prefix _ _ validRun
        exact allReplies_suffix legal
      exact ih () (it, sig, s, unsafety, partialFlag) _ _ _ (MBody.evalWith_call_ok finish)
        names wf legalMid

/-- Replay declaration signature lowering, including name and universe validation. -/
theorem declaration.Signature.into_decl_src {s : parse.Input} {sig : declaration.Signature}
    {kind : env.Kind} {unsafety partialFlag : Bool}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {out : core.result.Result env.Decl (error_ast.Error error.Diagnostic)}
    (names : ArenaWF s.env.names) (wf : TermStoreWF s.t.scope)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.declaration.Signature.into_decl sig s kind unsafety partialFlag).eval
      (Twin.Body.Kernel.declaration.Signature.into_decl sig s kind unsafety partialFlag).entry q = ok (out, rest)) :
    sig.into_decl s kind unsafety partialFlag = ok out := by
  rw [Twin.Body.Kernel.declaration.Signature.into_decl.eq_body] at run
  rw [declaration.Signature.into_decl.eq_def]
  obtain ⟨valid, mid, validRun, afterValid⟩ := body_bind_ok run
  rw [declaration.Input.valid_name_src names legal validRun, bind_ok]
  cases valid with
  | Err _ => exact (body_lift_ok afterValid).1
  | Ok _ =>
    have legalMid : AllReplies (LegalReply pureSessionProgram.closures o) mid := by
      obtain ⟨_, rfl⟩ := body_prefix _ _ validRun
      exact allReplies_suffix legal
    obtain ⟨_, iterRun, afterIter⟩ := body_bind_lift_ok afterValid
    obtain ⟨_, _, lower, finish⟩ := body_bind_ok afterIter
    dsimp only
    rw [iterRun, bind_ok, into_decl_loop_src names wf legalMid lower, bind_ok]
    exact (body_lift_ok finish).1


/-- Replay signature validation from the backing of the arenas it reads. -/
theorem declaration.Signature.into_decl_loop_flat_src {s : parse.Input} {sig : declaration.Signature}
    {iter : core.slice.iter.Iter U32} {unsafety partialFlag : Bool}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {out : Sum (core.result.Result env.Decl (error_ast.Error error.Diagnostic)) (U32 × U32 × Bool × Bool)}
    (names : ArenaWF s.env.names)
    (packed : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord s.t.scope.packed.base)
    (extra : FlatBaseOK Leap.Host.Generated.PageRecordKind.ArrayU322.record s.t.scope.extra.base)
    (wide : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord s.t.scope.wide_masks.base)
    (free : FlatBaseOK Leap.Host.Generated.PageRecordKind.ArrayU322.record s.t.scope.free_bounds.base)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.declaration.Signature.into_decl_loop iter sig s unsafety partialFlag).eval
      (Twin.Body.Kernel.declaration.Signature.into_decl_loop iter sig s unsafety partialFlag).entry q =
        .ok (out, rest)) :
    declaration.Signature.into_decl_loop iter sig s unsafety partialFlag = .ok out := by
  rw [Twin.Body.Kernel.declaration.Signature.into_decl_loop.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : core.slice.iter.Iter U32 × declaration.Signature × parse.Input × Bool × Bool)
      q (out : DeclLowerResult) (_ : Cursor pureSignature) =>
      ArenaWF p.2.2.1.env.names →
      FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord p.2.2.1.t.scope.packed.base →
      FlatBaseOK Leap.Host.Generated.PageRecordKind.ArrayU322.record p.2.2.1.t.scope.extra.base →
      FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord p.2.2.1.t.scope.wide_masks.base →
      FlatBaseOK Leap.Host.Generated.PageRecordKind.ArrayU322.record p.2.2.1.t.scope.free_bounds.base →
      AllReplies (LegalReply pureClosures own) q →
      declaration.Signature.into_decl_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = ok out)
    _ ?_ () (iter, sig, s, unsafety, partialFlag) q out rest run names packed extra wide free legal
  intro _ ⟨iter, sig, s, unsafety, partialFlag⟩ cc ih cursor out tail run
    names packed extra wide free legal
  obtain ⟨⟨item, it⟩, iterRun, afterIter⟩ := bind_lift_ok run
  rw [declaration.Signature.into_decl_loop.eq_def, iterRun, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases item with
  | none =>
    obtain ⟨duplicates, dupRun, afterDup⟩ := bind_lift_ok afterIter
    dsimp only at dupRun ⊢
    rw [dupRun, bind_ok]
    by_cases duplicate : duplicates = true
    · replace afterDup := (evalWith_dite_pos duplicate).symm.trans afterDup
      obtain ⟨_, _, diagnostic, finish⟩ := bind_body_ok afterDup
      rw [ite_eq_left duplicate, duplicate_universe_src names legal diagnostic, bind_ok]
      exact (MBody.evalWith_lift_ok finish).1
    · replace afterDup := (evalWith_dite_neg duplicate).symm.trans afterDup
      obtain ⟨_, _, valid, finish⟩ := bind_body_ok afterDup
      rw [ite_eq_right duplicate,
        declaration.Input.valid_expr_flat_src packed extra wide free legal valid, bind_ok]
      exact (MBody.evalWith_lift_ok finish).1
  | some param =>
    obtain ⟨valid, mid, validRun, finish⟩ := bind_body_ok afterIter
    dsimp only
    rw [declaration.Input.valid_name_src names legal validRun, bind_ok]
    cases valid with
    | Err _ => exact (MBody.evalWith_lift_ok finish).1
    | Ok _ =>
      have legalMid : AllReplies (LegalReply pureClosures own) mid := by
        obtain ⟨_, rfl⟩ := body_prefix _ _ validRun
        exact allReplies_suffix legal
      exact ih () (it, sig, s, unsafety, partialFlag) _ _ _ (MBody.evalWith_call_ok finish)
        names packed extra wide free legalMid

/-- Replay signature lowering from the backing of the arenas it reads. -/
theorem declaration.Signature.into_decl_flat_src {s : parse.Input} {sig : declaration.Signature}
    {kind : env.Kind} {unsafety partialFlag : Bool}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {out : core.result.Result env.Decl (error_ast.Error error.Diagnostic)}
    (names : ArenaWF s.env.names)
    (packed : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord s.t.scope.packed.base)
    (extra : FlatBaseOK Leap.Host.Generated.PageRecordKind.ArrayU322.record s.t.scope.extra.base)
    (wide : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord s.t.scope.wide_masks.base)
    (free : FlatBaseOK Leap.Host.Generated.PageRecordKind.ArrayU322.record s.t.scope.free_bounds.base)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.declaration.Signature.into_decl sig s kind unsafety partialFlag).eval
      (Twin.Body.Kernel.declaration.Signature.into_decl sig s kind unsafety partialFlag).entry q =
        .ok (out, rest)) :
    sig.into_decl s kind unsafety partialFlag = .ok out := by
  rw [Twin.Body.Kernel.declaration.Signature.into_decl.eq_body] at run
  rw [declaration.Signature.into_decl.eq_def]
  obtain ⟨valid, mid, validRun, afterValid⟩ := body_bind_ok run
  rw [declaration.Input.valid_name_src names legal validRun, bind_ok]
  cases valid with
  | Err _ => exact (body_lift_ok afterValid).1
  | Ok _ =>
    have legalMid : AllReplies (LegalReply pureClosures own) mid := by
      obtain ⟨_, rfl⟩ := body_prefix _ _ validRun
      exact allReplies_suffix legal
    obtain ⟨_, iterRun, afterIter⟩ := body_bind_lift_ok afterValid
    obtain ⟨_, _, lower, finish⟩ := body_bind_ok afterIter
    dsimp only
    rw [iterRun, bind_ok,
      declaration.Signature.into_decl_loop_flat_src names packed extra wide free legalMid lower, bind_ok]
    exact (body_lift_ok finish).1

private theorem has_free_at_src {s : scope_backend.Storage} {root : U32}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF s.packed) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.has_free_at s root).eval
      (Twin.Body.Kernel.scope_backend.Storage.has_free_at s root).entry q = ok (out, rest)) :
    s.has_free_at root = ok out := by
  rw [Twin.Body.Kernel.scope_backend.Storage.has_free_at.eq_body] at run
  unfold scope_backend.Storage.has_free_at
  obtain ⟨i, castRun, afterCast⟩ := body_bind_lift_ok run
  obtain ⟨node, _, nodeRead, finish⟩ := body_bind_ok afterCast
  have sourceNode : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord s.packed i = ok node :=
    arena_index_transfer .PackedNode packed.base legal nodeRead
  rw [castRun, bind_ok, sourceNode, bind_ok]
  exact (body_lift_ok finish).1

/-- Replay the free-variable check and its diagnostic. -/
theorem parse.Input.check_closed_src {s : parse.Input} {n root : U32}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (names : ArenaWF s.env.names) (packed : ArenaWF s.t.scope.packed)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.check_closed s n root).eval
      (Twin.Body.Kernel.parse.Input.check_closed s n root).entry q = ok (out, rest)) :
    s.check_closed n root = ok out := by
  rw [Twin.Body.Kernel.parse.Input.check_closed.eq_body] at run
  unfold parse.Input.check_closed
  obtain ⟨sc, derefRun, afterDeref⟩ := body_bind_lift_ok run
  obtain ⟨free, mid, freeRun, afterFree⟩ := body_bind_ok afterDeref
  have scopeEq : sc = s.t.scope := (Result.ok_injective derefRun).symm
  subst sc
  rw [derefRun, bind_ok, has_free_at_src packed legal freeRun, bind_ok]
  by_cases hasFree : free = true
  · replace afterFree := (body_dite_pos hasFree).symm.trans afterFree
    rw [ite_eq_left hasFree]
    have legalMid : AllReplies (LegalReply pureSessionProgram.closures o) mid := by
      obtain ⟨_, rfl⟩ := body_prefix _ _ freeRun
      exact allReplies_suffix legal
    obtain ⟨arena, arenaRun, afterArena⟩ := body_bind_lift_ok afterFree
    obtain ⟨i, castRun, afterCast⟩ := body_bind_lift_ok afterArena
    obtain ⟨text, _, textRun, finish⟩ := body_bind_ok afterCast
    have sameArena : arena = s.env.names := (Result.ok_injective arenaRun).symm
    subst arena
    have sourceText : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names i = ok text :=
      arena_index_transfer .ArcStr names.base legalMid textRun
    rw [arenaRun, bind_ok, castRun, bind_ok, sourceText, bind_ok]
    exact (body_lift_ok finish).1
  · replace afterFree := (body_dite_neg hasFree).symm.trans afterFree
    rw [ite_eq_right hasFree]
    exact (body_lift_ok afterFree).1

private theorem has_root_loop_src {s : env.Environment} {n : U32} {root : Str}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (keys : ArenaWF s.name_keys) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.env.Environment.has_root_loop root s n).eval
      (Twin.Body.Kernel.env.Environment.has_root_loop root s n).entry q = ok (out, rest)) :
    env.Environment.has_root_loop root s n = ok out := by
  rw [Twin.Body.Kernel.env.Environment.has_root_loop.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : Str × env.Environment × U32) q (out : Bool) (_ : Cursor pureSignature) =>
      ArenaWF p.2.1.name_keys → AllReplies (LegalReply pureSessionProgram.closures o) q →
        env.Environment.has_root_loop p.1 p.2.1 p.2.2 = ok out)
    _ ?_ () (root, s, n) q out rest run keys legal
  intro _ ⟨root, s, n⟩ cc ih cursor out tail run keys legal
  obtain ⟨i, castRun, afterCast⟩ := bind_lift_ok run
  obtain ⟨key, mid, keyRun, afterKey⟩ := bind_body_ok afterCast
  obtain ⟨next, nextRun, finish⟩ := bind_lift_ok afterKey
  have source : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      env.NameKey.Insts.Leap_kernelStoragePageRecord s.name_keys i = ok key :=
    arena_index_transfer .NameKey keys.base legal keyRun
  rw [env.Environment.has_root_loop.eq_def, castRun, bind_ok, source, bind_ok, nextRun, bind_ok]
  cases next with
  | inr _ => exact (MBody.evalWith_lift_ok finish).1
  | inl n' =>
    have legalMid : AllReplies (LegalReply pureSessionProgram.closures o) mid := by
      obtain ⟨_, rfl⟩ := body_prefix _ _ keyRun
      exact allReplies_suffix legal
    exact ih () (root, s, n') _ _ _ (MBody.evalWith_call_ok finish) keys legalMid

/-- Replay the root-name test on legal name-key reads. -/
theorem env.Environment.has_root_src {s : env.Environment} {n : U32} {root : Str}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (keys : ArenaWF s.name_keys) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.env.Environment.has_root s n root).eval
      (Twin.Body.Kernel.env.Environment.has_root s n root).entry q = ok (out, rest)) :
    s.has_root n root = ok out := by
  rw [Twin.Body.Kernel.env.Environment.has_root.eq_body] at run
  exact Leap.Host.Transfer.has_root_loop_src keys legal run

theorem scope_backend.Storage.polymorphic_at_src {s : scope_backend.Storage} {root : U32}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF s.packed) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.polymorphic_at s root).eval
      (Twin.Body.Kernel.scope_backend.Storage.polymorphic_at s root).entry q = ok (out, rest)) :
    s.polymorphic_at root = ok out := by
  rw [Twin.Body.Kernel.scope_backend.Storage.polymorphic_at.eq_body] at run
  rw [scope_backend.Storage.polymorphic_at.eq_def]
  obtain ⟨index, castRun, run⟩ := body_bind_lift_ok run
  obtain ⟨node, _, nodeRun, run⟩ := body_bind_ok run
  have source : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord s.packed index = ok node :=
    arena_index_transfer .PackedNode packed.base legal nodeRun
  rw [castRun, bind_ok, source, bind_ok]
  exact (body_lift_ok run).1

theorem parse.Input.declaration_scope_error_src {s : parse.Input} {nm root : U32}
    {err out : error_ast.Error error.Diagnostic}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (packed : ArenaWF s.t.scope.packed)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.declaration_scope_error s err nm root).eval
      (Twin.Body.Kernel.parse.Input.declaration_scope_error s err nm root).entry q = ok (out, rest)) :
    parse.Input.declaration_scope_error s err nm root = ok out := by
  rw [Twin.Body.Kernel.parse.Input.declaration_scope_error.eq_body] at run
  rw [parse.Input.declaration_scope_error.eq_def]
  obtain ⟨store, derefRun, run⟩ := body_bind_lift_ok run
  have storeEq : store = s.t.scope := (Result.ok_injective derefRun).symm
  subst store
  obtain ⟨_, _, freeRun, run⟩ := body_bind_ok run
  rw [derefRun, bind_ok, has_free_at_src packed legal freeRun, bind_ok]
  exact (body_lift_ok run).1

end Leap.Host.Transfer

end
