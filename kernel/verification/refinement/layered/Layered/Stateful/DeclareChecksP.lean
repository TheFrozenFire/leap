import LeapRefinement.Transfer.Twin.DeclarationM4
import LeapRefinement.Transfer.Twin.StringSchemaM4
import LeapRefinement.Transfer.Twin.Error
import LeapRefinement.Transfer.Twin.VerifiedLevelScope
import Layered.Check.InstallFrame

/-! Replay declaration dependency and structural checks in an idle module view. -/

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors

private abbrev DepsResult := core.result.Result Unit (error_ast.Error error.Diagnostic)
private abbrev DepsTodo := alloc.vec.Vec U32

private structure DepsReads (s : parse.Input) : Prop where
  terms : TermStoreWF s.t.scope
  levels : ArenaWF s.t.u.levels
  names : ArenaWF s.env.names
  idle : s.views.current = none
  empty : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash s.views.«local» = .ok 0#usize
  unpackedNames : s.env.name_map.flat = none
  unpackedDecls : s.env.decls.flat = none

private theorem DepsReads.nameMap {s : parse.Input} (wf : DepsReads s) :
    ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
  intro fm hf
  change s.env.name_map.flat = some fm at hf
  rw [wf.unpackedNames] at hf
  cases hf

private theorem DepsReads.declMap {s : parse.Input} (wf : DepsReads s) :
    ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
  intro fm hf
  change s.env.decls.flat = some fm at hf
  rw [wf.unpackedDecls] at hf
  cases hf

private theorem DepsReads.localMap {s : parse.Input} (wf : DepsReads s) :
    ∀ len, storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash s.views.«local» = .ok len → len ≠ 0#usize →
      ∀ fm, s.views.«local».flat = some fm →
        FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
  intro len hlen nonzero
  exact False.elim (nonzero (Result.ok_injective (hlen.symm.trans wf.empty)))

private theorem DepsReads.closures {s : parse.Input} (wf : DepsReads s) :
    ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures := by
  intro current hc
  rw [wf.idle] at hc
  cases hc

private theorem DepsReads.congr {s t : parse.Input} (wf : DepsReads s)
    (terms : t.t = s.t) (env : t.env = s.env) (views : t.views = s.views) :
    DepsReads t := by
  exact ⟨terms.symm ▸ wf.terms, terms.symm ▸ wf.levels, env.symm ▸ wf.names,
    views.symm ▸ wf.idle, views.symm ▸ wf.empty, env.symm ▸ wf.unpackedNames,
    env.symm ▸ wf.unpackedDecls⟩

private theorem string_support_reads {s t : parse.Input} {r : DepsResult}
    (wf : DepsReads s) (run : parse.Input.string_literal_support s = .ok (r, t)) :
    DepsReads t := by
  unfold parse.Input.string_literal_support at run
  unwind run
  all_goals
    cases Result.ok_injective run
    exact wf.congr rfl rfl rfl

set_option hygiene false in
local macro "deps_continue " reads:term : tactic => `(tactic| (
  obtain ⟨stepEq, rfl⟩ := MBody.evalWith_lift_ok actionRun
  have pureStep : Result.ok _ = Result.ok first := stepEq
  change (Aeneas.Std.bind (.ok _) _) = .ok out
  rw [pureStep, bind_ok]
  obtain ⟨action, finish, run⟩ := bind_lift_ok run
  change (Aeneas.Std.bind _ _) = .ok out
  erw [finish, bind_ok]
  cases action with
  | inr out => exact (MBody.evalWith_lift_ok run).1
  | inl pair =>
    obtain ⟨next, todo⟩ := pair
    change parse.Input.check_dependencies_loop_loop todo next = .ok out
    apply (ih () (todo, next) _ _ _ (MBody.evalWith_call_ok run)).2 _ legal
    clear run
    have firstEq := Result.ok_injective pureStep
    subst first
    cases Result.ok_injective finish <;> exact $reads
))

set_option maxHeartbeats 1500000 in
-- The emitted dependency round contains nested branches for memo and journal updates.
private theorem check_dependencies_loop_idle_src {s : parse.Input} {todo : DepsTodo}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {out : DepsResult × parse.Input × DepsTodo}
    (wf : DepsReads s) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.check_dependencies_loop_loop todo s).eval
      (Twin.Body.Kernel.parse.Input.check_dependencies_loop_loop todo s).entry q = .ok (out, rest)) :
    parse.Input.check_dependencies_loop_loop todo s = .ok out := by
  rw [Twin.Body.Kernel.parse.Input.check_dependencies_loop_loop.eq_body] at run
  let spec (_ : Unit) (p : DepsTodo × parse.Input)
      (q : Cursor pureSignature) (out : DepsResult × parse.Input × DepsTodo)
      (rest : Cursor pureSignature) :=
    (∃ pre, q = pre ++ rest) ∧
      (DepsReads p.2 → AllReplies (LegalReply pureSessionProgram.closures o) q →
        parse.Input.check_dependencies_loop_loop p.1 p.2 = .ok out)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (todo, s) q out rest run).2 wf legal
  intro _ ⟨todo, s⟩ cc ih cursor out tail run
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
  intro wf legal
  rw [parse.Input.check_dependencies_loop_loop.eq_def]
  obtain ⟨⟨next, todo⟩, pop, run⟩ := bind_lift_ok run
  rw [pop, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases next with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some e =>
    obtain ⟨store, derefRun, run⟩ := bind_lift_ok run
    have storeEq : store = s.t.scope := (Result.ok_injective derefRun).symm
    subst store
    obtain ⟨node, mid, inspect, run⟩ := bind_body_ok run
    dsimp only
    rw [derefRun, bind_ok, scope_backend.Storage.view_node_src wf.terms.packed wf.terms.extra legal inspect, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ inspect
    replace legal := allReplies_suffix (pre ▸ legal)
    cases node
    all_goals dsimp only at run ⊢
    case Bound _ | Free _ | «Sort» _ | App _ _ | Lam _ _ | Pi _ _ | Let _ _ _ =>
      obtain ⟨first, liftRun, run⟩ := bind_lift_ok run
      rw [liftRun, bind_ok]
      obtain ⟨action, finish, run⟩ := bind_lift_ok run
      change (Aeneas.Std.bind _ _) = .ok out
      erw [finish, bind_ok]
      cases action with
      | inr out => exact (MBody.evalWith_lift_ok run).1
      | inl pair =>
        obtain ⟨next, todo⟩ := pair
        change parse.Input.check_dependencies_loop_loop todo next = .ok out
        apply (ih () (todo, next) _ _ _ (MBody.evalWith_call_ok run)).2 _ legal
        clear run
        cases first with
        | inl three =>
          obtain ⟨todo, a, b⟩ := three
          unwind finish
          all_goals
            cases Result.ok_injective finish
            exact wf.congr rfl rfl rfl
        | inr step =>
          have eq := Result.ok_injective finish
          subst step
          -- A local memo edit keeps all three read stores.
          first | exact wf | (unwind liftRun; all_goals (cases Result.ok_injective liftRun <;> exact wf.congr rfl rfl rfl))
    case Const n _ =>
      obtain ⟨first, afterAction, actionRun, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨res, mid, inspect, actionRun⟩ := bind_body_ok actionRun
      have source := parse.views.Input.get_dependency_src wf.declMap wf.closures wf.names legal inspect
      rw [source, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ inspect
      replace legal := allReplies_suffix (pre ▸ legal)
      cases res <;> deps_continue wf
    case Nat =>
      obtain ⟨first, afterAction, actionRun, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨_, spellings, actionRun⟩ := bind_lift_ok actionRun
      rw [spellings, bind_ok]
      obtain ⟨res, mid, inspect, actionRun⟩ := bind_body_ok actionRun
      have source := parse.Input.literal_dependencies_src wf.nameMap wf.declMap wf.localMap wf.closures wf.names legal inspect
      rw [source, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ inspect
      replace legal := allReplies_suffix (pre ▸ legal)
      cases res <;> deps_continue wf
    case Str =>
      obtain ⟨first, afterAction, actionRun, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨⟨res, next⟩, mid, inspect, actionRun⟩ := bind_body_ok actionRun
      have source := parse.Input.string_literal_support_src wf.terms.packed wf.terms.extra wf.terms.level_args wf.levels
        wf.names wf.nameMap wf.declMap wf.localMap wf.closures legal inspect
      have after := string_support_reads wf source
      rw [source, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      obtain ⟨_, pre⟩ := body_prefix _ _ inspect
      replace legal := allReplies_suffix (pre ▸ legal)
      cases res <;> deps_continue after
    case Proj n i a =>
      obtain ⟨first, afterAction, actionRun, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨_, cast, actionRun⟩ := bind_lift_ok actionRun
      rw [cast, bind_ok]
      obtain ⟨⟨_, _⟩, replaceRun, actionRun⟩ := bind_lift_ok actionRun
      rw [replaceRun, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      obtain ⟨⟨deps, undo, _⟩, update, actionRun⟩ := bind_lift_ok actionRun
      dsimp only at update
      rw [cast] at update
      erw [update, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      obtain ⟨res, mid, inspect, actionRun⟩ := bind_body_ok actionRun
      have source := parse.views.Input.get_dependency_src
        (s := { s with dependencies := deps, dependency_undo := undo })
        wf.declMap wf.closures wf.names legal inspect
      rw [source, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ inspect
      replace legal := allReplies_suffix (pre ▸ legal)
      cases res <;> deps_continue (wf.congr rfl rfl rfl)

private theorem dependency_mark_reads {s t : parse.Input} {e : U32} {old : Bool}
    (wf : DepsReads s) (run : parse.Input.mark_dependency s e = .ok (old, t)) :
    DepsReads t := by
  unfold parse.Input.mark_dependency at run
  unwind run
  all_goals
    cases Result.ok_injective run
    exact wf.congr rfl rfl rfl

/-- Replay the memo-backed dependency walk with idle spelling and declaration lookups. -/
theorem parse.Input.check_dependencies_idle_src {s out : parse.Input} {e : U32} {r : DepsResult}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (recording : s.recording_deps = false) (terms : TermStoreWF s.t.scope) (levels : ArenaWF s.t.u.levels)
    (names : ArenaWF s.env.names) (idle : s.views.current = none)
    (empty : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash s.views.«local» = .ok 0#usize)
    (unpackedNames : s.env.name_map.flat = none) (unpackedDecls : s.env.decls.flat = none)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.check_dependencies s e).eval
      (Twin.Body.Kernel.parse.Input.check_dependencies s e).entry q = .ok ((r, out), rest)) :
    s.check_dependencies e = .ok (r, out) := by
  rw [Twin.Body.Kernel.parse.Input.check_dependencies.eq_body] at run
  rw [parse.Input.check_dependencies.eq_def]
  have noRecord : ¬s.recording_deps = true := by simp [recording]
  rw [ite_eq_right noRecord]
  replace run := (body_dite_neg noRecord).symm.trans run
  iterate 2
    obtain ⟨_, liftRun, run⟩ := body_bind_lift_ok run
    rw [liftRun, bind_ok]
  obtain ⟨deps, cover, run⟩ := body_bind_lift_ok run
  rw [cover, bind_ok]
  obtain ⟨⟨old, next⟩, mark, run⟩ := body_bind_lift_ok run
  rw [mark, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  by_cases hit : old = true
  · rw [ite_eq_left hit]
    exact (body_lift_ok ((body_dite_pos hit).symm.trans run)).1
  rw [ite_eq_right hit]
  replace run := (body_dite_neg hit).symm.trans run
  have wf : DepsReads s := ⟨terms, levels, names, idle, empty, unpackedNames, unpackedDecls⟩
  have after := dependency_mark_reads (wf.congr (t := { s with dependencies := deps }) rfl rfl rfl) mark
  obtain ⟨⟨todo, emptyTodo⟩, take, run⟩ := body_bind_lift_ok run
  rw [take, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  iterate 2
    obtain ⟨_, liftRun, run⟩ := body_bind_lift_ok run
    rw [liftRun, bind_ok]
  obtain ⟨⟨r, afterLoop, todo⟩, mid, loop, run⟩ := body_bind_ok run
  rw [Twin.Body.Kernel.parse.Input.check_dependencies_loop.eq_body] at loop
  have sourceLoop := check_dependencies_loop_idle_src (s := { next with dep_todo := emptyTodo })
    (after.congr rfl rfl rfl) legal loop
  rw [parse.Input.check_dependencies_loop.eq_def, sourceLoop, bind_ok]
  exact (body_lift_ok run).1

private abbrev SeenExprs := std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global
private abbrev ExprTodo := alloc.vec.Vec U32
private abbrev UnivArgs := smallvec.SmallVec (Array U32 4#usize) U32
private abbrev ExprErr := error_ast.Error error.Diagnostic
private abbrev ScopeMap := Slice (U32 × Usize)

private theorem uninterpreted_args_src {params : Slice U32} {iter : core.slice.iter.Iter U32}
    {s : parse.Input} {root expr expr₁ nm nextName : U32}
    {rejectsUnsafe empty nextEmpty : Bool} {nodeMeta : scope_backend.Meta}
    {seen : SeenExprs} {todo : ExprTodo} {store : scope_backend.Storage} {arity : Usize}
    {levels : UnivArgs} {args : Slice U32}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Sum parse.Input (ExprErr × parse.Input)}
    (names : ArenaWF s.env.names) (wf : ArenaWF s.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.check_uninterpreted_expr_loop0_loop0 params iter s root
      rejectsUnsafe nodeMeta seen todo expr expr₁ nm empty store nextName nextEmpty arity levels args).eval
      (Twin.Body.Kernel.parse.Input.check_uninterpreted_expr_loop0_loop0 params iter s root
        rejectsUnsafe nodeMeta seen todo expr expr₁ nm empty store nextName nextEmpty arity levels args).entry
        q = Result.ok (out, rest)) :
    parse.Input.check_uninterpreted_expr_loop0_loop0 params iter s root rejectsUnsafe nodeMeta seen todo
      expr expr₁ nm empty store nextName nextEmpty arity levels args = Result.ok out := by
  rw [Twin.Body.Kernel.parse.Input.check_uninterpreted_expr_loop0_loop0.eq_body] at run
  let spec (_ : Unit) (p : Slice U32 × core.slice.iter.Iter U32 × parse.Input × U32 × Bool ×
      scope_backend.Meta × SeenExprs × ExprTodo × U32 × U32 × U32 × Bool ×
      scope_backend.Storage × U32 × Bool × Usize × UnivArgs × Slice U32)
      (q : Cursor pureSignature) (out : Sum parse.Input (ExprErr × parse.Input)) (_ : Cursor pureSignature) :=
    let (params, iter, s, root, rejectsUnsafe, nodeMeta, seen, todo, expr, expr₁, nm, empty,
      store, nextName, nextEmpty, arity, levels, args) := p
    ArenaWF s.env.names → ArenaWF s.t.u.levels →
      AllReplies (LegalReply pureSessionProgram.closures o) q →
      parse.Input.check_uninterpreted_expr_loop0_loop0 params iter s root rejectsUnsafe nodeMeta seen todo
        expr expr₁ nm empty store nextName nextEmpty arity levels args = Result.ok out
  refine Body.mutual_spec (spec := spec) _ ?_ ()
    (params, iter, s, root, rejectsUnsafe, nodeMeta, seen, todo, expr, expr₁, nm, empty,
      store, nextName, nextEmpty, arity, levels, args) q out rest run names wf legal
  intro _ ⟨params, iter, s, root, rejectsUnsafe, nodeMeta, seen, todo, expr, expr₁, nm, empty,
    store, nextName, nextEmpty, arity, levels, args⟩ cc ih cursor out tail run names wf legal
  rw [parse.Input.check_uninterpreted_expr_loop0_loop0.eq_def]
  obtain ⟨⟨level, iter⟩, iterRun, run⟩ := bind_lift_ok run
  rw [iterRun, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases level with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some l =>
    dsimp only
    obtain ⟨allowed, mid, inspect, run⟩ := bind_body_ok run
    rw [term.Universes.level_allowed_src wf legal inspect, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ inspect
    replace legal := allReplies_suffix (pre ▸ legal)
    by_cases valid : allowed = true
    · rw [ite_eq_left valid]
      exact ih () (params, iter, s, root, rejectsUnsafe, nodeMeta, seen, todo, expr, expr₁, nm,
        empty, store, nextName, nextEmpty, arity, levels, args) _ _ _
        (MBody.evalWith_call_ok ((evalWith_dite_pos valid).symm.trans run)) names wf legal
    · rw [ite_eq_right valid]
      replace run := (evalWith_dite_neg valid).symm.trans run
      obtain ⟨err, mid, failRun, run⟩ := bind_body_ok run
      rw [error.undefined_universe_src names wf legal failRun, bind_ok]
      exact (MBody.evalWith_lift_ok run).1


local macro "uninterpreted_matches" : tactic => `(tactic|
  try simp only [nbe.Engine.heartbeat.match_1,
    quotient.check_primitive.match_1,
    storage.words_hash_loop.match_1,
    parse.Input.check_uninterpreted_expr_loop0.match_1,
    parse.Input.check_uninterpreted_expr_loop0.match_4,
    parse.Input.check_uninterpreted_expr_loop0.match_6,
    parse.Input.check_uninterpreted_expr_loop0.match_8,
    parse.Input.check_uninterpreted_expr_loop0.match_10,
    parse.Input.check_uninterpreted_expr_loop0.match_12,
    parse.Input.check_uninterpreted_expr_loop0.match_14,
    parse.Input.check_uninterpreted_expr_loop0.match_16,
    parse.Input.check_uninterpreted_expr_loop0.match_18,
    parse.Input.check_uninterpreted_expr_loop0.match_20,
    parse.Input.check_uninterpreted_expr_loop0.match_22,
    parse.Input.check_uninterpreted_expr_loop0.match_24,
    parse.Input.check_uninterpreted_expr_loop0.match_26]
)

set_option hygiene false in
set_option hygiene false in
local macro "uninterpreted_tail_eq " tailRun:ident reads:term : tactic => `(tactic| (
  first
  | (have pureStep : Result.ok _ = Result.ok step := stepEq
     change (Aeneas.Std.bind (Result.ok _) _) = Result.ok out
     rw [pureStep, bind_ok])
  | erw [stepEq, bind_ok]
  obtain ⟨action, finish, actionRun⟩ := bind_lift_ok $tailRun
  change (Aeneas.Std.bind _ _) = Result.ok out
  erw [finish, bind_ok]
  cases action with
  | inl triple =>
    obtain ⟨s', seen', todo'⟩ := triple
    obtain ⟨next, finish2, nextRun⟩ := bind_lift_ok actionRun
    change (Aeneas.Std.bind _ _) = Result.ok out
    erw [finish2, bind_ok]
    have eq := Result.ok_injective finish2
    subst next
    change parse.Input.check_uninterpreted_expr_loop0 params scope todo' s' root
      rejectsUnsafe nodeMeta seen' = Result.ok out
    apply (ih () (params, scope, todo', s', root, rejectsUnsafe, nodeMeta, seen') _ _ _
      (MBody.evalWith_call_ok nextRun)).2 _ legal
    clear nextRun
    unwind stepEq
    all_goals
      cases Result.ok_injective stepEq
      first
      | (cases Result.ok_injective finish <;> exact $reads)
      | (unwind finish; all_goals (cases Result.ok_injective finish <;> exact $reads))
  | inr result =>
    obtain ⟨next, finish2, nextRun⟩ := bind_lift_ok actionRun
    change (Aeneas.Std.bind _ _) = Result.ok out
    erw [finish2, bind_ok]
    have eq := Result.ok_injective finish2
    subst next
    exact (MBody.evalWith_lift_ok nextRun).1
))

set_option hygiene false in
local macro "uninterpreted_tail " stepFinish:ident tailRun:ident reads:term : tactic => `(tactic| (
  uninterpreted_matches
  obtain ⟨stepEq, stepCursor⟩ := MBody.evalWith_lift_ok $stepFinish
  try subst midStep
  uninterpreted_tail_eq $tailRun $reads
))

set_option hygiene false in
local macro "uninterpreted_name" : tactic => `(tactic| (
  obtain ⟨pool, poolRun, stepRun⟩ := bind_lift_ok stepRun
  have poolEq : pool = s.env.names := (Result.ok_injective poolRun).symm
  subst pool
  rw [poolRun, bind_ok]
  obtain ⟨i, cast, stepRun⟩ := bind_lift_ok stepRun
  rw [cast, bind_ok]
  obtain ⟨found, mid, inspect, namedRun⟩ := bind_body_ok stepRun
  have source : verified_arena.Arena.try_get
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names i = Result.ok found :=
    arena_try_get_transfer .ArcStr wf.names.base legal inspect
  rw [source, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ inspect
  replace legal := allReplies_suffix (pre ▸ legal)
))

set_option hygiene false in
local macro "uninterpreted_unsafe " ds:ident : tactic => `(tactic| (
  by_cases rejects : rejectsUnsafe = true
  all_goals
    first
    | have rejectNo : ¬rejectsUnsafe = true := rejects
      uninterpreted_matches
      rw [ite_eq_right rejectNo]
      replace unsafeRun := (evalWith_dite_neg rejectNo).symm.trans unsafeRun
    | have rejectYes : rejectsUnsafe = true := rejects
      uninterpreted_matches
      rw [ite_eq_left rejectYes]
      replace unsafeRun := (evalWith_dite_pos rejectYes).symm.trans unsafeRun
      by_cases flagged : ($ds).unsafe_ = true
      all_goals
        first
        | have safe : ¬($ds).unsafe_ = true := flagged
          rw [ite_eq_right safe]
          replace unsafeRun := (evalWith_dite_neg safe).symm.trans unsafeRun
        | have failure : ($ds).unsafe_ = true := flagged
          rw [ite_eq_left failure]
          replace unsafeRun := (evalWith_dite_pos failure).symm.trans unsafeRun
          obtain ⟨pool, poolRun, unsafeRun⟩ := bind_lift_ok unsafeRun
          have poolEq : pool = s.env.names := (Result.ok_injective poolRun).symm
          subst pool
          try rw [poolRun]
          simp only [bind_ok]
          obtain ⟨j, castAgain, unsafeRun⟩ := bind_lift_ok unsafeRun
          have same : j = i := Result.ok_injective (castAgain.symm.trans cast)
          subst j
          obtain ⟨text, mid, read, unsafeRun⟩ := bind_body_ok unsafeRun
          have source : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
              alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names i = Result.ok text :=
            arena_index_transfer .ArcStr wf.names.base legal read
          rw [source, bind_ok]
          obtain ⟨_, pre⟩ := body_prefix _ _ read
          replace legal := allReplies_suffix (pre ▸ legal)
))

set_option maxHeartbeats 2500000 in
-- The emitted round has separate scope and diagnostic phases for constants.
private theorem uninterpreted_loop_src {params : Slice U32} {scope : ScopeMap} {todo : ExprTodo}
    {s : parse.Input} {root : U32}
    {rejectsUnsafe : Bool} {nodeMeta : scope_backend.Meta} {seen : SeenExprs}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {out : Sum parse.Input (DepsResult × parse.Input)}
    (wf : DepsReads s) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.check_uninterpreted_expr_loop0 params scope todo s root
      rejectsUnsafe nodeMeta seen).eval
      (Twin.Body.Kernel.parse.Input.check_uninterpreted_expr_loop0 params scope todo s root
        rejectsUnsafe nodeMeta seen).entry q = Result.ok (out, rest)) :
    parse.Input.check_uninterpreted_expr_loop0 params scope todo s root rejectsUnsafe nodeMeta seen =
      Result.ok out := by
  rw [Twin.Body.Kernel.parse.Input.check_uninterpreted_expr_loop0.eq_body] at run
  let spec (_ : Unit) (p : Slice U32 × ScopeMap × ExprTodo × parse.Input × U32 ×
      Bool × scope_backend.Meta × SeenExprs)
      (q : Cursor pureSignature) (out : Sum parse.Input (DepsResult × parse.Input))
      (rest : Cursor pureSignature) :=
    let (params, scope, todo, s, root, rejectsUnsafe, nodeMeta, seen) := p
    (∃ pre, q = pre ++ rest) ∧
      (DepsReads s → AllReplies (LegalReply pureSessionProgram.closures o) q →
        parse.Input.check_uninterpreted_expr_loop0 params scope todo s root rejectsUnsafe nodeMeta seen =
          Result.ok out)
  refine (Body.mutual_spec (spec := spec) _ ?_ ()
    (params, scope, todo, s, root, rejectsUnsafe, nodeMeta, seen) q out rest run).2 wf legal
  intro _ ⟨params, scope, todo, s, root, rejectsUnsafe, nodeMeta, seen⟩ cc ih cursor out tail run
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
  intro wf legal
  rw [parse.Input.check_uninterpreted_expr_loop0.eq_def]
  obtain ⟨⟨expr, todo⟩, pop, run⟩ := bind_lift_ok run
  rw [pop, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases expr with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some e =>
    dsimp only
    obtain ⟨⟨fresh, seen⟩, newEntry, run⟩ := bind_lift_ok run
    rw [newEntry, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    by_cases new : fresh = true
    · rw [ite_eq_left new]
      replace run := (evalWith_dite_pos new).symm.trans run
      obtain ⟨store, derefRun, run⟩ := bind_lift_ok run
      have storeEq : store = s.t.scope := (Result.ok_injective derefRun).symm
      subst store
      rw [derefRun, bind_ok]
      obtain ⟨node, mid, inspect, run⟩ := bind_body_ok run
      rw [scope_backend.Storage.view_node_src wf.terms.packed wf.terms.extra legal inspect, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ inspect
      replace legal := allReplies_suffix (pre ▸ legal)
      cases node
      all_goals dsimp only at run ⊢
      all_goals obtain ⟨step, midStep, stepRun, tailRun⟩ := MBody.evalWith_bind_ok run
      case Bound _ | Free _ | App _ _ | Lam _ _ | Pi _ _ | Let _ _ _ =>
        uninterpreted_tail stepRun tailRun wf
      case «Sort» l =>
        obtain ⟨valid, mid, allowed, stepRun⟩ := bind_body_ok stepRun
        rw [term.Universes.level_allowed_src wf.levels legal allowed, bind_ok]
        obtain ⟨_, pre⟩ := body_prefix _ _ allowed
        replace legal := allReplies_suffix (pre ▸ legal)
        by_cases yes : valid = true
        · rw [ite_eq_left yes]
          replace stepRun := (evalWith_dite_pos yes).symm.trans stepRun
          uninterpreted_tail stepRun tailRun wf
        · rw [ite_eq_right yes]
          replace stepRun := (evalWith_dite_neg yes).symm.trans stepRun
          obtain ⟨_, mid, report, stepRun⟩ := bind_body_ok stepRun
          rw [error.undefined_universe_src wf.names wf.levels legal report, bind_ok]
          obtain ⟨_, pre⟩ := body_prefix _ _ report
          replace legal := allReplies_suffix (pre ▸ legal)
          uninterpreted_tail stepRun tailRun wf
      case Nat =>
        obtain ⟨_, spellings, stepRun⟩ := bind_lift_ok stepRun
        rw [spellings, bind_ok]
        obtain ⟨r, mid, lookup, stepRun⟩ := bind_body_ok stepRun
        rw [parse.Input.literal_dependencies_src wf.nameMap wf.declMap wf.localMap wf.closures wf.names legal lookup, bind_ok]
        obtain ⟨_, pre⟩ := body_prefix _ _ lookup
        replace legal := allReplies_suffix (pre ▸ legal)
        cases r <;> uninterpreted_tail stepRun tailRun wf
      case Str =>
        obtain ⟨⟨r, next⟩, mid, lookup, stepRun⟩ := bind_body_ok stepRun
        have source := parse.Input.string_literal_support_src wf.terms.packed wf.terms.extra wf.terms.level_args wf.levels
          wf.names wf.nameMap wf.declMap wf.localMap wf.closures legal lookup
        have after := string_support_reads wf source
        rw [source, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        obtain ⟨_, pre⟩ := body_prefix _ _ lookup
        replace legal := allReplies_suffix (pre ▸ legal)
        cases r <;> uninterpreted_tail stepRun tailRun after
      case Proj nm _ expr =>
        uninterpreted_name
        by_cases missing : core.option.Option.is_none found = true
        · rw [ite_eq_left missing]
          replace namedRun := (evalWith_dite_pos missing).symm.trans namedRun
          uninterpreted_tail namedRun tailRun wf
        rw [ite_eq_right missing]
        replace namedRun := (evalWith_dite_neg missing).symm.trans namedRun
        obtain ⟨res, mid, dep, stepRun⟩ := bind_body_ok namedRun
        obtain ⟨checked, midCheck, checkRun, projFinish⟩ := MBody.evalWith_bind_ok stepRun
        rw [parse.views.Input.get_dependency_src wf.declMap wf.closures wf.names legal dep, bind_ok]
        obtain ⟨_, pre⟩ := body_prefix _ _ dep
        replace legal := allReplies_suffix (pre ▸ legal)
        cases res with
        | Err err =>
          obtain ⟨checkedEq, rfl⟩ := MBody.evalWith_lift_ok checkRun
          uninterpreted_matches
          erw [checkedEq, bind_ok]
          have checkedValue := Result.ok_injective checkedEq
          subst checked
          uninterpreted_tail projFinish tailRun wf
        | Ok owner =>
          obtain ⟨action, midAction, unsafeRun, checkRun⟩ := MBody.evalWith_bind_ok checkRun
          dsimp only
          uninterpreted_unsafe owner
          all_goals
            obtain ⟨safeEq, rfl⟩ := MBody.evalWith_lift_ok unsafeRun
            rw [safeEq, bind_ok]
            unwind safeEq
            all_goals cases Result.ok_injective safeEq
            obtain ⟨checkedEq, rfl⟩ := MBody.evalWith_lift_ok checkRun
            erw [checkedEq, bind_ok]
            unwind checkedEq
            all_goals cases Result.ok_injective checkedEq
            uninterpreted_tail projFinish tailRun wf
      case Const nm empty =>
        uninterpreted_name
        by_cases missing : core.option.Option.is_none found = true
        · rw [ite_eq_left missing]
          replace namedRun := (evalWith_dite_pos missing).symm.trans namedRun
          uninterpreted_tail namedRun tailRun wf
        rw [ite_eq_right missing]
        replace namedRun := (evalWith_dite_neg missing).symm.trans namedRun
        obtain ⟨_, scopeIter, findRun⟩ := bind_lift_ok namedRun
        rw [scopeIter, bind_ok]
        obtain ⟨⟨recursive, _⟩, findScope, chooseRun⟩ := bind_lift_ok findRun
        rw [findScope, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        obtain ⟨choice, midChoice, choiceRun, parseArgsThen⟩ := MBody.evalWith_bind_ok chooseRun
        cases recursive
        case' some pair =>
          obtain ⟨_, arity⟩ := pair
          obtain ⟨choiceEq, rfl⟩ := MBody.evalWith_lift_ok choiceRun
          uninterpreted_matches
          erw [choiceEq, bind_ok]
        case' none =>
          uninterpreted_matches
          obtain ⟨res, mid, lookup, choiceRun⟩ := bind_body_ok choiceRun
          rw [parse.views.Input.get_dependency_src wf.declMap wf.closures wf.names legal lookup, bind_ok]
          obtain ⟨_, pre⟩ := body_prefix _ _ lookup
          replace legal := allReplies_suffix (pre ▸ legal)
          obtain ⟨checked, midCheck, checkRun, choiceFinish⟩ := MBody.evalWith_bind_ok choiceRun
          cases res
          case' Err err =>
            uninterpreted_matches
            obtain ⟨checkedEq, rfl⟩ := MBody.evalWith_lift_ok checkRun
            erw [checkedEq, bind_ok]
            unwind checkedEq
            all_goals cases Result.ok_injective checkedEq
            obtain ⟨choiceEq, rfl⟩ := MBody.evalWith_lift_ok choiceFinish
            erw [choiceEq, bind_ok]
          case' Ok row =>
            obtain ⟨action, midAct, unsafeRun, checkRun⟩ := MBody.evalWith_bind_ok checkRun
            dsimp only
            uninterpreted_unsafe row
            all_goals
              obtain ⟨safeEq, rfl⟩ := MBody.evalWith_lift_ok unsafeRun
              rw [safeEq, bind_ok]
              unwind safeEq
              all_goals cases Result.ok_injective safeEq
              obtain ⟨checkedEq, rfl⟩ := MBody.evalWith_lift_ok checkRun
              erw [checkedEq, bind_ok]
              unwind checkedEq
              all_goals cases Result.ok_injective checkedEq
              obtain ⟨choiceEq, rfl⟩ := MBody.evalWith_lift_ok choiceFinish
              erw [choiceEq, bind_ok]
        all_goals
          obtain ⟨decoded, midArgs, argsRun, constFinish⟩ := MBody.evalWith_bind_ok parseArgsThen
          cases choice with
          | inr refusal =>
            obtain ⟨r, t⟩ := refusal
            uninterpreted_matches
            obtain ⟨decodedEq, rfl⟩ := MBody.evalWith_lift_ok argsRun
            erw [decodedEq, bind_ok]
            cases Result.ok_injective decodedEq
            uninterpreted_tail constFinish tailRun wf
          | inl scopedResult =>
            uninterpreted_matches
            obtain ⟨scopeSeen, scopeTodo, arity⟩ := scopedResult
            uninterpreted_matches
            obtain ⟨levels, midLevels, levelsRun, checkArityRun⟩ := MBody.evalWith_bind_ok argsRun
            try dsimp only
            by_cases mono : empty = true
            case' pos =>
              rw [ite_eq_left mono]
              replace levelsRun := (evalWith_dite_pos mono).symm.trans levelsRun
              obtain ⟨levelsEq, rfl⟩ := MBody.evalWith_lift_ok levelsRun
              erw [levelsEq]
              simp only [Aeneas.Std.uncurry_apply_pair, bind_ok]
            case' neg =>
              rw [ite_eq_right mono]
              replace levelsRun := (evalWith_dite_neg mono).symm.trans levelsRun
              obtain ⟨store, derefRun, levelsRun⟩ := bind_lift_ok levelsRun
              have storeEq : store = s.t.scope := (Result.ok_injective derefRun).symm
              subst store
              have read := MBody.evalWith_ofBody_ok levelsRun
              simp only [Aeneas.Std.uncurry_apply_pair, bind_ok]
              erw [scope_backend.Storage.const_universe_args_src wf.terms.packed wf.terms.level_args legal read]
              simp only [Aeneas.Std.uncurry_apply_pair, bind_ok]
              obtain ⟨_, pre⟩ := body_prefix _ _ read
              replace legal := allReplies_suffix (pre ▸ legal)
            all_goals
              obtain ⟨actual, lenRun, arityThen⟩ := bind_lift_ok checkArityRun
              rw [lenRun, bind_ok]
              obtain ⟨arityCase, midArity, arityRun, decodedRun⟩ := MBody.evalWith_bind_ok arityThen
              by_cases mismatch : (arity != actual) = true
              case' pos =>
                rw [ite_eq_left mismatch]
                replace arityRun := (evalWith_dite_pos mismatch).symm.trans arityRun
                obtain ⟨again, lenAgain, arityRun⟩ := bind_lift_ok arityRun
                have same : again = actual := Result.ok_injective (lenAgain.symm.trans lenRun)
                subst again
                rw [bind_ok]
                obtain ⟨err, mid, report, arityRun⟩ := bind_body_ok arityRun
                rw [error.universe_arity_src wf.names legal report, bind_ok]
                obtain ⟨_, pre⟩ := body_prefix _ _ report
                replace legal := allReplies_suffix (pre ▸ legal)
                obtain ⟨arityEq, rfl⟩ := MBody.evalWith_lift_ok arityRun
                erw [arityEq, bind_ok]
                cases Result.ok_injective arityEq
              case' neg =>
                rw [ite_eq_right mismatch]
                replace arityRun := (evalWith_dite_neg mismatch).symm.trans arityRun
                obtain ⟨_, sliceRun, arityRun⟩ := bind_lift_ok arityRun
                rw [sliceRun, bind_ok]
                obtain ⟨_, iterRun, arityRun⟩ := bind_lift_ok arityRun
                rw [iterRun, bind_ok]
                obtain ⟨status, mid, walk, arityRun⟩ := bind_body_ok arityRun
                have walkSource := uninterpreted_args_src wf.names wf.levels legal walk
                have sameInput := Layered.Check.check_uninterpreted_expr_loop0_loop0_eq' walkSource
                erw [walkSource, bind_ok]
                obtain ⟨_, pre⟩ := body_prefix _ _ walk
                replace legal := allReplies_suffix (pre ▸ legal)
                cases status
                case' inl after =>
                  have unchanged : after = s := sameInput
                  subst after
                all_goals
                  uninterpreted_matches
                  obtain ⟨arityEq, rfl⟩ := MBody.evalWith_lift_ok arityRun
                  dsimp only at arityEq
                  erw [arityEq, bind_ok]
                  cases Result.ok_injective arityEq
              all_goals
                obtain ⟨decodedEq, rfl⟩ := MBody.evalWith_lift_ok decodedRun
                erw [decodedEq, bind_ok]
                cases Result.ok_injective decodedEq
                uninterpreted_tail constFinish tailRun wf
    · rw [ite_eq_right new]
      exact (ih () (params, scope, todo, s, root, rejectsUnsafe, nodeMeta, seen) _ _ _
        (MBody.evalWith_call_ok ((evalWith_dite_neg new).symm.trans run))).2 wf legal


/-- Replay the structural expression scan under the idle declaration and spelling lookups. -/
theorem parse.Input.check_uninterpreted_expr_idle_src {s out : parse.Input}
    {root : U32} {params : Slice U32} {scope : ScopeMap} {rejectsUnsafe : Bool}
    {r : DepsResult} {o : Option InputId} {q rest : Cursor pureSignature}
    (terms : TermStoreWF s.t.scope) (levels : ArenaWF s.t.u.levels) (names : ArenaWF s.env.names)
    (idle : s.views.current = none)
    (empty : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash s.views.«local» = Result.ok 0#usize)
    (unpackedNames : s.env.name_map.flat = none) (unpackedDecls : s.env.decls.flat = none)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.check_uninterpreted_expr s root params scope rejectsUnsafe).eval
      (Twin.Body.Kernel.parse.Input.check_uninterpreted_expr s root params scope rejectsUnsafe).entry q =
        Result.ok ((r, out), rest)) :
    s.check_uninterpreted_expr root params scope rejectsUnsafe = Result.ok (r, out) := by
  rw [Twin.Body.Kernel.parse.Input.check_uninterpreted_expr.eq_body] at run
  rw [parse.Input.check_uninterpreted_expr.eq_def]
  obtain ⟨store, derefRun, run⟩ := body_bind_lift_ok run
  have storeEq : store = s.t.scope := (Result.ok_injective derefRun).symm
  subst store
  rw [derefRun, bind_ok]
  obtain ⟨nodeMeta, mid, inspect, run⟩ := body_bind_ok run
  rw [scope_backend.Storage.meta_at_src terms.packed terms.free_bounds terms.wide_masks legal inspect,
    bind_ok]
  obtain ⟨bound, boundRun, run⟩ := body_bind_lift_ok run
  rw [boundRun, bind_ok]
  by_cases loose : (bound != 0#u16) = true
  · rw [ite_eq_left loose]
    exact (body_lift_ok ((body_dite_pos loose).symm.trans run)).1
  rw [ite_eq_right loose]
  replace run := (body_dite_neg loose).symm.trans run
  by_cases free : (nodeMeta.free != 0#u32) = true
  · rw [ite_eq_left free]
    exact (body_lift_ok ((body_dite_pos free).symm.trans run)).1
  rw [ite_eq_right free]
  replace run := (body_dite_neg free).symm.trans run
  obtain ⟨seen, seenRun, run⟩ := body_bind_lift_ok run
  rw [seenRun, bind_ok]
  obtain ⟨initial, sliceRun, run⟩ := body_bind_lift_ok run
  rw [sliceRun, bind_ok]
  change (Aeneas.Std.bind (parse.Input.check_uninterpreted_expr_loop0 params scope
    (alloc.slice.Slice.into_vec initial) s root rejectsUnsafe nodeMeta seen) _) = Result.ok (r, out)
  obtain ⟨status, endStatus, walk, run⟩ := body_bind_ok run
  obtain ⟨_, pre⟩ := body_prefix _ _ inspect
  have legalInspect := allReplies_suffix (pre ▸ legal)
  have wf : DepsReads s := ⟨terms, levels, names, idle, empty, unpackedNames, unpackedDecls⟩
  rw [uninterpreted_loop_src wf legalInspect walk, bind_ok]
  exact (body_lift_ok run).1

set_option maxHeartbeats 1500000 in
/-- Replay declaration universe checking given the fast parameter test. -/
theorem parse.Input.check_universe_scope_idle_of_params_src
    {s out : parse.Input} {root nm : U32} {params : Slice U32} {r : DepsResult}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (terms : TermStoreWF s.t.scope) (levels : ArenaWF s.t.u.levels) (names : ArenaWF s.env.names)
    (idle : s.views.current = none)
    (empty : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash s.views.«local» = Result.ok 0#usize)
    (unpackedNames : s.env.name_map.flat = none) (unpackedDecls : s.env.decls.flat = none)
    (paramsSrc : ∀ {q₁ rest₁ : Cursor pureSignature} {b : Bool} {s₁ : parse.Input},
      AllReplies (LegalReply pureSessionProgram.closures o) q₁ →
      (Twin.Body.Kernel.parse.Input.params_within_fast s root params).eval
        (Twin.Body.Kernel.parse.Input.params_within_fast s root params).entry q₁ =
        Result.ok ((b, s₁), rest₁) →
      s.params_within_fast root params = Result.ok (b, s₁))
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.check_universe_scope s root params nm).eval
      (Twin.Body.Kernel.parse.Input.check_universe_scope s root params nm).entry q =
        Result.ok ((r, out), rest)) :
    s.check_universe_scope root params nm = Result.ok (r, out) := by
  rw [Twin.Body.Kernel.parse.Input.check_universe_scope.eq_body] at run
  rw [parse.Input.check_universe_scope.eq_def]
  obtain ⟨store, derefRun, run⟩ := body_bind_lift_ok run
  have storeEq : store = s.t.scope := (Result.ok_injective derefRun).symm
  subst store
  rw [derefRun, bind_ok]
  obtain ⟨poly, _, read, run⟩ := body_bind_ok run
  rw [scope_backend.Storage.polymorphic_at_src terms.packed legal read, bind_ok]
  by_cases polymorphic : poly = true
  · rw [ite_eq_left polymorphic]
    replace run := (body_dite_pos polymorphic).symm.trans run
    obtain ⟨_, pre⟩ := body_prefix _ _ read
    replace legal := allReplies_suffix (pre ▸ legal)
    obtain ⟨⟨accepted, next⟩, _, scopeRun, run⟩ := body_bind_ok run
    have scopeSource := paramsSrc legal scopeRun
    simp only [scopeSource, bind_ok, Aeneas.Std.uncurry_apply_pair]
    by_cases valid : accepted = true
    · rw [ite_eq_left valid]
      exact (body_lift_ok ((body_dite_pos valid).symm.trans run)).1
    rw [ite_eq_right valid]
    replace run := (body_dite_neg valid).symm.trans run
    obtain ⟨_, pre⟩ := body_prefix _ _ scopeRun
    replace legal := allReplies_suffix (pre ▸ legal)
    obtain ⟨_, emptyScope, run⟩ := body_bind_lift_ok run
    rw [emptyScope, bind_ok]
    have nextCore := Layered.Check.params_within_fast_install_core scopeSource
    have views : next.views = s.views := nextCore.2.2.2.2.2.2.2.1
    obtain ⟨⟨checked, final⟩, _, exprRun, run⟩ := body_bind_ok run
    have exprSource := parse.Input.check_uninterpreted_expr_idle_src
      (nextCore.1.symm ▸ terms) (nextCore.1.symm ▸ levels) (nextCore.2.1.symm ▸ names)
      (views.symm ▸ idle) (views.symm ▸ empty)
      (nextCore.2.1.symm ▸ unpackedNames) (nextCore.2.1.symm ▸ unpackedDecls) legal exprRun
    simp only [exprSource, bind_ok, Aeneas.Std.uncurry_apply_pair]
    cases checked <;> dsimp only at run ⊢
    · have failed := (body_lift_ok run).1
      simp [fail] at failed
    · obtain ⟨_, pre⟩ := body_prefix _ _ exprRun
      obtain ⟨_, _, diag, run⟩ := body_bind_ok run
      have finalTerms := (Layered.Check.check_uninterpreted_expr_install_core exprSource).1.trans nextCore.1
      rw [parse.Input.declaration_scope_error_src (finalTerms.symm ▸ terms.packed)
        (allReplies_suffix (pre ▸ legal)) diag, bind_ok]
      exact (body_lift_ok run).1
  · rw [ite_eq_right polymorphic]
    exact (body_lift_ok ((body_dite_neg polymorphic).symm.trans run)).1

end Leap.Host.Transfer
