module

public import LeapRefinement.Transfer.Twin.StringSchemaM4
meta import Layered.Check.Unwind

/-! Source replay for the dependency walks used in declaration validation. -/

@[expose] public section

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors

private abbrev DepsResult := core.result.Result Unit (error_ast.Error error.Diagnostic)
private abbrev DepsTodo := alloc.vec.Vec U32

private structure DepsReads (s : parse.Input) : Prop where
  packed : ArenaWF s.t.scope.packed
  extra : ArenaWF s.t.scope.extra
  levelArgs : ArenaWF s.t.scope.level_args
  levels : ArenaWF s.t.u.levels
  names : ArenaWF s.env.names
  nameMap : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
    FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  declMap : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
    FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  localMap : ∀ len, storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash s.views.«local» = .ok len → len ≠ 0#usize →
    ∀ fm, s.views.«local».flat = some fm →
      FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  closures : ∀ current, s.views.current = some current →
    FlatBaseOK GetKind.VecU64.kind.record s.views.closures

private theorem DepsReads.congr {s t : parse.Input} (wf : DepsReads s)
    (terms : t.t = s.t) (env : t.env = s.env) (views : t.views = s.views) :
    DepsReads t :=
  ⟨terms.symm ▸ wf.packed, terms.symm ▸ wf.extra, terms.symm ▸ wf.levelArgs, terms.symm ▸ wf.levels,
    env.symm ▸ wf.names, env.symm ▸ wf.nameMap, env.symm ▸ wf.declMap, views.symm ▸ wf.localMap,
    views.symm ▸ wf.closures⟩

private theorem string_support_reads {s t : parse.Input} {r : DepsResult}
    (wf : DepsReads s) (run : parse.Input.string_literal_support s = .ok (r, t)) :
    DepsReads t := by
  unfold parse.Input.string_literal_support at run
  unwind run
  all_goals
    cases Result.ok_injective run
    exact wf.congr rfl rfl rfl

set_option hygiene false in
local macro "deps_continue " loop:ident reads:term : tactic => `(tactic| (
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
    change $loop todo next = .ok out
    apply (ih () (todo, next) _ _ _ (MBody.evalWith_call_ok run)).2 _ legal
    clear run
    have firstEq := Result.ok_injective pureStep
    subst first
    cases Result.ok_injective finish <;> exact $reads
))

set_option maxHeartbeats 1500000 in
-- The emitted dependency round contains nested branches for memo and journal updates.
theorem parse.Input.check_dependencies_loop_loop_src {s : parse.Input} {todo : alloc.vec.Vec U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (packed : ArenaWF s.t.scope.packed) (extra : ArenaWF s.t.scope.extra)
    (levelArgs : ArenaWF s.t.scope.level_args) (levels : ArenaWF s.t.u.levels)
    (names : ArenaWF s.env.names)
    (nameMap : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (declMap : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (localMap : ∀ len, storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash s.views.«local» = .ok len → len ≠ 0#usize →
      ∀ fm, s.views.«local».flat = some fm →
        FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.check_dependencies_loop_loop todo s).eval
      (Twin.Body.Kernel.parse.Input.check_dependencies_loop_loop todo s).entry q = .ok (out, rest)) :
    parse.Input.check_dependencies_loop_loop todo s = .ok out := by
  have wf : DepsReads s := ⟨packed, extra, levelArgs, levels, names, nameMap, declMap, localMap, closures⟩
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
    rw [derefRun, bind_ok, scope_backend.Storage.view_node_src wf.packed wf.extra legal inspect, bind_ok]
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
          unwind liftRun
          all_goals
            cases Result.ok_injective liftRun
            all_goals exact wf.congr rfl rfl rfl
    case Const n _ =>
      obtain ⟨first, afterAction, actionRun, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨res, mid, inspect, actionRun⟩ := bind_body_ok actionRun
      have source := parse.views.Input.get_dependency_src wf.declMap wf.closures wf.names legal inspect
      rw [source, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ inspect
      replace legal := allReplies_suffix (pre ▸ legal)
      cases res <;> deps_continue parse.Input.check_dependencies_loop_loop wf
    case Nat =>
      obtain ⟨first, afterAction, actionRun, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨_, spellings, actionRun⟩ := bind_lift_ok actionRun
      rw [spellings, bind_ok]
      obtain ⟨res, mid, inspect, actionRun⟩ := bind_body_ok actionRun
      have source := parse.Input.literal_dependencies_src wf.nameMap wf.declMap wf.localMap wf.closures wf.names legal inspect
      rw [source, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ inspect
      replace legal := allReplies_suffix (pre ▸ legal)
      cases res <;> deps_continue parse.Input.check_dependencies_loop_loop wf
    case Str =>
      obtain ⟨first, afterAction, actionRun, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨⟨res, next⟩, mid, inspect, actionRun⟩ := bind_body_ok actionRun
      have source := parse.Input.string_literal_support_src wf.packed wf.extra wf.levelArgs wf.levels
        wf.names wf.nameMap wf.declMap wf.localMap wf.closures legal inspect
      have after := string_support_reads wf source
      rw [source, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      obtain ⟨_, pre⟩ := body_prefix _ _ inspect
      replace legal := allReplies_suffix (pre ▸ legal)
      cases res <;> deps_continue parse.Input.check_dependencies_loop_loop after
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
      cases res <;> deps_continue parse.Input.check_dependencies_loop_loop (wf.congr rfl rfl rfl)

/-- The wrapper returns the same dependency memo, traversal stack and verdict as the source. -/
theorem parse.Input.check_dependencies_loop_src {s : parse.Input} {todo : alloc.vec.Vec U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (packed : ArenaWF s.t.scope.packed) (extra : ArenaWF s.t.scope.extra)
    (levelArgs : ArenaWF s.t.scope.level_args) (levels : ArenaWF s.t.u.levels)
    (names : ArenaWF s.env.names)
    (nameMap : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (declMap : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (localMap : ∀ len, storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash s.views.«local» = .ok len → len ≠ 0#usize →
      ∀ fm, s.views.«local».flat = some fm →
        FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.parse.Input.check_dependencies_loop s todo).eval
      (Twin.Body.Kernel.parse.Input.check_dependencies_loop s todo).entry q = .ok (out, rest)) :
    parse.Input.check_dependencies_loop s todo = .ok out := by
  rw [Twin.Body.Kernel.parse.Input.check_dependencies_loop.eq_body] at run
  rw [parse.Input.check_dependencies_loop.eq_def]
  exact parse.Input.check_dependencies_loop_loop_src packed extra levelArgs levels names
    nameMap declMap localMap closures legal run

private theorem dependency_mark_reads {s t : parse.Input} {e : U32} {old : Bool}
    (wf : DepsReads s) (run : parse.Input.mark_dependency s e = .ok (old, t)) :
    DepsReads t := by
  unfold parse.Input.mark_dependency at run
  unwind run
  all_goals
    cases Result.ok_injective run
    exact wf.congr rfl rfl rfl

set_option maxHeartbeats 1500000 in
-- The recording round updates the stream memo and preserves the term and declaration reads.
theorem parse.Input.check_dependencies_monotonic_loop_loop_src {s : parse.Input} {todo : alloc.vec.Vec U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (packed : ArenaWF s.t.scope.packed) (extra : ArenaWF s.t.scope.extra)
    (levelArgs : ArenaWF s.t.scope.level_args) (levels : ArenaWF s.t.u.levels)
    (names : ArenaWF s.env.names)
    (nameMap : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (declMap : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (localMap : ∀ len, storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash s.views.«local» = .ok len → len ≠ 0#usize →
      ∀ fm, s.views.«local».flat = some fm →
        FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.check_dependencies_monotonic_loop_loop todo s).eval
      (Twin.Body.Kernel.parse.Input.check_dependencies_monotonic_loop_loop todo s).entry q = .ok (out, rest)) :
    parse.Input.check_dependencies_monotonic_loop_loop todo s = .ok out := by
  have wf : DepsReads s := ⟨packed, extra, levelArgs, levels, names, nameMap, declMap, localMap, closures⟩
  rw [Twin.Body.Kernel.parse.Input.check_dependencies_monotonic_loop_loop.eq_body] at run
  let spec (_ : Unit) (p : DepsTodo × parse.Input)
      (q : Cursor pureSignature) (out : DepsResult × parse.Input × DepsTodo)
      (rest : Cursor pureSignature) :=
    (∃ pre, q = pre ++ rest) ∧
      (DepsReads p.2 → AllReplies (LegalReply pureSessionProgram.closures o) q →
        parse.Input.check_dependencies_monotonic_loop_loop p.1 p.2 = .ok out)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (todo, s) q out rest run).2 wf legal
  intro _ ⟨todo, s⟩ cc ih cursor out tail run
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
  intro wf legal
  rw [parse.Input.check_dependencies_monotonic_loop_loop.eq_def]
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
    rw [derefRun, bind_ok, scope_backend.Storage.view_node_src wf.packed wf.extra legal inspect, bind_ok]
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
        change parse.Input.check_dependencies_monotonic_loop_loop todo next = .ok out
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
          unwind liftRun
          all_goals
            cases Result.ok_injective liftRun
            all_goals exact wf.congr rfl rfl rfl
    case Const n _ =>
      obtain ⟨first, afterAction, actionRun, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨res, mid, inspect, actionRun⟩ := bind_body_ok actionRun
      have source := parse.views.Input.get_dependency_src wf.declMap wf.closures wf.names legal inspect
      rw [source, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ inspect
      replace legal := allReplies_suffix (pre ▸ legal)
      cases res <;> deps_continue parse.Input.check_dependencies_monotonic_loop_loop wf
    case Nat =>
      obtain ⟨first, afterAction, actionRun, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨_, spellings, actionRun⟩ := bind_lift_ok actionRun
      rw [spellings, bind_ok]
      obtain ⟨res, mid, inspect, actionRun⟩ := bind_body_ok actionRun
      have source := parse.Input.literal_dependencies_src wf.nameMap wf.declMap wf.localMap wf.closures wf.names legal inspect
      rw [source, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ inspect
      replace legal := allReplies_suffix (pre ▸ legal)
      cases res <;> deps_continue parse.Input.check_dependencies_monotonic_loop_loop wf
    case Str =>
      obtain ⟨first, afterAction, actionRun, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨⟨res, next⟩, mid, inspect, actionRun⟩ := bind_body_ok actionRun
      have source := parse.Input.string_literal_support_src wf.packed wf.extra wf.levelArgs wf.levels
        wf.names wf.nameMap wf.declMap wf.localMap wf.closures legal inspect
      have after := string_support_reads wf source
      rw [source, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      obtain ⟨_, pre⟩ := body_prefix _ _ inspect
      replace legal := allReplies_suffix (pre ▸ legal)
      cases res <;> deps_continue parse.Input.check_dependencies_monotonic_loop_loop after
    case Proj n i a =>
      obtain ⟨first, afterAction, actionRun, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨⟨seen, memo⟩, memoRun, actionRun⟩ := bind_lift_ok actionRun
      rw [memoRun, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      obtain ⟨_, todoRun, actionRun⟩ := bind_lift_ok actionRun
      rw [todoRun, bind_ok]
      obtain ⟨res, mid, inspect, actionRun⟩ := bind_body_ok actionRun
      have source := parse.views.Input.get_dependency_src (s := { s with stream_memo := memo })
        wf.declMap wf.closures wf.names legal inspect
      rw [source, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ inspect
      replace legal := allReplies_suffix (pre ▸ legal)
      cases res <;> deps_continue parse.Input.check_dependencies_monotonic_loop_loop (wf.congr rfl rfl rfl)

/-- The wrapper returns the same dependency memo, traversal stack and verdict as the source. -/
theorem parse.Input.check_dependencies_monotonic_loop_src {s : parse.Input} {todo : alloc.vec.Vec U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (packed : ArenaWF s.t.scope.packed) (extra : ArenaWF s.t.scope.extra)
    (levelArgs : ArenaWF s.t.scope.level_args) (levels : ArenaWF s.t.u.levels)
    (names : ArenaWF s.env.names)
    (nameMap : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (declMap : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (localMap : ∀ len, storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash s.views.«local» = .ok len → len ≠ 0#usize →
      ∀ fm, s.views.«local».flat = some fm →
        FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.parse.Input.check_dependencies_monotonic_loop s todo).eval
      (Twin.Body.Kernel.parse.Input.check_dependencies_monotonic_loop s todo).entry q = .ok (out, rest)) :
    parse.Input.check_dependencies_monotonic_loop s todo = .ok out := by
  rw [Twin.Body.Kernel.parse.Input.check_dependencies_monotonic_loop.eq_body] at run
  rw [parse.Input.check_dependencies_monotonic_loop.eq_def]
  exact parse.Input.check_dependencies_monotonic_loop_loop_src packed extra levelArgs levels names
    nameMap declMap localMap closures legal run

theorem parse.Input.check_dependencies_monotonic_src {s out : parse.Input} {root : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {o : Option InputId} {q rest : Cursor pureSignature}
    (packed : ArenaWF s.t.scope.packed) (extra : ArenaWF s.t.scope.extra)
    (levelArgs : ArenaWF s.t.scope.level_args) (levels : ArenaWF s.t.u.levels)
    (names : ArenaWF s.env.names)
    (nameMap : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (declMap : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (localMap : ∀ len, storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash s.views.«local» = .ok len → len ≠ 0#usize →
      ∀ fm, s.views.«local».flat = some fm →
        FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.parse.Input.check_dependencies_monotonic s root).eval
      (Twin.Body.Kernel.parse.Input.check_dependencies_monotonic s root).entry q = .ok ((r, out), rest)) :
    s.check_dependencies_monotonic root = .ok (r, out) := by
  rw [Twin.Body.Kernel.parse.Input.check_dependencies_monotonic.eq_body] at run
  rw [parse.Input.check_dependencies_monotonic.eq_def]
  obtain ⟨⟨todo, emptyTodo⟩, take, run⟩ := body_bind_lift_ok run
  rw [take, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨_, clearTodo, run⟩ := body_bind_lift_ok run
  rw [clearTodo, bind_ok]
  obtain ⟨memo, mark, run⟩ := body_bind_lift_ok run
  rw [mark, bind_ok]
  obtain ⟨_, push, run⟩ := body_bind_lift_ok run
  rw [push, bind_ok]
  obtain ⟨⟨_, _, _⟩, _, loop, run⟩ := body_bind_ok run
  have sourceLoop := parse.Input.check_dependencies_monotonic_loop_src
    (s := { s with stream_memo := memo, dep_todo := emptyTodo })
    packed extra levelArgs levels names nameMap declMap localMap closures legal loop
  rw [sourceLoop, bind_ok]
  exact (body_lift_ok run).1

/-- Replay both dependency walks with the same verdict, memo and returned input as the source. -/
theorem parse.Input.check_dependencies_src {s out : parse.Input} {e : U32} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (packed : ArenaWF s.t.scope.packed) (extra : ArenaWF s.t.scope.extra)
    (levelArgs : ArenaWF s.t.scope.level_args) (levels : ArenaWF s.t.u.levels)
    (names : ArenaWF s.env.names)
    (nameMap : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (declMap : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (localMap : ∀ len, storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash s.views.«local» = .ok len → len ≠ 0#usize →
      ∀ fm, s.views.«local».flat = some fm →
        FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.check_dependencies s e).eval
      (Twin.Body.Kernel.parse.Input.check_dependencies s e).entry q = .ok ((r, out), rest)) :
    s.check_dependencies e = .ok (r, out) := by
  rw [Twin.Body.Kernel.parse.Input.check_dependencies.eq_body] at run
  rw [parse.Input.check_dependencies.eq_def]
  have wf : DepsReads s := ⟨packed, extra, levelArgs, levels, names, nameMap, declMap, localMap, closures⟩
  by_cases recording : s.recording_deps = true
  · rw [ite_eq_left recording]
    replace run := (body_dite_pos recording).symm.trans run
    obtain ⟨hit, memo, run⟩ := body_bind_lift_ok run
    rw [memo, bind_ok]
    by_cases cached : hit = true
    · rw [ite_eq_left cached]
      exact (body_lift_ok ((body_dite_pos cached).symm.trans run)).1
    · rw [ite_eq_right cached]
      exact parse.Input.check_dependencies_monotonic_src packed extra levelArgs levels names
        nameMap declMap localMap closures legal ((body_dite_neg cached).symm.trans run)
  rw [ite_eq_right recording]
  replace run := (body_dite_neg recording).symm.trans run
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
  have after := dependency_mark_reads (wf.congr (t := { s with dependencies := deps }) rfl rfl rfl) mark
  obtain ⟨⟨todo, emptyTodo⟩, take, run⟩ := body_bind_lift_ok run
  rw [take, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  iterate 2
    obtain ⟨_, liftRun, run⟩ := body_bind_lift_ok run
    rw [liftRun, bind_ok]
  obtain ⟨⟨r, afterLoop, todo⟩, mid, loop, run⟩ := body_bind_ok run
  let reads : DepsReads { next with dep_todo := emptyTodo } := after.congr rfl rfl rfl
  rw [parse.Input.check_dependencies_loop_src reads.packed reads.extra reads.levelArgs reads.levels reads.names
    reads.nameMap reads.declMap reads.localMap reads.closures legal loop, bind_ok]
  exact (body_lift_ok run).1

end Leap.Host.Transfer
