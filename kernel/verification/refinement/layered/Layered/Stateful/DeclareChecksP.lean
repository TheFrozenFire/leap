import LeapRefinement.Transfer.Twin.StringSchemaM4
import Layered.Check.Unwind

/-! Replay for the declaration dependency walk in an idle module view. -/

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
      have source := parse.views.Input.get_dependency_idle_src wf.idle wf.unpackedDecls wf.names legal inspect
      rw [source, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ inspect
      replace legal := allReplies_suffix (pre ▸ legal)
      cases res <;> deps_continue wf
    case Nat =>
      obtain ⟨first, afterAction, actionRun, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨_, spellings, actionRun⟩ := bind_lift_ok actionRun
      rw [spellings, bind_ok]
      obtain ⟨res, mid, inspect, actionRun⟩ := bind_body_ok actionRun
      have source := parse.Input.literal_dependencies_idle_src wf.idle wf.empty
        wf.unpackedNames wf.unpackedDecls wf.names legal inspect
      rw [source, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ inspect
      replace legal := allReplies_suffix (pre ▸ legal)
      cases res <;> deps_continue wf
    case Str =>
      obtain ⟨first, afterAction, actionRun, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨⟨res, next⟩, mid, inspect, actionRun⟩ := bind_body_ok actionRun
      have source := parse.Input.string_literal_support_idle_src wf.idle wf.empty wf.terms wf.levels
        wf.names wf.unpackedNames wf.unpackedDecls legal inspect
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
      have source := parse.views.Input.get_dependency_idle_src
        (s := { s with dependencies := deps, dependency_undo := undo })
        wf.idle wf.unpackedDecls wf.names legal inspect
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

end Leap.Host.Transfer
