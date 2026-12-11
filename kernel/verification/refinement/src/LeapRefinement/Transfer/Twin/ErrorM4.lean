module

public import LeapRefinement.Transfer.Twin.ScopeBackend

/-! Source replay for the undefined-universe diagnostic. -/

@[expose] public section

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors

private abbrev SeenLevels := std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global
private abbrev UniverseError := error_ast.Error error.Diagnostic

set_option hygiene false in
local macro "universe_loop_tail " tailRun:ident : tactic => `(tactic| (
  obtain ⟨_, liftRun, secondRun⟩ := bind_lift_ok $tailRun
  change (Aeneas.Std.bind _ _) = ok out
  erw [liftRun, bind_ok]
  obtain ⟨next, liftRun, finalRun⟩ := bind_lift_ok secondRun
  change (Aeneas.Std.bind _ _) = ok out
  erw [liftRun, bind_ok]
  cases next with
  | inr err => exact (MBody.evalWith_lift_ok finalRun).1
  | inl pair =>
    obtain ⟨todo, seen⟩ := pair
    exact (ih () (params, todo, ev, levels, seen) _ _ _ (MBody.evalWith_call_ok finalRun)).2
      names wf legal
))

private theorem undefined_universe_loop_src {params : Slice U32} {todo : alloc.vec.Vec U32}
    {ev : env.Environment} {levels : verified_arena.Arena level_ast.Univ} {seen : SeenLevels}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : UniverseError}
    (names : ArenaWF ev.names) (wf : ArenaWF levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.error.undefined_universe_loop params todo ev levels seen).eval
      (Twin.Body.Kernel.error.undefined_universe_loop params todo ev levels seen).entry q = ok (out, rest)) :
    error.undefined_universe_loop params todo ev levels seen = ok out := by
  rw [Twin.Body.Kernel.error.undefined_universe_loop.eq_body] at run
  let spec (_ : Unit) (p : Slice U32 × alloc.vec.Vec U32 × env.Environment ×
      verified_arena.Arena level_ast.Univ × SeenLevels)
      (q : Cursor pureSignature) (out : UniverseError) (rest : Cursor pureSignature) :=
    (∃ pre, q = pre ++ rest) ∧
      (ArenaWF p.2.2.1.names → ArenaWF p.2.2.2.1 →
        AllReplies (LegalReply pureSessionProgram.closures o) q →
        error.undefined_universe_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = ok out)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (params, todo, ev, levels, seen) q out rest run).2 names wf legal
  intro _ ⟨params, todo, ev, levels, seen⟩ cc ih cursor out tail run
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
  intro names wf legal
  rw [error.undefined_universe_loop.eq_def]
  obtain ⟨⟨pop, todo⟩, popRun, run⟩ := bind_lift_ok run
  rw [popRun, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases pop with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some l =>
    dsimp only
    obtain ⟨⟨inserted, seen⟩, insert, run⟩ := bind_lift_ok run
    rw [insert, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    by_cases new : inserted = true
    · rw [ite_eq_left new]
      replace run := (evalWith_dite_pos new).symm.trans run
      obtain ⟨i, cast, run⟩ := bind_lift_ok run
      rw [cast, bind_ok]
      obtain ⟨node, mid, inspect, run⟩ := bind_body_ok run
      have source : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          level_ast.Univ.Insts.Leap_kernelStoragePageRecord levels i = ok node :=
        arena_index_transfer .Univ wf.base legal inspect
      rw [source, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ inspect
      replace legal := allReplies_suffix (pre ▸ legal)
      cases node
      all_goals dsimp only at run ⊢
      case Zero | Succ _ | Max _ _ | IMax _ _ =>
        obtain ⟨_, liftRun, run⟩ := bind_lift_ok run
        rw [liftRun, bind_ok]
        universe_loop_tail run
      case Param nm =>
        obtain ⟨step, midStep, branch, tailRun⟩ := MBody.evalWith_bind_ok run
        obtain ⟨found, contains, branch⟩ := bind_lift_ok branch
        rw [contains, bind_ok]
        by_cases present : found = true
        · rw [ite_eq_left present]
          replace branch := (evalWith_dite_pos present).symm.trans branch
          obtain ⟨stepEq, rfl⟩ := MBody.evalWith_lift_ok branch
          rw [stepEq, bind_ok]
          universe_loop_tail tailRun
        rw [ite_eq_right present]
        replace branch := (evalWith_dite_neg present).symm.trans branch
        obtain ⟨pool, poolRun, branch⟩ := bind_lift_ok branch
        have poolEq : pool = ev.names := (Result.ok_injective poolRun).symm
        subst pool
        rw [poolRun, bind_ok]
        obtain ⟨i, cast, branch⟩ := bind_lift_ok branch
        rw [cast, bind_ok]
        obtain ⟨text, mid, read, branch⟩ := bind_body_ok branch
        have source : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
            alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord ev.names i = ok text :=
          arena_index_transfer .ArcStr names.base legal read
        rw [source, bind_ok]
        obtain ⟨_, pre⟩ := body_prefix _ _ read
        replace legal := allReplies_suffix (pre ▸ legal)
        obtain ⟨stepEq, rfl⟩ := MBody.evalWith_lift_ok branch
        rw [stepEq, bind_ok]
        universe_loop_tail tailRun
    · rw [ite_eq_right new]
      exact (ih () (params, todo, ev, levels, seen) _ _ _
        (MBody.evalWith_call_ok ((evalWith_dite_neg new).symm.trans run))).2 names wf legal

/-- Find and report the same out-of-scope universe parameter on a legal reply cursor. -/
theorem error.undefined_universe_src {ev : env.Environment}
    {levels : verified_arena.Arena level_ast.Univ} {l : U32} {params : Slice U32}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : error_ast.Error error.Diagnostic}
    (names : ArenaWF ev.names) (wf : ArenaWF levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.error.undefined_universe ev levels l params).eval
      (Twin.Body.Kernel.error.undefined_universe ev levels l params).entry q = ok (out, rest)) :
    error.undefined_universe ev levels l params = ok out := by
  rw [Twin.Body.Kernel.error.undefined_universe.eq_body] at run
  rw [error.undefined_universe.eq_def]
  iterate 2
    obtain ⟨_, liftRun, run⟩ := body_bind_lift_ok run
    rw [liftRun, bind_ok]
  exact undefined_universe_loop_src names wf legal run

end Leap.Host.Transfer
