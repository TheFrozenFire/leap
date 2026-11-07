import Proof.Reader.NameEnvironment

open Aeneas Aeneas.Std Result Proof.Fixpoint
namespace Kernel.Proof.Reader
open Spec
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option synthInstance.maxSize 1048576
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Lean Elab Tactic Meta in
/-- Use coherence of an available reader environment, ignoring declaration-map and checker-state updates. -/
elab "name_assumption" : tactic => do
  let saved ← saveState
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      let ty ← instantiateMVars decl.type
      if ty.getAppFn.isConstOf ``NamesCoherent then
        try
          let ident := mkIdent decl.userName
          evalTactic (← `(tactic| exact NamesCoherent.congr $ident rfl rfl (fun _ => rfl) (fun _ => rfl)))
          return
        catch _ => saved.restore
  throwError "no matching coherent name environment"

macro "name_finish" : tactic => `(tactic| solve | (repeat' (first | name_assumption | trivial | constructor)))

/-- Returning `inductive.check_restored` executions preserve canonical structural names. -/
theorem inductive_check_restored_names_coherent : ∀ {input : parse.Input} {d : env.Decl} {finalResult : ((core.result.Result Unit error_ast.Error) × parse.Input)},
    inductive.check_restored input d = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro input d finalResult h hw
  unfold inductive.check_restored at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | trace_state

/-- Returning `inductive.check_all_restored_loop` executions preserve canonical structural names. -/
theorem inductive_check_all_restored_loop_names_coherent : ∀ {iter : core.slice.iter.Iter env.Decl} {input : parse.Input} {finalResult : ((core.result.Result Unit error_ast.Error) × parse.Input)},
    inductive.check_all_restored_loop iter input = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  partial_induct inductive.check_all_restored_loop
  intro loop ih iter input finalResult h hw
  dsimp! only at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h inductive.check_restored
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_check_restored_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue1, namesValue2⟩
       dsimp only at hf)
    | (guard_cursor_bind h
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       first
       | have hf := ih hr (by name_assumption)
       all_goals rcases result with ⟨namesValue3, namesValue4⟩
       all_goals dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact ih h (by name_assumption)
  | exact inductive_check_restored_names_coherent h (by name_assumption)
  | trace_state

/-- Returning `inductive.check_all_restored` executions preserve canonical structural names. -/
theorem inductive_check_all_restored_names_coherent : ∀ {input : parse.Input} {restored : Slice env.Decl} {finalResult : ((core.result.Result Unit error_ast.Error) × parse.Input)},
    inductive.check_all_restored input restored = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro input restored finalResult h hw
  unfold inductive.check_all_restored at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h inductive.check_all_restored_loop
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_check_all_restored_loop_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue5, namesValue6⟩
       dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact inductive_check_all_restored_loop_names_coherent h (by name_assumption)
  | trace_state

/-- Returning `inductive.check_ctor_types` executions preserve canonical structural names. -/
theorem inductive_check_ctor_types_names_coherent : ∀ {input : parse.Input} {ps : alloc.vec.Vec Std.U32} {ctors : Slice inductive.Ctor} {finalResult : ((core.result.Result Unit error_ast.Error) × parse.Input)},
    inductive.check_ctor_types input ps ctors = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro input ps ctors finalResult h hw
  unfold inductive.check_ctor_types at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | trace_state

/-- Returning `inductive.declare_loop` executions preserve canonical structural names. -/
theorem inductive_declare_loop_names_coherent : ∀ {iter : core.slice.iter.Iter env.Decl} {input : parse.Input} {finalResult : ((core.result.Result Unit error_ast.Error) × parse.Input)},
    inductive.declare_loop iter input = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  partial_induct inductive.declare_loop
  intro loop ih iter input finalResult h hw
  dsimp! only at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h env.Environment.insert
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := environment_insert_names_coherent (by name_assumption) hr
       rcases result with ⟨namesValue7, namesValue8⟩
       dsimp only at hf)
    | (guard_cursor_bind h
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       first
       | have hf := ih hr (by name_assumption)
       all_goals rcases result with ⟨namesValue9, namesValue10⟩
       all_goals dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact ih h (by name_assumption)
  | trace_state

/-- Returning `inductive.declare` executions preserve canonical structural names. -/
theorem inductive_declare_names_coherent : ∀ {input : parse.Input} {decls : Slice env.Decl} {finalResult : ((core.result.Result Unit error_ast.Error) × parse.Input)},
    inductive.declare input decls = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro input decls finalResult h hw
  unfold inductive.declare at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h inductive.declare_loop
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_declare_loop_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue11, namesValue12⟩
       dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact inductive_declare_loop_names_coherent h (by name_assumption)
  | trace_state

/-- Returning `inductive.declare_constructors_loop` executions preserve canonical structural names. -/
theorem inductive_declare_constructors_loop_names_coherent : ∀ {iter : core.slice.iter.Iter inductive.Ctor} {input : parse.Input} {np : Std.Usize} {finalResult : ((core.result.Result Unit error_ast.Error) × parse.Input)},
    inductive.declare_constructors_loop iter input np = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro iter input np
  revert iter input
  partial_induct inductive.declare_constructors_loop
  intro loop ih iter input finalResult h hw
  dsimp! only at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h env.Environment.insert
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := environment_insert_names_coherent (by name_assumption) hr
       rcases result with ⟨namesValue13, namesValue14⟩
       dsimp only at hf)
    | (guard_cursor_call h inductive.declare
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_declare_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue15, namesValue16⟩
       dsimp only at hf)
    | (guard_cursor_bind h
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       first
       | have hf := ih hr (by name_assumption)
       all_goals rcases result with ⟨namesValue17, namesValue18⟩
       all_goals dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact ih h (by name_assumption)
  | exact inductive_declare_names_coherent h (by name_assumption)
  | trace_state

/-- Returning `inductive.declare_constructors` executions preserve canonical structural names. -/
theorem inductive_declare_constructors_names_coherent : ∀ {input : parse.Input} {ctors : Slice inductive.Ctor} {np : Std.Usize} {finalResult : ((core.result.Result Unit error_ast.Error) × parse.Input)},
    inductive.declare_constructors input ctors np = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro input ctors np finalResult h hw
  unfold inductive.declare_constructors at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h inductive.declare
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_declare_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue19, namesValue20⟩
       dsimp only at hf)
    | (guard_cursor_call h inductive.declare_constructors_loop
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_declare_constructors_loop_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue21, namesValue22⟩
       dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact inductive_declare_names_coherent h (by name_assumption)
  | exact inductive_declare_constructors_loop_names_coherent h (by name_assumption)
  | trace_state

/-- Returning `inductive.declare_inductives_loop` executions preserve canonical structural names. -/
theorem inductive_declare_inductives_loop_names_coherent : ∀ {inds : Slice inductive.Ind} {iter : core.slice.iter.Iter inductive.Ind} {input : parse.Input} {recursive : Bool} {names : alloc.vec.Vec Std.U32} {finalResult : ((core.result.Result Unit error_ast.Error) × parse.Input)},
    inductive.declare_inductives_loop inds iter input recursive names = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro inds iter input recursive names
  revert iter input
  partial_induct inductive.declare_inductives_loop
  intro loop ih iter input finalResult h hw
  dsimp! only at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h env.Environment.insert
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := environment_insert_names_coherent (by name_assumption) hr
       rcases result with ⟨namesValue23, namesValue24⟩
       dsimp only at hf)
    | (guard_cursor_call h inductive.declare
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_declare_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue25, namesValue26⟩
       dsimp only at hf)
    | (guard_cursor_bind h
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       first
       | have hf := ih hr (by name_assumption)
       all_goals rcases result with ⟨namesValue27, namesValue28⟩
       all_goals dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact ih h (by name_assumption)
  | exact inductive_declare_names_coherent h (by name_assumption)
  | trace_state

/-- Returning `inductive.declare_inductives` executions preserve canonical structural names. -/
theorem inductive_declare_inductives_names_coherent : ∀ {input : parse.Input} {inds : Slice inductive.Ind} {recursive : Bool} {finalResult : ((core.result.Result Unit error_ast.Error) × parse.Input)},
    inductive.declare_inductives input inds recursive = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro input inds recursive finalResult h hw
  unfold inductive.declare_inductives at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h inductive.declare
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_declare_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue29, namesValue30⟩
       dsimp only at hf)
    | (guard_cursor_call h inductive.declare_inductives_loop
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_declare_inductives_loop_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue31, namesValue32⟩
       dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact inductive_declare_names_coherent h (by name_assumption)
  | exact inductive_declare_inductives_loop_names_coherent h (by name_assumption)
  | trace_state

/-- Returning `inductive.Nested.bind` executions preserve canonical structural names. -/
theorem inductive_Nested_bind_names_coherent : ∀ {self : inductive.Nested} {input : parse.Input} {e : Std.U32} {lambda : Bool} {finalResult : (Std.U32 × parse.Input)},
    inductive.Nested.bind self input e lambda = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro self input e lambda finalResult h hw
  unfold inductive.Nested.bind at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | trace_state

/-- Returning `inductive.Nested.restore_all_loop` executions preserve canonical structural names. -/
theorem inductive_Nested_restore_all_loop_names_coherent : ∀ {recmap : Slice (Std.U32 × Std.U32)} {iter : core.slice.iter.Iter Std.U32} {self : inductive.Nested} {input : parse.Input} {out : alloc.vec.Vec Std.U32} {finalResult : ((core.result.Result (alloc.vec.Vec Std.U32) error_ast.Error) ×
    parse.Input)},
    inductive.Nested.restore_all_loop recmap iter self input out = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro recmap
  apply inductive.Nested.restore_all_loop.fixpoint_induct recmap
    (motive_1 := fun callback => ∀ {iter : core.slice.iter.Iter Std.U32} {self : inductive.Nested} {input : parse.Input} {out : alloc.vec.Vec Std.U32} {finalResult : ((core.result.Result (alloc.vec.Vec Std.U32) error_ast.Error) ×
    parse.Input)},
    callback iter self input out = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env)
    (motive_2 := fun callback => ∀ {self : inductive.Nested} {input : parse.Input} {e : Std.U32} {finalResult : ((core.result.Result Std.U32 error_ast.Error) × parse.Input)},
    callback self input e = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env)
    (motive_3 := fun callback => ∀ {self : inductive.Nested} {input : parse.Input} {es : Slice Std.U32} {finalResult : ((core.result.Result (alloc.vec.Vec Std.U32) error_ast.Error) ×
    parse.Input)},
    callback self input es = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env)
    (motive_4 := fun callback => ∀ {n : inductive.Nested} {input : parse.Input} {e : Std.U32} {f : Std.U32} {args : small_args.Arguments} {n1 : Std.U32} {n2 : Std.U32} {us : expr_ast.universe_args.UniverseArgs} {aux : Std.U32} {nf : Std.U32} {template : Std.U32} {template1 : Std.U32} {s : Slice Std.U32} {s1 : Slice Std.U32} {iter : core.slice.iter.Iter Std.U32} {finalResult : ((core.result.Result Std.U32 error_ast.Error) × parse.Input)},
    callback n input e f args n1 n2 us aux nf template template1 s s1 iter = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env)
  · admissible_ok_imp
  · admissible_ok_imp
  · admissible_ok_imp
  · admissible_ok_imp
  · intro callback1 callback2 ih1 ih2 iter self input out finalResult h hw
    dsimp! only at h
    repeat' (first
      | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
         have step := bind_eq_ok h
         clear h
         obtain ⟨text, hr, h⟩ := step
         have hs := str_of_string_reads hr
         have hs' : StrReadable text := ⟨_,hs⟩)
      | (guard_cursor_bind h
         have step := bind_eq_ok h
         clear h
         obtain ⟨result, hr, h⟩ := step
         first
         | have hf := ih1 hr (by name_assumption)
         | have hf := ih2 hr (by name_assumption)
         all_goals rcases result with ⟨namesValue33, namesValue34⟩
         all_goals dsimp only at hf)
      | dependency_step h)
    all_goals first
    | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
    | (cases Result.ok_injective h; name_finish)
    | exact ih1 h (by name_assumption)
    | exact ih2 h (by name_assumption)
    | trace_state
  · intro callback2 callback3 callback4 ih2 ih3 ih4 self input e finalResult h hw
    dsimp! only at h
    repeat' (first
      | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
         have step := bind_eq_ok h
         clear h
         obtain ⟨text, hr, h⟩ := step
         have hs := str_of_string_reads hr
         have hs' : StrReadable text := ⟨_,hs⟩)
      | (guard_cursor_call h inductive.Nested.bind
         have step := bind_eq_ok h
         clear h
         obtain ⟨result, hr, h⟩ := step
         have hf := inductive_Nested_bind_names_coherent hr (by name_assumption)
         rcases result with ⟨namesValue35, namesValue36⟩
         dsimp only at hf)
      | (guard_cursor_bind h
         have step := bind_eq_ok h
         clear h
         obtain ⟨result, hr, h⟩ := step
         first
         | have hf := ih2 hr (by name_assumption)
         | have hf := ih3 hr (by name_assumption)
         | have hf := ih4 hr (by name_assumption)
         all_goals rcases result with ⟨namesValue37, namesValue38⟩
         all_goals dsimp only at hf)
      | dependency_step h)
    all_goals first
    | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
    | (cases Result.ok_injective h; name_finish)
    | exact ih2 h (by name_assumption)
    | exact ih3 h (by name_assumption)
    | exact ih4 h (by name_assumption)
    | exact inductive_Nested_bind_names_coherent h (by name_assumption)
    | trace_state
  · intro callback1 ih1 self input es finalResult h hw
    dsimp! only at h
    repeat' (first
      | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
         have step := bind_eq_ok h
         clear h
         obtain ⟨text, hr, h⟩ := step
         have hs := str_of_string_reads hr
         have hs' : StrReadable text := ⟨_,hs⟩)
      | (guard_cursor_bind h
         have step := bind_eq_ok h
         clear h
         obtain ⟨result, hr, h⟩ := step
         first
         | have hf := ih1 hr (by name_assumption)
         all_goals rcases result with ⟨namesValue39, namesValue40⟩
         all_goals dsimp only at hf)
      | dependency_step h)
    all_goals first
    | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
    | (cases Result.ok_injective h; name_finish)
    | exact ih1 h (by name_assumption)
    | trace_state
  · intro callback2 callback3 callback4 ih2 ih3 ih4 n input e f args n1 n2 us aux nf template template1 s s1 iter finalResult h hw
    dsimp! only at h
    repeat' (first
      | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
         have step := bind_eq_ok h
         clear h
         obtain ⟨text, hr, h⟩ := step
         have hs := str_of_string_reads hr
         have hs' : StrReadable text := ⟨_,hs⟩)
      | (guard_cursor_bind h
         have step := bind_eq_ok h
         clear h
         obtain ⟨result, hr, h⟩ := step
         first
         | have hf := ih2 hr (by name_assumption)
         | have hf := ih3 hr (by name_assumption)
         | have hf := ih4 hr (by name_assumption)
         all_goals rcases result with ⟨namesValue41, namesValue42⟩
         all_goals dsimp only at hf)
      | dependency_step h)
    all_goals first
    | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
    | (cases Result.ok_injective h; name_finish)
    | exact ih2 h (by name_assumption)
    | exact ih3 h (by name_assumption)
    | exact ih4 h (by name_assumption)
    | trace_state

/-- Returning `inductive.Nested.restore_all` executions preserve canonical structural names. -/
theorem inductive_Nested_restore_all_names_coherent : ∀ {self : inductive.Nested} {input : parse.Input} {es : Slice Std.U32} {recmap : Slice (Std.U32 × Std.U32)} {finalResult : ((core.result.Result (alloc.vec.Vec Std.U32) error_ast.Error) ×
    parse.Input)},
    inductive.Nested.restore_all self input es recmap = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro self input es recmap
  revert self input es
  apply inductive.Nested.restore_all.fixpoint_induct recmap
    (motive_1 := fun callback => ∀ {iter : core.slice.iter.Iter Std.U32} {self : inductive.Nested} {input : parse.Input} {out : alloc.vec.Vec Std.U32} {finalResult : ((core.result.Result (alloc.vec.Vec Std.U32) error_ast.Error) ×
    parse.Input)},
    callback iter self input out = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env)
    (motive_2 := fun callback => ∀ {self : inductive.Nested} {input : parse.Input} {e : Std.U32} {finalResult : ((core.result.Result Std.U32 error_ast.Error) × parse.Input)},
    callback self input e = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env)
    (motive_3 := fun callback => ∀ {self : inductive.Nested} {input : parse.Input} {es : Slice Std.U32} {finalResult : ((core.result.Result (alloc.vec.Vec Std.U32) error_ast.Error) ×
    parse.Input)},
    callback self input es = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env)
    (motive_4 := fun callback => ∀ {n : inductive.Nested} {input : parse.Input} {e : Std.U32} {f : Std.U32} {args : small_args.Arguments} {n1 : Std.U32} {n2 : Std.U32} {us : expr_ast.universe_args.UniverseArgs} {aux : Std.U32} {nf : Std.U32} {template : Std.U32} {template1 : Std.U32} {s : Slice Std.U32} {s1 : Slice Std.U32} {iter : core.slice.iter.Iter Std.U32} {finalResult : ((core.result.Result Std.U32 error_ast.Error) × parse.Input)},
    callback n input e f args n1 n2 us aux nf template template1 s s1 iter = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env)
  · admissible_ok_imp
  · admissible_ok_imp
  · admissible_ok_imp
  · admissible_ok_imp
  · intro callback1 callback2 ih1 ih2 iter self input out finalResult h hw
    dsimp! only at h
    repeat' (first
      | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
         have step := bind_eq_ok h
         clear h
         obtain ⟨text, hr, h⟩ := step
         have hs := str_of_string_reads hr
         have hs' : StrReadable text := ⟨_,hs⟩)
      | (guard_cursor_bind h
         have step := bind_eq_ok h
         clear h
         obtain ⟨result, hr, h⟩ := step
         first
         | have hf := ih1 hr (by name_assumption)
         | have hf := ih2 hr (by name_assumption)
         all_goals rcases result with ⟨namesValue43, namesValue44⟩
         all_goals dsimp only at hf)
      | dependency_step h)
    all_goals first
    | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
    | (cases Result.ok_injective h; name_finish)
    | exact ih1 h (by name_assumption)
    | exact ih2 h (by name_assumption)
    | trace_state
  · intro callback2 callback3 callback4 ih2 ih3 ih4 self input e finalResult h hw
    dsimp! only at h
    repeat' (first
      | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
         have step := bind_eq_ok h
         clear h
         obtain ⟨text, hr, h⟩ := step
         have hs := str_of_string_reads hr
         have hs' : StrReadable text := ⟨_,hs⟩)
      | (guard_cursor_call h inductive.Nested.bind
         have step := bind_eq_ok h
         clear h
         obtain ⟨result, hr, h⟩ := step
         have hf := inductive_Nested_bind_names_coherent hr (by name_assumption)
         rcases result with ⟨namesValue45, namesValue46⟩
         dsimp only at hf)
      | (guard_cursor_bind h
         have step := bind_eq_ok h
         clear h
         obtain ⟨result, hr, h⟩ := step
         first
         | have hf := ih2 hr (by name_assumption)
         | have hf := ih3 hr (by name_assumption)
         | have hf := ih4 hr (by name_assumption)
         all_goals rcases result with ⟨namesValue47, namesValue48⟩
         all_goals dsimp only at hf)
      | dependency_step h)
    all_goals first
    | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
    | (cases Result.ok_injective h; name_finish)
    | exact ih2 h (by name_assumption)
    | exact ih3 h (by name_assumption)
    | exact ih4 h (by name_assumption)
    | exact inductive_Nested_bind_names_coherent h (by name_assumption)
    | trace_state
  · intro callback1 ih1 self input es finalResult h hw
    dsimp! only at h
    repeat' (first
      | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
         have step := bind_eq_ok h
         clear h
         obtain ⟨text, hr, h⟩ := step
         have hs := str_of_string_reads hr
         have hs' : StrReadable text := ⟨_,hs⟩)
      | (guard_cursor_bind h
         have step := bind_eq_ok h
         clear h
         obtain ⟨result, hr, h⟩ := step
         first
         | have hf := ih1 hr (by name_assumption)
         all_goals rcases result with ⟨namesValue49, namesValue50⟩
         all_goals dsimp only at hf)
      | dependency_step h)
    all_goals first
    | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
    | (cases Result.ok_injective h; name_finish)
    | exact ih1 h (by name_assumption)
    | trace_state
  · intro callback2 callback3 callback4 ih2 ih3 ih4 n input e f args n1 n2 us aux nf template template1 s s1 iter finalResult h hw
    dsimp! only at h
    repeat' (first
      | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
         have step := bind_eq_ok h
         clear h
         obtain ⟨text, hr, h⟩ := step
         have hs := str_of_string_reads hr
         have hs' : StrReadable text := ⟨_,hs⟩)
      | (guard_cursor_bind h
         have step := bind_eq_ok h
         clear h
         obtain ⟨result, hr, h⟩ := step
         first
         | have hf := ih2 hr (by name_assumption)
         | have hf := ih3 hr (by name_assumption)
         | have hf := ih4 hr (by name_assumption)
         all_goals rcases result with ⟨namesValue51, namesValue52⟩
         all_goals dsimp only at hf)
      | dependency_step h)
    all_goals first
    | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
    | (cases Result.ok_injective h; name_finish)
    | exact ih2 h (by name_assumption)
    | exact ih3 h (by name_assumption)
    | exact ih4 h (by name_assumption)
    | trace_state

/-- Returning `inductive.Nested.restore_loop` executions preserve canonical structural names. -/
theorem inductive_Nested_restore_loop_names_coherent : ∀ {recmap : Slice (Std.U32 × Std.U32)} {n : inductive.Nested} {input : parse.Input} {e : Std.U32} {f : Std.U32} {args : small_args.Arguments} {n1 : Std.U32} {n2 : Std.U32} {us : expr_ast.universe_args.UniverseArgs} {aux : Std.U32} {nf : Std.U32} {template : Std.U32} {template1 : Std.U32} {s : Slice Std.U32} {s1 : Slice Std.U32} {iter : core.slice.iter.Iter Std.U32} {finalResult : ((core.result.Result Std.U32 error_ast.Error) × parse.Input)},
    inductive.Nested.restore_loop recmap n input e f args n1 n2 us aux nf template template1 s s1 iter = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro recmap
  apply inductive.Nested.restore_loop.fixpoint_induct recmap
    (motive_1 := fun callback => ∀ {iter : core.slice.iter.Iter Std.U32} {self : inductive.Nested} {input : parse.Input} {out : alloc.vec.Vec Std.U32} {finalResult : ((core.result.Result (alloc.vec.Vec Std.U32) error_ast.Error) ×
    parse.Input)},
    callback iter self input out = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env)
    (motive_2 := fun callback => ∀ {self : inductive.Nested} {input : parse.Input} {e : Std.U32} {finalResult : ((core.result.Result Std.U32 error_ast.Error) × parse.Input)},
    callback self input e = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env)
    (motive_3 := fun callback => ∀ {self : inductive.Nested} {input : parse.Input} {es : Slice Std.U32} {finalResult : ((core.result.Result (alloc.vec.Vec Std.U32) error_ast.Error) ×
    parse.Input)},
    callback self input es = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env)
    (motive_4 := fun callback => ∀ {n : inductive.Nested} {input : parse.Input} {e : Std.U32} {f : Std.U32} {args : small_args.Arguments} {n1 : Std.U32} {n2 : Std.U32} {us : expr_ast.universe_args.UniverseArgs} {aux : Std.U32} {nf : Std.U32} {template : Std.U32} {template1 : Std.U32} {s : Slice Std.U32} {s1 : Slice Std.U32} {iter : core.slice.iter.Iter Std.U32} {finalResult : ((core.result.Result Std.U32 error_ast.Error) × parse.Input)},
    callback n input e f args n1 n2 us aux nf template template1 s s1 iter = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env)
  · admissible_ok_imp
  · admissible_ok_imp
  · admissible_ok_imp
  · admissible_ok_imp
  · intro callback1 callback2 ih1 ih2 iter self input out finalResult h hw
    dsimp! only at h
    repeat' (first
      | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
         have step := bind_eq_ok h
         clear h
         obtain ⟨text, hr, h⟩ := step
         have hs := str_of_string_reads hr
         have hs' : StrReadable text := ⟨_,hs⟩)
      | (guard_cursor_bind h
         have step := bind_eq_ok h
         clear h
         obtain ⟨result, hr, h⟩ := step
         first
         | have hf := ih1 hr (by name_assumption)
         | have hf := ih2 hr (by name_assumption)
         all_goals rcases result with ⟨namesValue53, namesValue54⟩
         all_goals dsimp only at hf)
      | dependency_step h)
    all_goals first
    | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
    | (cases Result.ok_injective h; name_finish)
    | exact ih1 h (by name_assumption)
    | exact ih2 h (by name_assumption)
    | trace_state
  · intro callback2 callback3 callback4 ih2 ih3 ih4 self input e finalResult h hw
    dsimp! only at h
    repeat' (first
      | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
         have step := bind_eq_ok h
         clear h
         obtain ⟨text, hr, h⟩ := step
         have hs := str_of_string_reads hr
         have hs' : StrReadable text := ⟨_,hs⟩)
      | (guard_cursor_call h inductive.Nested.bind
         have step := bind_eq_ok h
         clear h
         obtain ⟨result, hr, h⟩ := step
         have hf := inductive_Nested_bind_names_coherent hr (by name_assumption)
         rcases result with ⟨namesValue55, namesValue56⟩
         dsimp only at hf)
      | (guard_cursor_bind h
         have step := bind_eq_ok h
         clear h
         obtain ⟨result, hr, h⟩ := step
         first
         | have hf := ih2 hr (by name_assumption)
         | have hf := ih3 hr (by name_assumption)
         | have hf := ih4 hr (by name_assumption)
         all_goals rcases result with ⟨namesValue57, namesValue58⟩
         all_goals dsimp only at hf)
      | dependency_step h)
    all_goals first
    | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
    | (cases Result.ok_injective h; name_finish)
    | exact ih2 h (by name_assumption)
    | exact ih3 h (by name_assumption)
    | exact ih4 h (by name_assumption)
    | exact inductive_Nested_bind_names_coherent h (by name_assumption)
    | trace_state
  · intro callback1 ih1 self input es finalResult h hw
    dsimp! only at h
    repeat' (first
      | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
         have step := bind_eq_ok h
         clear h
         obtain ⟨text, hr, h⟩ := step
         have hs := str_of_string_reads hr
         have hs' : StrReadable text := ⟨_,hs⟩)
      | (guard_cursor_bind h
         have step := bind_eq_ok h
         clear h
         obtain ⟨result, hr, h⟩ := step
         first
         | have hf := ih1 hr (by name_assumption)
         all_goals rcases result with ⟨namesValue59, namesValue60⟩
         all_goals dsimp only at hf)
      | dependency_step h)
    all_goals first
    | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
    | (cases Result.ok_injective h; name_finish)
    | exact ih1 h (by name_assumption)
    | trace_state
  · intro callback2 callback3 callback4 ih2 ih3 ih4 n input e f args n1 n2 us aux nf template template1 s s1 iter finalResult h hw
    dsimp! only at h
    repeat' (first
      | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
         have step := bind_eq_ok h
         clear h
         obtain ⟨text, hr, h⟩ := step
         have hs := str_of_string_reads hr
         have hs' : StrReadable text := ⟨_,hs⟩)
      | (guard_cursor_bind h
         have step := bind_eq_ok h
         clear h
         obtain ⟨result, hr, h⟩ := step
         first
         | have hf := ih2 hr (by name_assumption)
         | have hf := ih3 hr (by name_assumption)
         | have hf := ih4 hr (by name_assumption)
         all_goals rcases result with ⟨namesValue61, namesValue62⟩
         all_goals dsimp only at hf)
      | dependency_step h)
    all_goals first
    | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
    | (cases Result.ok_injective h; name_finish)
    | exact ih2 h (by name_assumption)
    | exact ih3 h (by name_assumption)
    | exact ih4 h (by name_assumption)
    | trace_state

/-- Returning `inductive.Nested.restore` executions preserve canonical structural names. -/
theorem inductive_Nested_restore_names_coherent : ∀ {self : inductive.Nested} {input : parse.Input} {e : Std.U32} {recmap : Slice (Std.U32 × Std.U32)} {finalResult : ((core.result.Result Std.U32 error_ast.Error) × parse.Input)},
    inductive.Nested.restore self input e recmap = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro self input e recmap
  revert self input e
  apply inductive.Nested.restore.fixpoint_induct recmap
    (motive_1 := fun callback => ∀ {iter : core.slice.iter.Iter Std.U32} {self : inductive.Nested} {input : parse.Input} {out : alloc.vec.Vec Std.U32} {finalResult : ((core.result.Result (alloc.vec.Vec Std.U32) error_ast.Error) ×
    parse.Input)},
    callback iter self input out = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env)
    (motive_2 := fun callback => ∀ {self : inductive.Nested} {input : parse.Input} {e : Std.U32} {finalResult : ((core.result.Result Std.U32 error_ast.Error) × parse.Input)},
    callback self input e = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env)
    (motive_3 := fun callback => ∀ {self : inductive.Nested} {input : parse.Input} {es : Slice Std.U32} {finalResult : ((core.result.Result (alloc.vec.Vec Std.U32) error_ast.Error) ×
    parse.Input)},
    callback self input es = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env)
    (motive_4 := fun callback => ∀ {n : inductive.Nested} {input : parse.Input} {e : Std.U32} {f : Std.U32} {args : small_args.Arguments} {n1 : Std.U32} {n2 : Std.U32} {us : expr_ast.universe_args.UniverseArgs} {aux : Std.U32} {nf : Std.U32} {template : Std.U32} {template1 : Std.U32} {s : Slice Std.U32} {s1 : Slice Std.U32} {iter : core.slice.iter.Iter Std.U32} {finalResult : ((core.result.Result Std.U32 error_ast.Error) × parse.Input)},
    callback n input e f args n1 n2 us aux nf template template1 s s1 iter = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env)
  · admissible_ok_imp
  · admissible_ok_imp
  · admissible_ok_imp
  · admissible_ok_imp
  · intro callback1 callback2 ih1 ih2 iter self input out finalResult h hw
    dsimp! only at h
    repeat' (first
      | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
         have step := bind_eq_ok h
         clear h
         obtain ⟨text, hr, h⟩ := step
         have hs := str_of_string_reads hr
         have hs' : StrReadable text := ⟨_,hs⟩)
      | (guard_cursor_bind h
         have step := bind_eq_ok h
         clear h
         obtain ⟨result, hr, h⟩ := step
         first
         | have hf := ih1 hr (by name_assumption)
         | have hf := ih2 hr (by name_assumption)
         all_goals rcases result with ⟨namesValue63, namesValue64⟩
         all_goals dsimp only at hf)
      | dependency_step h)
    all_goals first
    | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
    | (cases Result.ok_injective h; name_finish)
    | exact ih1 h (by name_assumption)
    | exact ih2 h (by name_assumption)
    | trace_state
  · intro callback2 callback3 callback4 ih2 ih3 ih4 self input e finalResult h hw
    dsimp! only at h
    repeat' (first
      | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
         have step := bind_eq_ok h
         clear h
         obtain ⟨text, hr, h⟩ := step
         have hs := str_of_string_reads hr
         have hs' : StrReadable text := ⟨_,hs⟩)
      | (guard_cursor_call h inductive.Nested.bind
         have step := bind_eq_ok h
         clear h
         obtain ⟨result, hr, h⟩ := step
         have hf := inductive_Nested_bind_names_coherent hr (by name_assumption)
         rcases result with ⟨namesValue65, namesValue66⟩
         dsimp only at hf)
      | (guard_cursor_bind h
         have step := bind_eq_ok h
         clear h
         obtain ⟨result, hr, h⟩ := step
         first
         | have hf := ih2 hr (by name_assumption)
         | have hf := ih3 hr (by name_assumption)
         | have hf := ih4 hr (by name_assumption)
         all_goals rcases result with ⟨namesValue67, namesValue68⟩
         all_goals dsimp only at hf)
      | dependency_step h)
    all_goals first
    | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
    | (cases Result.ok_injective h; name_finish)
    | exact ih2 h (by name_assumption)
    | exact ih3 h (by name_assumption)
    | exact ih4 h (by name_assumption)
    | exact inductive_Nested_bind_names_coherent h (by name_assumption)
    | trace_state
  · intro callback1 ih1 self input es finalResult h hw
    dsimp! only at h
    repeat' (first
      | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
         have step := bind_eq_ok h
         clear h
         obtain ⟨text, hr, h⟩ := step
         have hs := str_of_string_reads hr
         have hs' : StrReadable text := ⟨_,hs⟩)
      | (guard_cursor_bind h
         have step := bind_eq_ok h
         clear h
         obtain ⟨result, hr, h⟩ := step
         first
         | have hf := ih1 hr (by name_assumption)
         all_goals rcases result with ⟨namesValue69, namesValue70⟩
         all_goals dsimp only at hf)
      | dependency_step h)
    all_goals first
    | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
    | (cases Result.ok_injective h; name_finish)
    | exact ih1 h (by name_assumption)
    | trace_state
  · intro callback2 callback3 callback4 ih2 ih3 ih4 n input e f args n1 n2 us aux nf template template1 s s1 iter finalResult h hw
    dsimp! only at h
    repeat' (first
      | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
         have step := bind_eq_ok h
         clear h
         obtain ⟨text, hr, h⟩ := step
         have hs := str_of_string_reads hr
         have hs' : StrReadable text := ⟨_,hs⟩)
      | (guard_cursor_bind h
         have step := bind_eq_ok h
         clear h
         obtain ⟨result, hr, h⟩ := step
         first
         | have hf := ih2 hr (by name_assumption)
         | have hf := ih3 hr (by name_assumption)
         | have hf := ih4 hr (by name_assumption)
         all_goals rcases result with ⟨namesValue71, namesValue72⟩
         all_goals dsimp only at hf)
      | dependency_step h)
    all_goals first
    | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
    | (cases Result.ok_injective h; name_finish)
    | exact ih2 h (by name_assumption)
    | exact ih3 h (by name_assumption)
    | exact ih4 h (by name_assumption)
    | trace_state

/-- Returning `inductive.Nested.restore_binders_loop` executions preserve canonical structural names. -/
theorem inductive_Nested_restore_binders_loop_names_coherent : ∀ {recmap : Slice (Std.U32 × Std.U32)} {iter : core.slice.iter.Iter Std.U32} {n : inductive.Nested} {i : parse.Input} {e : Std.U32} {lambda : Bool} {finalResult : ((core.result.Result Std.U32 error_ast.Error) × parse.Input)},
    inductive.Nested.restore_binders_loop recmap iter n i e lambda = ok finalResult → NamesCoherent i.env → NamesCoherent ((finalResult).2).env := by
  intro recmap iter n i e lambda
  revert iter i e
  partial_induct inductive.Nested.restore_binders_loop
  intro loop ih iter i e finalResult h hw
  dsimp! only at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h inductive.Nested.bind
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_bind_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue73, namesValue74⟩
       dsimp only at hf)
    | (guard_cursor_call h inductive.Nested.restore
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_restore_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue75, namesValue76⟩
       dsimp only at hf)
    | (guard_cursor_bind h
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       first
       | have hf := ih hr (by name_assumption)
       all_goals rcases result with ⟨namesValue77, namesValue78⟩
       all_goals dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact ih h (by name_assumption)
  | exact inductive_Nested_bind_names_coherent h (by name_assumption)
  | exact inductive_Nested_restore_names_coherent h (by name_assumption)
  | trace_state

/-- Returning `inductive.Nested.restore_binders` executions preserve canonical structural names. -/
theorem inductive_Nested_restore_binders_names_coherent : ∀ {self : inductive.Nested} {input : parse.Input} {e : Std.U32} {recmap : Slice (Std.U32 × Std.U32)} {finalResult : ((core.result.Result Std.U32 error_ast.Error) × parse.Input)},
    inductive.Nested.restore_binders self input e recmap = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro self input e recmap finalResult h hw
  unfold inductive.Nested.restore_binders at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h inductive.Nested.restore
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_restore_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue79, namesValue80⟩
       dsimp only at hf)
    | (guard_cursor_call h inductive.Nested.restore_binders_loop
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_restore_binders_loop_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue81, namesValue82⟩
       dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact inductive_Nested_restore_names_coherent h (by name_assumption)
  | exact inductive_Nested_restore_binders_loop_names_coherent h (by name_assumption)
  | trace_state

/-- Returning `inductive.Nested.restore_recursor_loop` executions preserve canonical structural names. -/
theorem inductive_Nested_restore_recursor_loop_names_coherent : ∀ {recmap : Slice (Std.U32 × Std.U32)} {iter : alloc.vec.into_iter.IntoIter env.Rule} {self : inductive.Nested} {input : parse.Input} {newrules : alloc.vec.Vec env.Rule} {finalResult : (_root_.Sum (inductive.Nested × parse.Input × (alloc.vec.Vec
    env.Rule)) ((core.result.Result env.Decl error_ast.Error) × parse.Input))},
    inductive.Nested.restore_recursor_loop recmap iter self input newrules = ok finalResult → NamesCoherent input.env → (match finalResult with | .inl left => NamesCoherent (((left).2).1).env | .inr right => NamesCoherent ((right).2).env) := by
  intro recmap iter self
  revert iter
  partial_induct inductive.Nested.restore_recursor_loop
  intro loop ih iter input newrules finalResult h hw
  dsimp! only at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h inductive.Nested.restore
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_restore_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue83, namesValue84⟩
       dsimp only at hf)
    | (guard_cursor_call h inductive.Nested.restore_binders
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_restore_binders_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue85, namesValue86⟩
       dsimp only at hf)
    | (guard_cursor_bind h
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       first
       | have hf := ih hr (by name_assumption)
       all_goals rcases result with (⟨namesValue87, ⟨namesValue88, namesValue89⟩⟩ | ⟨namesValue90, namesValue91⟩)
       all_goals dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact ih h (by name_assumption)
  | exact inductive_Nested_restore_names_coherent h (by name_assumption)
  | exact inductive_Nested_restore_binders_names_coherent h (by name_assumption)
  | trace_state

/-- Returning `inductive.Nested.restore_recursor` executions preserve canonical structural names. -/
theorem inductive_Nested_restore_recursor_names_coherent : ∀ {self : inductive.Nested} {input : parse.Input} {d : env.Decl} {recmap : Slice (Std.U32 × Std.U32)} {finalResult : ((core.result.Result env.Decl error_ast.Error) × parse.Input)},
    inductive.Nested.restore_recursor self input d recmap = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro self input d recmap finalResult h hw
  unfold inductive.Nested.restore_recursor at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h inductive.Nested.restore
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_restore_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue92, namesValue93⟩
       dsimp only at hf)
    | (guard_cursor_call h inductive.Nested.restore_binders
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_restore_binders_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue94, namesValue95⟩
       dsimp only at hf)
    | (guard_cursor_call h inductive.Nested.restore_recursor_loop
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_restore_recursor_loop_names_coherent hr (by name_assumption)
       rcases result with (⟨namesValue96, ⟨namesValue97, namesValue98⟩⟩ | ⟨namesValue99, namesValue100⟩)
       dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact inductive_Nested_restore_names_coherent h (by name_assumption)
  | exact inductive_Nested_restore_binders_names_coherent h (by name_assumption)
  | exact inductive_Nested_restore_recursor_loop_names_coherent h (by name_assumption)
  | trace_state

/-- Returning `inductive.Nested.restore_recursors_loop` executions preserve canonical structural names. -/
theorem inductive_Nested_restore_recursors_loop_names_coherent : ∀ {recmap : Slice (Std.U32 × Std.U32)} {iter : alloc.vec.into_iter.IntoIter env.Decl} {self : inductive.Nested} {input : parse.Input} {restored : alloc.vec.Vec env.Decl} {finalResult : ((core.result.Result (alloc.vec.Vec env.Decl) error_ast.Error) ×
    parse.Input)},
    inductive.Nested.restore_recursors_loop recmap iter self input restored = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro recmap iter self
  revert iter
  partial_induct inductive.Nested.restore_recursors_loop
  intro loop ih iter input restored finalResult h hw
  dsimp! only at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h inductive.Nested.restore
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_restore_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue101, namesValue102⟩
       dsimp only at hf)
    | (guard_cursor_call h inductive.Nested.restore_recursor
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_restore_recursor_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue103, namesValue104⟩
       dsimp only at hf)
    | (guard_cursor_bind h
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       first
       | have hf := ih hr (by name_assumption)
       all_goals rcases result with ⟨namesValue105, namesValue106⟩
       all_goals dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact ih h (by name_assumption)
  | exact inductive_Nested_restore_names_coherent h (by name_assumption)
  | exact inductive_Nested_restore_recursor_names_coherent h (by name_assumption)
  | trace_state

/-- Returning `inductive.Nested.restore_recursors` executions preserve canonical structural names. -/
theorem inductive_Nested_restore_recursors_names_coherent : ∀ {self : inductive.Nested} {input : parse.Input} {generated : alloc.vec.Vec env.Decl} {recmap : Slice (Std.U32 × Std.U32)} {finalResult : ((core.result.Result (alloc.vec.Vec env.Decl) error_ast.Error) ×
    parse.Input)},
    inductive.Nested.restore_recursors self input generated recmap = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro self input generated recmap finalResult h hw
  unfold inductive.Nested.restore_recursors at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h inductive.Nested.restore
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_restore_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue107, namesValue108⟩
       dsimp only at hf)
    | (guard_cursor_call h inductive.Nested.restore_recursor
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_restore_recursor_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue109, namesValue110⟩
       dsimp only at hf)
    | (guard_cursor_call h inductive.Nested.restore_recursors_loop
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_restore_recursors_loop_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue111, namesValue112⟩
       dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact inductive_Nested_restore_names_coherent h (by name_assumption)
  | exact inductive_Nested_restore_recursor_names_coherent h (by name_assumption)
  | exact inductive_Nested_restore_recursors_loop_names_coherent h (by name_assumption)
  | trace_state

/-- Returning `inductive.Nested.recursor_names_loop` executions preserve canonical structural names. -/
theorem inductive_Nested_recursor_names_loop_names_coherent : ∀ {inds : Slice inductive.Ind} {iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter
  inductive.Ind)} {input : parse.Input} {auxrecnames : alloc.vec.Vec Std.U32} {recmap : alloc.vec.Vec (Std.U32 × Std.U32)} {finalResult : ((core.result.Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    (Std.U32 × Std.U32))) error_ast.Error) × parse.Input)},
    inductive.Nested.recursor_names_loop inds iter input auxrecnames recmap = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro inds
  partial_induct inductive.Nested.recursor_names_loop
  intro loop ih iter input auxrecnames recmap finalResult h hw
  dsimp! only at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h env.Environment.str_name
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := str_name_names_coherent (h := hr) (by name_assumption) (by first | assumption | exact (literal_readable _).choose_spec)
       rcases result with ⟨namesValue113, namesValue114⟩
       dsimp only at hf)
    | (guard_cursor_bind h
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       first
       | have hf := ih hr (by name_assumption)
       all_goals rcases result with ⟨namesValue115, namesValue116⟩
       all_goals dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact ih h (by name_assumption)
  | trace_state

/-- Returning `inductive.Nested.recursor_names` executions preserve canonical structural names. -/
theorem inductive_Nested_recursor_names_names_coherent : ∀ {self : inductive.Nested} {input : parse.Input} {inds : Slice inductive.Ind} {recnames : Slice Std.U32} {finalResult : ((core.result.Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    (Std.U32 × Std.U32))) error_ast.Error) × parse.Input)},
    inductive.Nested.recursor_names self input inds recnames = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro self input inds recnames finalResult h hw
  unfold inductive.Nested.recursor_names at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h inductive.Nested.recursor_names_loop
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_recursor_names_loop_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue117, namesValue118⟩
       dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact inductive_Nested_recursor_names_loop_names_coherent h (by name_assumption)
  | trace_state

/-- Returning `inductive.Nested.instantiate_params_loop` executions preserve canonical structural names. -/
theorem inductive_Nested_instantiate_params_loop_names_coherent : ∀ {iter : core.slice.iter.Iter Std.U32} {input : parse.Input} {e : Std.U32} {finalResult : ((core.result.Result Std.U32 error_ast.Error) × parse.Input)},
    inductive.Nested.instantiate_params_loop iter input e = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  partial_induct inductive.Nested.instantiate_params_loop
  intro loop ih iter input e finalResult h hw
  dsimp! only at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_bind h
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       first
       | have hf := ih hr (by name_assumption)
       all_goals rcases result with ⟨namesValue119, namesValue120⟩
       all_goals dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact ih h (by name_assumption)
  | trace_state

/-- Returning `inductive.Nested.instantiate_params` executions preserve canonical structural names. -/
theorem inductive_Nested_instantiate_params_names_coherent : ∀ {self : inductive.Nested} {input : parse.Input} {e : Std.U32} {params : Slice Std.U32} {finalResult : ((core.result.Result Std.U32 error_ast.Error) × parse.Input)},
    inductive.Nested.instantiate_params self input e params = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro self input e params finalResult h hw
  unfold inductive.Nested.instantiate_params at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h inductive.Nested.instantiate_params_loop
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_instantiate_params_loop_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue121, namesValue122⟩
       dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact inductive_Nested_instantiate_params_loop_names_coherent h (by name_assumption)
  | trace_state

/-- Returning `inductive.Nested.add_auxiliary_ctor` executions preserve canonical structural names. -/
theorem inductive_Nested_add_auxiliary_ctor_names_coherent : ∀ {self : inductive.Nested} {input : parse.Input} {j : Std.U32} {aux : Std.U32} {idx : Std.Usize} {cn : Std.U32} {us : Slice Std.U32} {params : Slice Std.U32} {finalResult : ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested ×
    parse.Input)},
    inductive.Nested.add_auxiliary_ctor self input j aux idx cn us params = ok finalResult → NamesCoherent input.env → NamesCoherent (((finalResult).2).2).env := by
  intro self input j aux idx cn us params finalResult h hw
  unfold inductive.Nested.add_auxiliary_ctor at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h env.Environment.replace_prefix
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := replace_prefix_names_coherent _ _ _ _ _ _ hr (by name_assumption)
       rcases result with ⟨namesValue123, namesValue124⟩
       dsimp only at hf)
    | (guard_cursor_call h inductive.Nested.bind
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_bind_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue125, namesValue126⟩
       dsimp only at hf)
    | (guard_cursor_call h inductive.Nested.instantiate_params
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_instantiate_params_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue127, namesValue128⟩
       dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact inductive_Nested_bind_names_coherent h (by name_assumption)
  | exact inductive_Nested_instantiate_params_names_coherent h (by name_assumption)
  | trace_state

/-- Returning `inductive.Nested.auxiliary_name_loop` executions preserve canonical structural names. -/
theorem inductive_Nested_auxiliary_name_loop_names_coherent : ∀ {self : inductive.Nested} {input : parse.Input} {j : Std.U32} {finalResult : (Std.U32 × inductive.Nested × parse.Input)},
    inductive.Nested.auxiliary_name_loop self input j = ok finalResult → NamesCoherent input.env → NamesCoherent (((finalResult).2).2).env := by
  intro self input j
  revert self input
  partial_induct inductive.Nested.auxiliary_name_loop
  intro loop ih self input finalResult h hw
  dsimp! only at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h env.Environment.name
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := name_names_coherent (h := hr) (by name_assumption) (by first | assumption | exact literal_readable _)
       rcases result with ⟨namesValue129, namesValue130⟩
       dsimp only at hf)
    | (guard_cursor_call h env.Environment.replace_prefix
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := replace_prefix_names_coherent _ _ _ _ _ _ hr (by name_assumption)
       rcases result with ⟨namesValue131, namesValue132⟩
       dsimp only at hf)
    | (guard_cursor_call h env.Environment.append_after
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := append_after_names_coherent (h := hr) (by name_assumption) (by first | assumption | exact literal_readable _)
       rcases result with ⟨namesValue133, namesValue134⟩
       dsimp only at hf)
    | (guard_cursor_bind h
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       first
       | have hf := ih hr (by name_assumption)
       all_goals rcases result with ⟨namesValue135, ⟨namesValue136, namesValue137⟩⟩
       all_goals dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact ih h (by name_assumption)
  | trace_state

/-- Returning `inductive.Nested.auxiliary_name` executions preserve canonical structural names. -/
theorem inductive_Nested_auxiliary_name_names_coherent : ∀ {self : inductive.Nested} {input : parse.Input} {j : Std.U32} {finalResult : (Std.U32 × inductive.Nested × parse.Input)},
    inductive.Nested.auxiliary_name self input j = ok finalResult → NamesCoherent input.env → NamesCoherent (((finalResult).2).2).env := by
  intro self input j finalResult h hw
  unfold inductive.Nested.auxiliary_name at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h inductive.Nested.auxiliary_name_loop
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_auxiliary_name_loop_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue138, ⟨namesValue139, namesValue140⟩⟩
       dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact inductive_Nested_auxiliary_name_loop_names_coherent h (by name_assumption)
  | trace_state

/-- Returning `inductive.Nested.add_auxiliary_loop` executions preserve canonical structural names. -/
theorem inductive_Nested_add_auxiliary_loop_names_coherent : ∀ {us : Slice Std.U32} {params : Slice Std.U32} {iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter
  Std.U32)} {self : inductive.Nested} {input : parse.Input} {j : Std.U32} {aux : Std.U32} {auxctors : alloc.vec.Vec Std.U32} {finalResult : (_root_.Sum (inductive.Nested × parse.Input × (alloc.vec.Vec Std.U32))
    ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested ×
    parse.Input))},
    inductive.Nested.add_auxiliary_loop us params iter self input j aux auxctors = ok finalResult → NamesCoherent input.env → (match finalResult with | .inl left => NamesCoherent (((left).2).1).env | .inr right => NamesCoherent (((right).2).2).env) := by
  intro us params iter self input j aux
  revert iter self input
  partial_induct inductive.Nested.add_auxiliary_loop
  intro loop ih iter self input auxctors finalResult h hw
  dsimp! only at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h inductive.Nested.add_auxiliary_ctor
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_add_auxiliary_ctor_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue141, ⟨namesValue142, namesValue143⟩⟩
       dsimp only at hf)
    | (guard_cursor_bind h
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       first
       | have hf := ih hr (by name_assumption)
       all_goals rcases result with (⟨namesValue144, ⟨namesValue145, namesValue146⟩⟩ | ⟨namesValue147, ⟨namesValue148, namesValue149⟩⟩)
       all_goals dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact ih h (by name_assumption)
  | exact inductive_Nested_add_auxiliary_ctor_names_coherent h (by name_assumption)
  | trace_state

/-- Returning `inductive.Nested.add_auxiliary` executions preserve canonical structural names. -/
theorem inductive_Nested_add_auxiliary_names_coherent : ∀ {self : inductive.Nested} {input : parse.Input} {j : Std.U32} {us : Slice Std.U32} {params : Slice Std.U32} {finalResult : ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested ×
    parse.Input)},
    inductive.Nested.add_auxiliary self input j us params = ok finalResult → NamesCoherent input.env → NamesCoherent (((finalResult).2).2).env := by
  intro self input j us params finalResult h hw
  unfold inductive.Nested.add_auxiliary at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h inductive.Nested.bind
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_bind_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue150, namesValue151⟩
       dsimp only at hf)
    | (guard_cursor_call h inductive.Nested.instantiate_params
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_instantiate_params_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue152, namesValue153⟩
       dsimp only at hf)
    | (guard_cursor_call h inductive.Nested.auxiliary_name
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_auxiliary_name_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue154, ⟨namesValue155, namesValue156⟩⟩
       dsimp only at hf)
    | (guard_cursor_call h inductive.Nested.add_auxiliary_loop
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_add_auxiliary_loop_names_coherent hr (by name_assumption)
       rcases result with (⟨namesValue157, ⟨namesValue158, namesValue159⟩⟩ | ⟨namesValue160, ⟨namesValue161, namesValue162⟩⟩)
       dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact inductive_Nested_bind_names_coherent h (by name_assumption)
  | exact inductive_Nested_instantiate_params_names_coherent h (by name_assumption)
  | exact inductive_Nested_auxiliary_name_names_coherent h (by name_assumption)
  | exact inductive_Nested_add_auxiliary_loop_names_coherent h (by name_assumption)
  | trace_state

end
end Kernel.Proof.Reader
