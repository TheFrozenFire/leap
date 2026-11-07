import Proof.Reader.NameEnvironment

open Aeneas Aeneas.Std Result Proof.Fixpoint
namespace Kernel.Proof.Reader
open Spec
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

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
theorem inductive_check_restored_names_coherent : ∀ {input : parse.Input} {d : env.Decl} {out : ((core.result.Result Unit error_ast.Error) × parse.Input)},
    inductive.check_restored input d = ok out → NamesCoherent input.env → NamesCoherent ((out).2).env := by
  intro input d out h hw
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
  | (cases Result.ok_injective h; name_finish)

/-- Returning `inductive.check_all_restored_loop` executions preserve canonical structural names. -/
theorem inductive_check_all_restored_loop_names_coherent : ∀ {iter : core.slice.iter.Iter env.Decl} {input : parse.Input} {out : ((core.result.Result Unit error_ast.Error) × parse.Input)},
    inductive.check_all_restored_loop iter input = ok out → NamesCoherent input.env → NamesCoherent ((out).2).env := by
  partial_induct inductive.check_all_restored_loop
  intro loop ih iter input out h hw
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
       have hf := ih hr (by name_assumption)
       rcases result with ⟨namesValue3, namesValue4⟩
       dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (cases Result.ok_injective h; name_finish)
  | exact ih h (by name_assumption)
  | exact inductive_check_restored_names_coherent h (by name_assumption)

/-- Returning `inductive.check_all_restored` executions preserve canonical structural names. -/
theorem inductive_check_all_restored_names_coherent : ∀ {input : parse.Input} {restored : Slice env.Decl} {out : ((core.result.Result Unit error_ast.Error) × parse.Input)},
    inductive.check_all_restored input restored = ok out → NamesCoherent input.env → NamesCoherent ((out).2).env := by
  intro input restored out h hw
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
  | (cases Result.ok_injective h; name_finish)
  | exact inductive_check_all_restored_loop_names_coherent h (by name_assumption)

/-- Returning `inductive.check_ctor_types` executions preserve canonical structural names. -/
theorem inductive_check_ctor_types_names_coherent : ∀ {input : parse.Input} {ps : alloc.vec.Vec Std.U32} {ctors : Slice inductive.Ctor} {out : ((core.result.Result Unit error_ast.Error) × parse.Input)},
    inductive.check_ctor_types input ps ctors = ok out → NamesCoherent input.env → NamesCoherent ((out).2).env := by
  intro input ps ctors out h hw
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
  | (cases Result.ok_injective h; name_finish)

/-- Returning `inductive.declare_loop` executions preserve canonical structural names. -/
theorem inductive_declare_loop_names_coherent : ∀ {iter : core.slice.iter.Iter env.Decl} {input : parse.Input} {out : ((core.result.Result Unit error_ast.Error) × parse.Input)},
    inductive.declare_loop iter input = ok out → NamesCoherent input.env → NamesCoherent ((out).2).env := by
  partial_induct inductive.declare_loop
  intro loop ih iter input out h hw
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
       have hf := ih hr (by name_assumption)
       rcases result with ⟨namesValue9, namesValue10⟩
       dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (cases Result.ok_injective h; name_finish)
  | exact ih h (by name_assumption)

/-- Returning `inductive.declare` executions preserve canonical structural names. -/
theorem inductive_declare_names_coherent : ∀ {input : parse.Input} {decls : Slice env.Decl} {out : ((core.result.Result Unit error_ast.Error) × parse.Input)},
    inductive.declare input decls = ok out → NamesCoherent input.env → NamesCoherent ((out).2).env := by
  intro input decls out h hw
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
  | (cases Result.ok_injective h; name_finish)
  | exact inductive_declare_loop_names_coherent h (by name_assumption)

/-- Returning `inductive.declare_constructors_loop` executions preserve canonical structural names. -/
theorem inductive_declare_constructors_loop_names_coherent : ∀ {iter : core.slice.iter.Iter inductive.Ctor} {input : parse.Input} {np : Std.Usize} {out : ((core.result.Result Unit error_ast.Error) × parse.Input)},
    inductive.declare_constructors_loop iter input np = ok out → NamesCoherent input.env → NamesCoherent ((out).2).env := by
  intro iter input np
  revert iter input
  partial_induct inductive.declare_constructors_loop
  intro loop ih iter input out h hw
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
       have hf := ih hr (by name_assumption)
       rcases result with ⟨namesValue17, namesValue18⟩
       dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (cases Result.ok_injective h; name_finish)
  | exact ih h (by name_assumption)
  | exact inductive_declare_names_coherent h (by name_assumption)

/-- Returning `inductive.declare_constructors` executions preserve canonical structural names. -/
theorem inductive_declare_constructors_names_coherent : ∀ {input : parse.Input} {ctors : Slice inductive.Ctor} {np : Std.Usize} {out : ((core.result.Result Unit error_ast.Error) × parse.Input)},
    inductive.declare_constructors input ctors np = ok out → NamesCoherent input.env → NamesCoherent ((out).2).env := by
  intro input ctors np out h hw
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
  | (cases Result.ok_injective h; name_finish)
  | exact inductive_declare_names_coherent h (by name_assumption)
  | exact inductive_declare_constructors_loop_names_coherent h (by name_assumption)

/-- Returning `inductive.declare_inductives_loop` executions preserve canonical structural names. -/
theorem inductive_declare_inductives_loop_names_coherent : ∀ {inds : Slice inductive.Ind} {iter : core.slice.iter.Iter inductive.Ind} {input : parse.Input} {recursive : Bool} {names : alloc.vec.Vec Std.U32} {out : ((core.result.Result Unit error_ast.Error) × parse.Input)},
    inductive.declare_inductives_loop inds iter input recursive names = ok out → NamesCoherent input.env → NamesCoherent ((out).2).env := by
  intro inds iter input recursive names
  revert iter input
  partial_induct inductive.declare_inductives_loop
  intro loop ih iter input out h hw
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
       have hf := ih hr (by name_assumption)
       rcases result with ⟨namesValue27, namesValue28⟩
       dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (cases Result.ok_injective h; name_finish)
  | exact ih h (by name_assumption)
  | exact inductive_declare_names_coherent h (by name_assumption)

/-- Returning `inductive.declare_inductives` executions preserve canonical structural names. -/
theorem inductive_declare_inductives_names_coherent : ∀ {input : parse.Input} {inds : Slice inductive.Ind} {recursive : Bool} {out : ((core.result.Result Unit error_ast.Error) × parse.Input)},
    inductive.declare_inductives input inds recursive = ok out → NamesCoherent input.env → NamesCoherent ((out).2).env := by
  intro input inds recursive out h hw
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
  | (cases Result.ok_injective h; name_finish)
  | exact inductive_declare_names_coherent h (by name_assumption)
  | exact inductive_declare_inductives_loop_names_coherent h (by name_assumption)

/-- Returning `inductive.Nested.bind` executions preserve canonical structural names. -/
theorem inductive_Nested_bind_names_coherent : ∀ {self : inductive.Nested} {input : parse.Input} {e : Std.U32} {lambda : Bool} {out : (Std.U32 × parse.Input)},
    inductive.Nested.bind self input e lambda = ok out → NamesCoherent input.env → NamesCoherent ((out).2).env := by
  intro self input e lambda out h hw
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
  | (cases Result.ok_injective h; name_finish)

end
end Kernel.Proof.Reader
