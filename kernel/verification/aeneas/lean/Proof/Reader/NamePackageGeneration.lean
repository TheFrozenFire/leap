import Proof.Reader.NamePackages
import Proof.Inductive.Replace

open Aeneas Aeneas.Std Result Proof.Fixpoint
namespace Kernel.Proof.Reader
open Spec
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option synthInstance.maxSize 1048576
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Shared declaration replacement retains canonical structural names. -/
theorem inductive_replace_names_coherent {before after declaration}
    (call : inductive.replace before declaration = ok after) (coherent : NamesCoherent before.env) :
    NamesCoherent after.env := by
  obtain ⟨updated, effect, frame⟩ := Inductive.replace_spec call
  rw [frame]
  exact coherent.congr rfl rfl (fun _ => rfl) (fun _ => rfl)

/-- Rule activation retains the canonical name tables through every replacement. -/
theorem inductive_install_rules_loop_names_coherent : ∀ iter before after,
    inductive.install_rules_loop iter before = ok after → NamesCoherent before.env → NamesCoherent after.env := by
  partial_induct inductive.install_rules_loop
  intro rec ih iter before after call coherent
  dsimp only at call
  obtain ⟨⟨item, next⟩, step, call⟩ := bind_eq_ok call
  cases item with
  | none => cases Result.ok_injective call; exact coherent
  | some declaration =>
    try dsimp only at call
    obtain ⟨copied, clone, call⟩ := bind_eq_ok call
    obtain ⟨middle, replacement, call⟩ := bind_eq_ok call
    exact ih _ _ _ call (inductive_replace_names_coherent replacement coherent)

/-- Installing checked rules changes declarations and checking storage while retaining canonical names. -/
theorem inductive_install_rules_names_coherent {before after declarations}
    (call : inductive.install_rules before declarations = ok after) (coherent : NamesCoherent before.env) :
    NamesCoherent after.env := by
  unfold inductive.install_rules at call
  obtain ⟨iter, iteration, call⟩ := bind_eq_ok call
  obtain ⟨installed, installation, call⟩ := bind_eq_ok call
  have names := inductive_install_rules_loop_names_coherent _ _ _ installation coherent
  obtain ⟨store, reset, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact names

local instance inductive_Nested_replace_uncached_loop_names_coherentOrder25 : Lean.Order.CCPO (Std.Usize → Result ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested × parse.Input)) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_Nested_replace_uncached_loop_names_coherentOrder24 : Lean.Order.CCPO (Option Std.U32 → Std.Usize → Result ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested × parse.Input)) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_Nested_replace_uncached_loop_names_coherentOrder23 : Lean.Order.CCPO (Std.U32 → Option Std.U32 → Std.Usize → Result ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested × parse.Input)) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_Nested_replace_uncached_loop_names_coherentOrder22 : Lean.Order.CCPO (Std.Usize → Std.U32 → Option Std.U32 → Std.Usize → Result ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested × parse.Input)) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_Nested_replace_uncached_loop_names_coherentOrder21 : Lean.Order.CCPO (Option (alloc.sync.Arc env.Identity) → Std.Usize → Std.U32 → Option Std.U32 → Std.Usize → Result ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested × parse.Input)) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_Nested_replace_uncached_loop_names_coherentOrder20 : Lean.Order.CCPO (Bool → Option (alloc.sync.Arc env.Identity) → Std.Usize → Std.U32 → Option Std.U32 → Std.Usize → Result ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested × parse.Input)) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_Nested_replace_uncached_loop_names_coherentOrder19 : Lean.Order.CCPO (Bool → Bool → Option (alloc.sync.Arc env.Identity) → Std.Usize → Std.U32 → Option Std.U32 → Std.Usize → Result ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested × parse.Input)) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_Nested_replace_uncached_loop_names_coherentOrder18 : Lean.Order.CCPO (Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Std.Usize → Std.U32 → Option Std.U32 → Std.Usize → Result ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested × parse.Input)) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_Nested_replace_uncached_loop_names_coherentOrder17 : Lean.Order.CCPO (alloc.vec.Vec Std.U32 → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Std.Usize → Std.U32 → Option Std.U32 → Std.Usize → Result ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested × parse.Input)) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_Nested_replace_uncached_loop_names_coherentOrder16 : Lean.Order.CCPO (Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Std.Usize → Std.U32 → Option Std.U32 → Std.Usize → Result ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested × parse.Input)) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_Nested_replace_uncached_loop_names_coherentOrder15 : Lean.Order.CCPO (alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Std.Usize → Std.U32 → Option Std.U32 → Std.Usize → Result ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested × parse.Input)) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_Nested_replace_uncached_loop_names_coherentOrder14 : Lean.Order.CCPO (Std.Usize → alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Std.Usize → Std.U32 → Option Std.U32 → Std.Usize → Result ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested × parse.Input)) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_Nested_replace_uncached_loop_names_coherentOrder13 : Lean.Order.CCPO (Bool → Std.Usize → alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Std.Usize → Std.U32 → Option Std.U32 → Std.Usize → Result ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested × parse.Input)) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_Nested_replace_uncached_loop_names_coherentOrder12 : Lean.Order.CCPO (Bool → Bool → Std.Usize → alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Std.Usize → Std.U32 → Option Std.U32 → Std.Usize → Result ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested × parse.Input)) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_Nested_replace_uncached_loop_names_coherentOrder11 : Lean.Order.CCPO (alloc.vec.Vec Std.U32 → Bool → Bool → Std.Usize → alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Std.Usize → Std.U32 → Option Std.U32 → Std.Usize → Result ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested × parse.Input)) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_Nested_replace_uncached_loop_names_coherentOrder10 : Lean.Order.CCPO (Std.Usize → alloc.vec.Vec Std.U32 → Bool → Bool → Std.Usize → alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Std.Usize → Std.U32 → Option Std.U32 → Std.Usize → Result ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested × parse.Input)) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_Nested_replace_uncached_loop_names_coherentOrder9 : Lean.Order.CCPO (Std.Usize → Std.Usize → alloc.vec.Vec Std.U32 → Bool → Bool → Std.Usize → alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Std.Usize → Std.U32 → Option Std.U32 → Std.Usize → Result ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested × parse.Input)) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_Nested_replace_uncached_loop_names_coherentOrder8 : Lean.Order.CCPO (alloc.sync.Arc env.Decl → Std.Usize → Std.Usize → alloc.vec.Vec Std.U32 → Bool → Bool → Std.Usize → alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Std.Usize → Std.U32 → Option Std.U32 → Std.Usize → Result ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested × parse.Input)) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_Nested_replace_uncached_loop_names_coherentOrder7 : Lean.Order.CCPO (expr_ast.universe_args.UniverseArgs → alloc.sync.Arc env.Decl → Std.Usize → Std.Usize → alloc.vec.Vec Std.U32 → Bool → Bool → Std.Usize → alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Std.Usize → Std.U32 → Option Std.U32 → Std.Usize → Result ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested × parse.Input)) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_Nested_replace_uncached_loop_names_coherentOrder6 : Lean.Order.CCPO (Std.U32 → expr_ast.universe_args.UniverseArgs → alloc.sync.Arc env.Decl → Std.Usize → Std.Usize → alloc.vec.Vec Std.U32 → Bool → Bool → Std.Usize → alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Std.Usize → Std.U32 → Option Std.U32 → Std.Usize → Result ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested × parse.Input)) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_Nested_replace_uncached_loop_names_coherentOrder5 : Lean.Order.CCPO (Std.U32 → Std.U32 → expr_ast.universe_args.UniverseArgs → alloc.sync.Arc env.Decl → Std.Usize → Std.Usize → alloc.vec.Vec Std.U32 → Bool → Bool → Std.Usize → alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Std.Usize → Std.U32 → Option Std.U32 → Std.Usize → Result ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested × parse.Input)) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_Nested_replace_uncached_loop_names_coherentOrder4 : Lean.Order.CCPO (small_args.Arguments → Std.U32 → Std.U32 → expr_ast.universe_args.UniverseArgs → alloc.sync.Arc env.Decl → Std.Usize → Std.Usize → alloc.vec.Vec Std.U32 → Bool → Bool → Std.Usize → alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Std.Usize → Std.U32 → Option Std.U32 → Std.Usize → Result ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested × parse.Input)) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_Nested_replace_uncached_loop_names_coherentOrder3 : Lean.Order.CCPO (Std.U32 → small_args.Arguments → Std.U32 → Std.U32 → expr_ast.universe_args.UniverseArgs → alloc.sync.Arc env.Decl → Std.Usize → Std.Usize → alloc.vec.Vec Std.U32 → Bool → Bool → Std.Usize → alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Std.Usize → Std.U32 → Option Std.U32 → Std.Usize → Result ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested × parse.Input)) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_Nested_replace_uncached_loop_names_coherentOrder2 : Lean.Order.CCPO (Std.U32 → Std.U32 → small_args.Arguments → Std.U32 → Std.U32 → expr_ast.universe_args.UniverseArgs → alloc.sync.Arc env.Decl → Std.Usize → Std.Usize → alloc.vec.Vec Std.U32 → Bool → Bool → Std.Usize → alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Std.Usize → Std.U32 → Option Std.U32 → Std.Usize → Result ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested × parse.Input)) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_Nested_replace_uncached_loop_names_coherentOrder1 : Lean.Order.CCPO (parse.Input → Std.U32 → Std.U32 → small_args.Arguments → Std.U32 → Std.U32 → expr_ast.universe_args.UniverseArgs → alloc.sync.Arc env.Decl → Std.Usize → Std.Usize → alloc.vec.Vec Std.U32 → Bool → Bool → Std.Usize → alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Std.Usize → Std.U32 → Option Std.U32 → Std.Usize → Result ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested × parse.Input)) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_Nested_replace_uncached_loop_names_coherentOrder0 : Lean.Order.CCPO (inductive.Nested → parse.Input → Std.U32 → Std.U32 → small_args.Arguments → Std.U32 → Std.U32 → expr_ast.universe_args.UniverseArgs → alloc.sync.Arc env.Decl → Std.Usize → Std.Usize → alloc.vec.Vec Std.U32 → Bool → Bool → Std.Usize → alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Std.Usize → Std.U32 → Option Std.U32 → Std.Usize → Result ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested × parse.Input)) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
/-- Returning `inductive.Nested.replace_uncached_loop` executions preserve canonical structural names. -/
theorem inductive_Nested_replace_uncached_loop_names_coherent : ∀ {self : inductive.Nested} {input : parse.Input} {e : Std.U32} {f : Std.U32} {args : small_args.Arguments} {n : Std.U32} {n1 : Std.U32} {us : expr_ast.universe_args.UniverseArgs} {d : alloc.sync.Arc env.Decl} {params : Std.Usize} {i : Std.Usize} {v : alloc.vec.Vec Std.U32} {b : Bool} {b1 : Bool} {i1 : Std.Usize} {all : alloc.vec.Vec Std.U32} {i2 : Std.U32} {v1 : alloc.vec.Vec Std.U32} {i3 : Std.U32} {b2 : Bool} {b3 : Bool} {o : Option (alloc.sync.Arc env.Identity)} {np : Std.Usize} {nested : Std.U32} {result : Option Std.U32} {«at» : Std.Usize} {finalResult : ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested × parse.Input)},
    inductive.Nested.replace_uncached_loop self input e f args n n1 us d params i v b b1 i1 all i2 v1 i3 b2 b3 o np nested result «at» = ok finalResult → NamesCoherent input.env → NamesCoherent (((finalResult).2).2).env := by
  partial_induct inductive.Nested.replace_uncached_loop
  intro loop ih self input e f args n n1 us d params i v b b1 i1 all i2 v1 i3 b2 b3 o np nested result «at» finalResult h hw
  dsimp! only at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h inductive.Nested.add_auxiliary
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_add_auxiliary_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue1, ⟨namesValue2, namesValue3⟩⟩
       try dsimp only at hf)
    | (guard_cursor_bind h
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       first
       | have hf := ih hr (by name_assumption)
       all_goals rcases result with ⟨namesValue4, ⟨namesValue5, namesValue6⟩⟩
       all_goals try dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact ih h (by name_assumption)
  | exact inductive_Nested_add_auxiliary_names_coherent h (by name_assumption)

/-- Returning `inductive.Nested.replace` executions preserve canonical structural names. -/
theorem inductive_Nested_replace_names_coherent : ∀ {self : inductive.Nested} {input : parse.Input} {e : Std.U32} {finalResult : ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested ×
    parse.Input)},
    inductive.Nested.replace self input e = ok finalResult → NamesCoherent input.env → NamesCoherent (((finalResult).2).2).env := by
  apply inductive.Nested.replace.fixpoint_induct
    (motive_1 := fun callback => ∀ {self : inductive.Nested} {input : parse.Input} {e : Std.U32} {finalResult : ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested ×
    parse.Input)},
    callback self input e = ok finalResult → NamesCoherent input.env → NamesCoherent (((finalResult).2).2).env)
    (motive_2 := fun callback => ∀ {self : inductive.Nested} {input : parse.Input} {e : Std.U32} {finalResult : ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested ×
    parse.Input)},
    callback self input e = ok finalResult → NamesCoherent input.env → NamesCoherent (((finalResult).2).2).env)
  · admissible_ok_imp
  · admissible_ok_imp
  · intro callback2 ih2 self input e finalResult h hw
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
         all_goals rcases result with ⟨namesValue7, ⟨namesValue8, namesValue9⟩⟩
         all_goals try dsimp only at hf)
      | dependency_step h)
    all_goals first
    | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
    | (cases Result.ok_injective h; name_finish)
    | exact ih2 h (by name_assumption)
  · intro callback1 ih1 self input e finalResult h hw
    dsimp! only at h
    repeat' (first
      | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
         have step := bind_eq_ok h
         clear h
         obtain ⟨text, hr, h⟩ := step
         have hs := str_of_string_reads hr
         have hs' : StrReadable text := ⟨_,hs⟩)
      | (guard_cursor_call h inductive.Nested.replace_uncached_loop
         have step := bind_eq_ok h
         clear h
         obtain ⟨result, hr, h⟩ := step
         have hf := inductive_Nested_replace_uncached_loop_names_coherent hr (by name_assumption)
         rcases result with ⟨namesValue10, ⟨namesValue11, namesValue12⟩⟩
         try dsimp only at hf)
      | (guard_cursor_bind h
         have step := bind_eq_ok h
         clear h
         obtain ⟨result, hr, h⟩ := step
         first
         | have hf := ih1 hr (by name_assumption)
         all_goals rcases result with ⟨namesValue13, ⟨namesValue14, namesValue15⟩⟩
         all_goals try dsimp only at hf)
      | dependency_step h)
    all_goals first
    | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
    | (cases Result.ok_injective h; name_finish)
    | exact ih1 h (by name_assumption)
    | exact inductive_Nested_replace_uncached_loop_names_coherent h (by name_assumption)

/-- Returning `inductive.Nested.replace_uncached` executions preserve canonical structural names. -/
theorem inductive_Nested_replace_uncached_names_coherent : ∀ {self : inductive.Nested} {input : parse.Input} {e : Std.U32} {finalResult : ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested ×
    parse.Input)},
    inductive.Nested.replace_uncached self input e = ok finalResult → NamesCoherent input.env → NamesCoherent (((finalResult).2).2).env := by
  apply inductive.Nested.replace_uncached.fixpoint_induct
    (motive_1 := fun callback => ∀ {self : inductive.Nested} {input : parse.Input} {e : Std.U32} {finalResult : ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested ×
    parse.Input)},
    callback self input e = ok finalResult → NamesCoherent input.env → NamesCoherent (((finalResult).2).2).env)
    (motive_2 := fun callback => ∀ {self : inductive.Nested} {input : parse.Input} {e : Std.U32} {finalResult : ((core.result.Result Std.U32 error_ast.Error) × inductive.Nested ×
    parse.Input)},
    callback self input e = ok finalResult → NamesCoherent input.env → NamesCoherent (((finalResult).2).2).env)
  · admissible_ok_imp
  · admissible_ok_imp
  · intro callback2 ih2 self input e finalResult h hw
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
         all_goals rcases result with ⟨namesValue16, ⟨namesValue17, namesValue18⟩⟩
         all_goals try dsimp only at hf)
      | dependency_step h)
    all_goals first
    | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
    | (cases Result.ok_injective h; name_finish)
    | exact ih2 h (by name_assumption)
  · intro callback1 ih1 self input e finalResult h hw
    dsimp! only at h
    repeat' (first
      | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
         have step := bind_eq_ok h
         clear h
         obtain ⟨text, hr, h⟩ := step
         have hs := str_of_string_reads hr
         have hs' : StrReadable text := ⟨_,hs⟩)
      | (guard_cursor_call h inductive.Nested.replace_uncached_loop
         have step := bind_eq_ok h
         clear h
         obtain ⟨result, hr, h⟩ := step
         have hf := inductive_Nested_replace_uncached_loop_names_coherent hr (by name_assumption)
         rcases result with ⟨namesValue19, ⟨namesValue20, namesValue21⟩⟩
         try dsimp only at hf)
      | (guard_cursor_bind h
         have step := bind_eq_ok h
         clear h
         obtain ⟨result, hr, h⟩ := step
         first
         | have hf := ih1 hr (by name_assumption)
         all_goals rcases result with ⟨namesValue22, ⟨namesValue23, namesValue24⟩⟩
         all_goals try dsimp only at hf)
      | dependency_step h)
    all_goals first
    | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
    | (cases Result.ok_injective h; name_finish)
    | exact ih1 h (by name_assumption)
    | exact inductive_Nested_replace_uncached_loop_names_coherent h (by name_assumption)

/-- Returning `inductive.Nested.replace_ctors_loop` executions preserve canonical structural names. -/
theorem inductive_Nested_replace_ctors_loop_names_coherent : ∀ {self : inductive.Nested} {input : parse.Input} {idx : Std.Usize} {finalResult : ((core.result.Result Unit error_ast.Error) × inductive.Nested ×
    parse.Input)},
    inductive.Nested.replace_ctors_loop self input idx = ok finalResult → NamesCoherent input.env → NamesCoherent (((finalResult).2).2).env := by
  partial_induct inductive.Nested.replace_ctors_loop
  intro loop ih self input idx finalResult h hw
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
       rcases result with ⟨namesValue25, namesValue26⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.Nested.instantiate_params
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_instantiate_params_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue27, namesValue28⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.Nested.replace
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_replace_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue29, ⟨namesValue30, namesValue31⟩⟩
       try dsimp only at hf)
    | (guard_cursor_bind h
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       first
       | have hf := ih hr (by name_assumption)
       all_goals rcases result with ⟨namesValue32, ⟨namesValue33, namesValue34⟩⟩
       all_goals try dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact ih h (by name_assumption)
  | exact inductive_Nested_bind_names_coherent h (by name_assumption)
  | exact inductive_Nested_instantiate_params_names_coherent h (by name_assumption)
  | exact inductive_Nested_replace_names_coherent h (by name_assumption)

/-- Returning `inductive.Nested.replace_ctors` executions preserve canonical structural names. -/
theorem inductive_Nested_replace_ctors_names_coherent : ∀ {self : inductive.Nested} {input : parse.Input} {finalResult : ((core.result.Result Unit error_ast.Error) × inductive.Nested ×
    parse.Input)},
    inductive.Nested.replace_ctors self input = ok finalResult → NamesCoherent input.env → NamesCoherent (((finalResult).2).2).env := by
  intro self input finalResult h hw
  unfold inductive.Nested.replace_ctors at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h inductive.Nested.replace
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_replace_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue35, ⟨namesValue36, namesValue37⟩⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.Nested.replace_ctors_loop
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_replace_ctors_loop_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue38, ⟨namesValue39, namesValue40⟩⟩
       try dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact inductive_Nested_replace_names_coherent h (by name_assumption)
  | exact inductive_Nested_replace_ctors_loop_names_coherent h (by name_assumption)

/-- Returning `inductive.Nested.new` executions preserve canonical structural names. -/
theorem inductive_Nested_new_names_coherent : ∀ {input : parse.Input} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {finalResult : ((core.result.Result inductive.Nested error_ast.Error) × parse.Input)},
    inductive.Nested.new input inds ctors = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro input inds ctors finalResult h hw
  unfold inductive.Nested.new at h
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

/-- Returning `inductive.check_recursor_rules` executions preserve canonical structural names. -/
theorem inductive_check_recursor_rules_names_coherent : ∀ {input : parse.Input} {d : env.Decl} {finalResult : ((core.result.Result Unit error_ast.Error) × parse.Input)},
    inductive.check_recursor_rules input d = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro input d finalResult h hw
  unfold inductive.check_recursor_rules at h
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

/-- Returning `inductive.check_computation_rules_loop` executions preserve canonical structural names. -/
theorem inductive_check_computation_rules_loop_names_coherent : ∀ {iter : core.slice.iter.Iter env.Decl} {input : parse.Input} {finalResult : ((core.result.Result Unit error_ast.Error) × parse.Input)},
    inductive.check_computation_rules_loop iter input = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  partial_induct inductive.check_computation_rules_loop
  intro loop ih iter input finalResult h hw
  dsimp! only at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h inductive.check_recursor_rules
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_check_recursor_rules_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue41, namesValue42⟩
       try dsimp only at hf)
    | (guard_cursor_bind h
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       first
       | have hf := ih hr (by name_assumption)
       all_goals rcases result with ⟨namesValue43, namesValue44⟩
       all_goals try dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact ih h (by name_assumption)
  | exact inductive_check_recursor_rules_names_coherent h (by name_assumption)

/-- Returning `inductive.check_computation_rules` executions preserve canonical structural names. -/
theorem inductive_check_computation_rules_names_coherent : ∀ {input : parse.Input} {recs : Slice env.Decl} {finalResult : ((core.result.Result Unit error_ast.Error) × parse.Input)},
    inductive.check_computation_rules input recs = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro input recs finalResult h hw
  unfold inductive.check_computation_rules at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h inductive.check_computation_rules_loop
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_check_computation_rules_loop_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue45, namesValue46⟩
       try dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact inductive_check_computation_rules_loop_names_coherent h (by name_assumption)

/-- Returning `inductive.fresh_universe` executions preserve canonical structural names. -/
theorem inductive_fresh_universe_names_coherent : ∀ {env1 : env.Environment} {ps : Slice Std.U32} {finalResult : (Std.U32 × env.Environment)},
    inductive.fresh_universe env1 ps = ok finalResult → NamesCoherent env1 → NamesCoherent ((finalResult).2) := by
  intro env1 ps finalResult h hw
  unfold inductive.fresh_universe at h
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
       rcases result with ⟨namesValue47, namesValue48⟩
       try dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | (rcases finalResult with ⟨id,state⟩; exact name_names_coherent hw (by assumption) h)

/-- Returning `inductive.declare_checked_inductives_loop` executions preserve canonical structural names. -/
theorem inductive_declare_checked_inductives_loop_names_coherent : ∀ {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {names : Slice Std.U32} {iter : core.slice.iter.Iter inductive.Ind} {input : parse.Input} {recursive : Bool} {finalResult : ((core.result.Result Unit error_ast.Error) × parse.Input)},
    inductive.declare_checked_inductives_loop inds ctors names iter input recursive = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro inds ctors names iter input recursive
  revert iter input
  partial_induct inductive.declare_checked_inductives_loop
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
       rcases result with ⟨namesValue49, namesValue50⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.declare
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_declare_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue51, namesValue52⟩
       try dsimp only at hf)
    | (guard_cursor_bind h
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       first
       | have hf := ih hr (by name_assumption)
       all_goals rcases result with ⟨namesValue53, namesValue54⟩
       all_goals try dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact ih h (by name_assumption)
  | exact inductive_declare_names_coherent h (by name_assumption)

/-- Returning `inductive.declare_checked_inductives` executions preserve canonical structural names. -/
theorem inductive_declare_checked_inductives_names_coherent : ∀ {input : parse.Input} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {names : Slice Std.U32} {recursive : Bool} {finalResult : ((core.result.Result Unit error_ast.Error) × parse.Input)},
    inductive.declare_checked_inductives input inds ctors names recursive = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro input inds ctors names recursive finalResult h hw
  unfold inductive.declare_checked_inductives at h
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
       rcases result with ⟨namesValue55, namesValue56⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.declare_checked_inductives_loop
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_declare_checked_inductives_loop_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue57, namesValue58⟩
       try dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact inductive_declare_names_coherent h (by name_assumption)
  | exact inductive_declare_checked_inductives_loop_names_coherent h (by name_assumption)

/-- Returning `inductive.generate` executions preserve canonical structural names. -/
theorem inductive_generate_names_coherent : ∀ {input : parse.Input} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice Std.U32} {finalResult : ((core.result.Result ((alloc.vec.Vec env.Decl) × Bool × Bool)
    error_ast.Error) × parse.Input)},
    inductive.generate input inds ctors recnames = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro input inds ctors recnames finalResult h hw
  unfold inductive.generate at h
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
       rcases result with ⟨namesValue59, namesValue60⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.declare_constructors
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_declare_constructors_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue61, namesValue62⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.check_computation_rules
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_check_computation_rules_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue63, namesValue64⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.fresh_universe
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_fresh_universe_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue65, namesValue66⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.declare_checked_inductives
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_declare_checked_inductives_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue67, namesValue68⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.replace
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_replace_names_coherent hr (by name_assumption))
    | (guard_cursor_call h inductive.install_rules
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_install_rules_names_coherent hr (by name_assumption))
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact inductive_declare_names_coherent h (by name_assumption)
  | exact inductive_declare_constructors_names_coherent h (by name_assumption)
  | exact inductive_check_computation_rules_names_coherent h (by name_assumption)
  | exact inductive_fresh_universe_names_coherent h (by name_assumption)
  | exact inductive_declare_checked_inductives_names_coherent h (by name_assumption)

/-- Returning `inductive.generate_nested` executions preserve canonical structural names. -/
theorem inductive_generate_nested_names_coherent : ∀ {input : parse.Input} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice Std.U32} {records : inductive.BlockRecords} {finalResult : ((core.result.Result ((alloc.vec.Vec env.Decl) × Bool × Bool × Std.Usize) error_ast.Error) × parse.Input)},
    inductive.generate_nested input inds ctors recnames records = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro input inds ctors recnames records finalResult h hw
  unfold inductive.generate_nested at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h inductive.check_all_restored
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_check_all_restored_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue69, namesValue70⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.check_ctor_types
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_check_ctor_types_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue71, namesValue72⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.declare
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_declare_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue73, namesValue74⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.declare_constructors
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_declare_constructors_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue75, namesValue76⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.declare_inductives
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_declare_inductives_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue77, namesValue78⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.Nested.restore
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_restore_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue79, namesValue80⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.Nested.restore_recursor
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_restore_recursor_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue81, namesValue82⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.Nested.restore_recursors
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_restore_recursors_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue83, namesValue84⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.Nested.recursor_names
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_recursor_names_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue85, namesValue86⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.Nested.replace
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_replace_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue87, ⟨namesValue88, namesValue89⟩⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.Nested.replace_ctors
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_replace_ctors_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue90, ⟨namesValue91, namesValue92⟩⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.Nested.new
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_Nested_new_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue93, namesValue94⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.check_computation_rules
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_check_computation_rules_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue95, namesValue96⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.generate
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_generate_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue97, namesValue98⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.replace
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_replace_names_coherent hr (by name_assumption))
    | (guard_cursor_call h inductive.install_rules
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_install_rules_names_coherent hr (by name_assumption))
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact inductive_check_all_restored_names_coherent h (by name_assumption)
  | exact inductive_check_ctor_types_names_coherent h (by name_assumption)
  | exact inductive_declare_names_coherent h (by name_assumption)
  | exact inductive_declare_constructors_names_coherent h (by name_assumption)
  | exact inductive_declare_inductives_names_coherent h (by name_assumption)
  | exact inductive_Nested_restore_names_coherent h (by name_assumption)
  | exact inductive_Nested_restore_recursor_names_coherent h (by name_assumption)
  | exact inductive_Nested_restore_recursors_names_coherent h (by name_assumption)
  | exact inductive_Nested_recursor_names_names_coherent h (by name_assumption)
  | exact inductive_Nested_replace_names_coherent h (by name_assumption)
  | exact inductive_Nested_replace_ctors_names_coherent h (by name_assumption)
  | exact inductive_Nested_new_names_coherent h (by name_assumption)
  | exact inductive_check_computation_rules_names_coherent h (by name_assumption)
  | exact inductive_generate_names_coherent h (by name_assumption)

/-- Returning `inductive.verify_rec_loop0_loop0` executions preserve canonical structural names. -/
theorem inductive_verify_rec_loop0_loop0_names_coherent : ∀ {iter : core.slice.iter.Iter env.Rule} {i : parse.Input} {v : alloc.vec.Vec Std.U32} {us : alloc.vec.Vec Std.U32} {rhss : alloc.vec.Vec Std.U32} {finalResult : (parse.Input × (alloc.vec.Vec Std.U32))},
    inductive.verify_rec_loop0_loop0 iter i v us rhss = ok finalResult → NamesCoherent i.env → NamesCoherent ((finalResult).1).env := by
  intro iter i v us
  revert iter i
  partial_induct inductive.verify_rec_loop0_loop0
  intro loop ih iter i rhss finalResult h hw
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
       all_goals rcases result with ⟨namesValue99, namesValue100⟩
       all_goals try dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact ih h (by name_assumption)

local instance inductive_verify_rec_loop0_names_coherentOrder30 : Lean.Order.CCPO (Str → Result (_root_.Sum ((core.result.Result Unit error_ast.Error) × parse.Input) ((core.result.Result Unit error_ast.Error) × parse.Input))) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_verify_rec_loop0_names_coherentOrder29 : Lean.Order.CCPO (Slice env.Rule → Str → Result (_root_.Sum ((core.result.Result Unit error_ast.Error) × parse.Input) ((core.result.Result Unit error_ast.Error) × parse.Input))) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_verify_rec_loop0_names_coherentOrder28 : Lean.Order.CCPO (Option (alloc.sync.Arc env.Identity) → Slice env.Rule → Str → Result (_root_.Sum ((core.result.Result Unit error_ast.Error) × parse.Input) ((core.result.Result Unit error_ast.Error) × parse.Input))) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_verify_rec_loop0_names_coherentOrder27 : Lean.Order.CCPO (Bool → Option (alloc.sync.Arc env.Identity) → Slice env.Rule → Str → Result (_root_.Sum ((core.result.Result Unit error_ast.Error) × parse.Input) ((core.result.Result Unit error_ast.Error) × parse.Input))) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_verify_rec_loop0_names_coherentOrder26 : Lean.Order.CCPO (Bool → Bool → Option (alloc.sync.Arc env.Identity) → Slice env.Rule → Str → Result (_root_.Sum ((core.result.Result Unit error_ast.Error) × parse.Input) ((core.result.Result Unit error_ast.Error) × parse.Input))) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_verify_rec_loop0_names_coherentOrder25 : Lean.Order.CCPO (Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Slice env.Rule → Str → Result (_root_.Sum ((core.result.Result Unit error_ast.Error) × parse.Input) ((core.result.Result Unit error_ast.Error) × parse.Input))) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_verify_rec_loop0_names_coherentOrder24 : Lean.Order.CCPO (Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Slice env.Rule → Str → Result (_root_.Sum ((core.result.Result Unit error_ast.Error) × parse.Input) ((core.result.Result Unit error_ast.Error) × parse.Input))) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_verify_rec_loop0_names_coherentOrder23 : Lean.Order.CCPO (alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Slice env.Rule → Str → Result (_root_.Sum ((core.result.Result Unit error_ast.Error) × parse.Input) ((core.result.Result Unit error_ast.Error) × parse.Input))) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_verify_rec_loop0_names_coherentOrder22 : Lean.Order.CCPO (Std.Usize → alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Slice env.Rule → Str → Result (_root_.Sum ((core.result.Result Unit error_ast.Error) × parse.Input) ((core.result.Result Unit error_ast.Error) × parse.Input))) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_verify_rec_loop0_names_coherentOrder21 : Lean.Order.CCPO (Std.Usize → Std.Usize → alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Slice env.Rule → Str → Result (_root_.Sum ((core.result.Result Unit error_ast.Error) × parse.Input) ((core.result.Result Unit error_ast.Error) × parse.Input))) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_verify_rec_loop0_names_coherentOrder20 : Lean.Order.CCPO (Std.Usize → Std.Usize → Std.Usize → alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Slice env.Rule → Str → Result (_root_.Sum ((core.result.Result Unit error_ast.Error) × parse.Input) ((core.result.Result Unit error_ast.Error) × parse.Input))) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_verify_rec_loop0_names_coherentOrder19 : Lean.Order.CCPO (Std.Usize → Std.Usize → Std.Usize → Std.Usize → alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Slice env.Rule → Str → Result (_root_.Sum ((core.result.Result Unit error_ast.Error) × parse.Input) ((core.result.Result Unit error_ast.Error) × parse.Input))) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_verify_rec_loop0_names_coherentOrder18 : Lean.Order.CCPO (Std.U32 → Std.Usize → Std.Usize → Std.Usize → Std.Usize → alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Slice env.Rule → Str → Result (_root_.Sum ((core.result.Result Unit error_ast.Error) × parse.Input) ((core.result.Result Unit error_ast.Error) × parse.Input))) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_verify_rec_loop0_names_coherentOrder17 : Lean.Order.CCPO (alloc.vec.Vec Std.U32 → Std.U32 → Std.Usize → Std.Usize → Std.Usize → Std.Usize → alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Slice env.Rule → Str → Result (_root_.Sum ((core.result.Result Unit error_ast.Error) × parse.Input) ((core.result.Result Unit error_ast.Error) × parse.Input))) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_verify_rec_loop0_names_coherentOrder16 : Lean.Order.CCPO (Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Std.Usize → Std.Usize → Std.Usize → Std.Usize → alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Slice env.Rule → Str → Result (_root_.Sum ((core.result.Result Unit error_ast.Error) × parse.Input) ((core.result.Result Unit error_ast.Error) × parse.Input))) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_verify_rec_loop0_names_coherentOrder15 : Lean.Order.CCPO (alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Std.Usize → Std.Usize → Std.Usize → Std.Usize → alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Slice env.Rule → Str → Result (_root_.Sum ((core.result.Result Unit error_ast.Error) × parse.Input) ((core.result.Result Unit error_ast.Error) × parse.Input))) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_verify_rec_loop0_names_coherentOrder14 : Lean.Order.CCPO (Option (alloc.sync.Arc env.Identity) → alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Std.Usize → Std.Usize → Std.Usize → Std.Usize → alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Slice env.Rule → Str → Result (_root_.Sum ((core.result.Result Unit error_ast.Error) × parse.Input) ((core.result.Result Unit error_ast.Error) × parse.Input))) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_verify_rec_loop0_names_coherentOrder13 : Lean.Order.CCPO (Bool → Option (alloc.sync.Arc env.Identity) → alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Std.Usize → Std.Usize → Std.Usize → Std.Usize → alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Slice env.Rule → Str → Result (_root_.Sum ((core.result.Result Unit error_ast.Error) × parse.Input) ((core.result.Result Unit error_ast.Error) × parse.Input))) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_verify_rec_loop0_names_coherentOrder12 : Lean.Order.CCPO (Bool → Bool → Option (alloc.sync.Arc env.Identity) → alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Std.Usize → Std.Usize → Std.Usize → Std.Usize → alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Slice env.Rule → Str → Result (_root_.Sum ((core.result.Result Unit error_ast.Error) × parse.Input) ((core.result.Result Unit error_ast.Error) × parse.Input))) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_verify_rec_loop0_names_coherentOrder11 : Lean.Order.CCPO (Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Std.Usize → Std.Usize → Std.Usize → Std.Usize → alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Slice env.Rule → Str → Result (_root_.Sum ((core.result.Result Unit error_ast.Error) × parse.Input) ((core.result.Result Unit error_ast.Error) × parse.Input))) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_verify_rec_loop0_names_coherentOrder10 : Lean.Order.CCPO (Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Std.Usize → Std.Usize → Std.Usize → Std.Usize → alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Slice env.Rule → Str → Result (_root_.Sum ((core.result.Result Unit error_ast.Error) × parse.Input) ((core.result.Result Unit error_ast.Error) × parse.Input))) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_verify_rec_loop0_names_coherentOrder9 : Lean.Order.CCPO (alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Std.Usize → Std.Usize → Std.Usize → Std.Usize → alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Slice env.Rule → Str → Result (_root_.Sum ((core.result.Result Unit error_ast.Error) × parse.Input) ((core.result.Result Unit error_ast.Error) × parse.Input))) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_verify_rec_loop0_names_coherentOrder8 : Lean.Order.CCPO (Std.Usize → alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Std.Usize → Std.Usize → Std.Usize → Std.Usize → alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Slice env.Rule → Str → Result (_root_.Sum ((core.result.Result Unit error_ast.Error) × parse.Input) ((core.result.Result Unit error_ast.Error) × parse.Input))) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_verify_rec_loop0_names_coherentOrder7 : Lean.Order.CCPO (Std.Usize → Std.Usize → alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Std.Usize → Std.Usize → Std.Usize → Std.Usize → alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Slice env.Rule → Str → Result (_root_.Sum ((core.result.Result Unit error_ast.Error) × parse.Input) ((core.result.Result Unit error_ast.Error) × parse.Input))) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_verify_rec_loop0_names_coherentOrder6 : Lean.Order.CCPO (Std.Usize → Std.Usize → Std.Usize → alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Std.Usize → Std.Usize → Std.Usize → Std.Usize → alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Slice env.Rule → Str → Result (_root_.Sum ((core.result.Result Unit error_ast.Error) × parse.Input) ((core.result.Result Unit error_ast.Error) × parse.Input))) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_verify_rec_loop0_names_coherentOrder5 : Lean.Order.CCPO (Std.Usize → Std.Usize → Std.Usize → Std.Usize → alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Std.Usize → Std.Usize → Std.Usize → Std.Usize → alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Slice env.Rule → Str → Result (_root_.Sum ((core.result.Result Unit error_ast.Error) × parse.Input) ((core.result.Result Unit error_ast.Error) × parse.Input))) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_verify_rec_loop0_names_coherentOrder4 : Lean.Order.CCPO (Std.U32 → Std.Usize → Std.Usize → Std.Usize → Std.Usize → alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Std.Usize → Std.Usize → Std.Usize → Std.Usize → alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Slice env.Rule → Str → Result (_root_.Sum ((core.result.Result Unit error_ast.Error) × parse.Input) ((core.result.Result Unit error_ast.Error) × parse.Input))) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_verify_rec_loop0_names_coherentOrder3 : Lean.Order.CCPO (alloc.vec.Vec Std.U32 → Std.U32 → Std.Usize → Std.Usize → Std.Usize → Std.Usize → alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Std.Usize → Std.Usize → Std.Usize → Std.Usize → alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Slice env.Rule → Str → Result (_root_.Sum ((core.result.Result Unit error_ast.Error) × parse.Input) ((core.result.Result Unit error_ast.Error) × parse.Input))) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_verify_rec_loop0_names_coherentOrder2 : Lean.Order.CCPO (Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Std.Usize → Std.Usize → Std.Usize → Std.Usize → alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Std.Usize → Std.Usize → Std.Usize → Std.Usize → alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Slice env.Rule → Str → Result (_root_.Sum ((core.result.Result Unit error_ast.Error) × parse.Input) ((core.result.Result Unit error_ast.Error) × parse.Input))) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_verify_rec_loop0_names_coherentOrder1 : Lean.Order.CCPO (parse.Input → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Std.Usize → Std.Usize → Std.Usize → Std.Usize → alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Std.Usize → Std.Usize → Std.Usize → Std.Usize → alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Slice env.Rule → Str → Result (_root_.Sum ((core.result.Result Unit error_ast.Error) × parse.Input) ((core.result.Result Unit error_ast.Error) × parse.Input))) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
local instance inductive_verify_rec_loop0_names_coherentOrder0 : Lean.Order.CCPO (core.iter.adapters.zip.Zip (core.slice.iter.Iter env.Rule) (core.slice.iter.Iter env.Rule) → parse.Input → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Std.Usize → Std.Usize → Std.Usize → Std.Usize → alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 → Std.Usize → Std.Usize → Std.Usize → Std.Usize → alloc.vec.Vec env.Rule → Bool → Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → Slice env.Rule → Str → Result (_root_.Sum ((core.result.Result Unit error_ast.Error) × parse.Input) ((core.result.Result Unit error_ast.Error) × parse.Input))) := @Lean.Order.instCCPOPi _ _ (fun _ => inferInstance)
/-- Returning `inductive.verify_rec_loop0` executions preserve canonical structural names. -/
theorem inductive_verify_rec_loop0_names_coherent : ∀ {iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter env.Rule) (core.slice.iter.Iter env.Rule)} {input : parse.Input} {i : Std.U32} {v : alloc.vec.Vec Std.U32} {i1 : Std.U32} {ap : Std.Usize} {ai : Std.Usize} {am : Std.Usize} {an : Std.Usize} {rules : alloc.vec.Vec env.Rule} {ak : Bool} {i2 : Std.U32} {b : Bool} {b1 : Bool} {o : Option (alloc.sync.Arc env.Identity)} {v1 : alloc.vec.Vec Std.U32} {i3 : Std.U32} {v2 : alloc.vec.Vec Std.U32} {i4 : Std.U32} {ep : Std.Usize} {ei : Std.Usize} {em : Std.Usize} {en : Std.Usize} {er : alloc.vec.Vec env.Rule} {ek : Bool} {i5 : Std.U32} {b2 : Bool} {b3 : Bool} {o1 : Option (alloc.sync.Arc env.Identity)} {s : Slice env.Rule} {s1 : Str} {finalResult : (_root_.Sum ((core.result.Result Unit error_ast.Error) × parse.Input) ((core.result.Result Unit error_ast.Error) × parse.Input))},
    inductive.verify_rec_loop0 iter input i v i1 ap ai am an rules ak i2 b b1 o v1 i3 v2 i4 ep ei em en er ek i5 b2 b3 o1 s s1 = ok finalResult → NamesCoherent input.env → (match finalResult with | .inl left => NamesCoherent ((left).2).env | .inr right => NamesCoherent ((right).2).env) := by
  partial_induct inductive.verify_rec_loop0
  intro loop ih iter input i v i1 ap ai am an rules ak i2 b b1 o v1 i3 v2 i4 ep ei em en er ek i5 b2 b3 o1 s s1 finalResult h hw
  dsimp! only at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h inductive.verify_rec_loop0_loop0
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_verify_rec_loop0_loop0_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue101, namesValue102⟩
       try dsimp only at hf)
    | (guard_cursor_bind h
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       first
       | have hf := ih hr (by name_assumption)
       all_goals rcases result with (⟨namesValue103, namesValue104⟩ | ⟨namesValue105, namesValue106⟩)
       all_goals try dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact ih h (by name_assumption)
  | exact inductive_verify_rec_loop0_loop0_names_coherent h (by name_assumption)

/-- Returning `inductive.verify_rec` executions preserve canonical structural names. -/
theorem inductive_verify_rec_names_coherent : ∀ {input : parse.Input} {actual : inductive.Rec} {generated : Slice env.Decl} {names : Slice Std.U32} {finalResult : ((core.result.Result Unit error_ast.Error) × parse.Input)},
    inductive.verify_rec input actual generated names = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro input actual generated names finalResult h hw
  unfold inductive.verify_rec at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h inductive.verify_rec_loop0
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_verify_rec_loop0_names_coherent hr (by name_assumption)
       rcases result with (⟨namesValue107, namesValue108⟩ | ⟨namesValue109, namesValue110⟩)
       try dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact inductive_verify_rec_loop0_names_coherent h (by name_assumption)

/-- Returning `inductive.declare_supplied_loop` executions preserve canonical structural names. -/
theorem inductive_declare_supplied_loop_names_coherent : ∀ {generated : Slice env.Decl} {iter : core.slice.iter.Iter inductive.Rec} {input : parse.Input} {finalResult : parse.Input},
    inductive.declare_supplied_loop generated iter input = ok finalResult → NamesCoherent input.env → NamesCoherent (finalResult).env := by
  intro generated
  partial_induct inductive.declare_supplied_loop
  intro loop ih iter input finalResult h hw
  dsimp! only at h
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
       rcases result with ⟨namesValue111, namesValue112⟩
       try dsimp only at hf)
    | (guard_cursor_bind h
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       first
       | have hf := ih hr (by name_assumption)
       all_goals rcases result with namesValue113
       all_goals try dsimp only at hf)
    | (guard_cursor_call h inductive.replace
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_replace_names_coherent hr (by name_assumption))
    | (guard_cursor_call h inductive.install_rules
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_install_rules_names_coherent hr (by name_assumption))
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact ih h (by name_assumption)
  | exact inductive_declare_names_coherent h (by name_assumption)

/-- Returning `inductive.declare_supplied` executions preserve canonical structural names. -/
theorem inductive_declare_supplied_names_coherent : ∀ {input : parse.Input} {recs : Slice inductive.Rec} {generated : Slice env.Decl} {finalResult : parse.Input},
    inductive.declare_supplied input recs generated = ok finalResult → NamesCoherent input.env → NamesCoherent (finalResult).env := by
  intro input recs generated finalResult h hw
  unfold inductive.declare_supplied at h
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
       rcases result with ⟨namesValue114, namesValue115⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.declare_supplied_loop
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_declare_supplied_loop_names_coherent hr (by name_assumption)
       rcases result with namesValue116
       try dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact inductive_declare_names_coherent h (by name_assumption)
  | exact inductive_declare_supplied_loop_names_coherent h (by name_assumption)

/-- Returning `inductive.verify_recs_loop0` executions preserve canonical structural names. -/
theorem inductive_verify_recs_loop0_names_coherent : ∀ {generated : Slice env.Decl} {names : Slice Std.U32} {iter : core.slice.iter.Iter inductive.Rec} {input : parse.Input} {finalResult : (_root_.Sum parse.Input ((core.result.Result Unit error_ast.Error) ×
    parse.Input))},
    inductive.verify_recs_loop0 generated names iter input = ok finalResult → NamesCoherent input.env → (match finalResult with | .inl left => NamesCoherent (left).env | .inr right => NamesCoherent ((right).2).env) := by
  intro generated names
  partial_induct inductive.verify_recs_loop0
  intro loop ih iter input finalResult h hw
  dsimp! only at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h inductive.verify_rec
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_verify_rec_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue117, namesValue118⟩
       try dsimp only at hf)
    | (guard_cursor_bind h
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       first
       | have hf := ih hr (by name_assumption)
       all_goals rcases result with (namesValue119 | ⟨namesValue120, namesValue121⟩)
       all_goals try dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact ih h (by name_assumption)
  | exact inductive_verify_rec_names_coherent h (by name_assumption)

/-- Returning `inductive.verify_recs` executions preserve canonical structural names. -/
theorem inductive_verify_recs_names_coherent : ∀ {input : parse.Input} {recs : Slice inductive.Rec} {generated : Slice env.Decl} {names : Slice Std.U32} {finalResult : ((core.result.Result Unit error_ast.Error) × parse.Input)},
    inductive.verify_recs input recs generated names = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro input recs generated names finalResult h hw
  unfold inductive.verify_recs at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨guard, guarded, h⟩ := bind_eq_ok h
  cases guard with
  | Err error => cases Result.ok_injective h; exact hw
  | Ok unit =>
    obtain ⟨iter, iteration, h⟩ := bind_eq_ok h
    obtain ⟨out, verified, h⟩ := bind_eq_ok h
    have checkedNames := inductive_verify_recs_loop0_names_coherent verified hw
    cases out with
    | inr result => cases Result.ok_injective h; exact checkedNames
    | inl checked =>
      dsimp only at h checkedNames
      obtain ⟨installed, installation, h⟩ := bind_eq_ok h
      have installedNames := inductive_declare_supplied_names_coherent installation checkedNames
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact installedNames.congr rfl rfl (fun _ => rfl) (fun _ => rfl)

/-- Returning `inductive.validate_all_loop` executions preserve canonical structural names. -/
theorem inductive_validate_all_loop_names_coherent : ∀ {iter : std.collections.hash.set.IntoIter Std.U32 alloc.alloc.Global} {input : parse.Input} {finalResult : ((core.result.Result Unit error_ast.Error) × parse.Input)},
    inductive.validate_all_loop iter input = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  partial_induct inductive.validate_all_loop
  intro loop ih iter input finalResult h hw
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
       all_goals rcases result with ⟨namesValue130, namesValue131⟩
       all_goals try dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact ih h (by name_assumption)

/-- Returning `inductive.validate_all` executions preserve canonical structural names. -/
theorem inductive_validate_all_names_coherent : ∀ {input : parse.Input} {used : std.collections.hash.set.HashSet Std.U32 rustc_hash.FxBuildHasher
  alloc.alloc.Global} {finalResult : ((core.result.Result Unit error_ast.Error) × parse.Input)},
    inductive.validate_all input used = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro input used finalResult h hw
  unfold inductive.validate_all at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h inductive.validate_all_loop
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_validate_all_loop_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue132, namesValue133⟩
       try dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact inductive_validate_all_loop_names_coherent h (by name_assumption)

/-- Returning `inductive.reserved_recursor_names_loop` executions preserve canonical structural names. -/
theorem inductive_reserved_recursor_names_loop_names_coherent : ∀ {iter : core.slice.iter.Iter Std.U32} {input : parse.Input} {recnames : alloc.vec.Vec Std.U32} {finalResult : ((alloc.vec.Vec Std.U32) × parse.Input)},
    inductive.reserved_recursor_names_loop iter input recnames = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  partial_induct inductive.reserved_recursor_names_loop
  intro loop ih iter input recnames finalResult h hw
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
       rcases result with ⟨namesValue134, namesValue135⟩
       try dsimp only at hf)
    | (guard_cursor_bind h
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       first
       | have hf := ih hr (by name_assumption)
       all_goals rcases result with ⟨namesValue136, namesValue137⟩
       all_goals try dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact ih h (by name_assumption)

/-- Returning `inductive.reserved_recursor_names` executions preserve canonical structural names. -/
theorem inductive_reserved_recursor_names_names_coherent : ∀ {input : parse.Input} {names : Slice Std.U32} {finalResult : ((alloc.vec.Vec Std.U32) × parse.Input)},
    inductive.reserved_recursor_names input names = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro input names finalResult h hw
  unfold inductive.reserved_recursor_names at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h inductive.reserved_recursor_names_loop
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_reserved_recursor_names_loop_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue138, namesValue139⟩
       try dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact inductive_reserved_recursor_names_loop_names_coherent h (by name_assumption)

/-- Returning `inductive.read_rec` executions preserve canonical structural names. -/
theorem inductive_read_rec_names_coherent : ∀ {input : parse.Input} {r : json.Value} {finalResult : ((core.result.Result inductive.Rec error_ast.Error) × parse.Input)},
    inductive.read_rec input r = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro input r finalResult h hw
  unfold inductive.read_rec at h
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

/-- Returning `inductive.read_recs_loop` executions preserve canonical structural names. -/
theorem inductive_read_recs_loop_names_coherent : ∀ {iter : json.Elements} {input : parse.Input} {recs : alloc.vec.Vec inductive.Rec} {finalResult : (_root_.Sum (parse.Input × (alloc.vec.Vec inductive.Rec) ×
    json.Elements) ((core.result.Result (alloc.vec.Vec inductive.Rec)
    error_ast.Error) × parse.Input))},
    inductive.read_recs_loop iter input recs = ok finalResult → NamesCoherent input.env → (match finalResult with | .inl left => NamesCoherent ((left).1).env | .inr right => NamesCoherent ((right).2).env) := by
  partial_induct inductive.read_recs_loop
  intro loop ih iter input recs finalResult h hw
  dsimp! only at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h inductive.read_rec
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_read_rec_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue140, namesValue141⟩
       try dsimp only at hf)
    | (guard_cursor_bind h
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       first
       | have hf := ih hr (by name_assumption)
       all_goals rcases result with (⟨namesValue142, ⟨namesValue143, namesValue144⟩⟩ | ⟨namesValue145, namesValue146⟩)
       all_goals try dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact ih h (by name_assumption)
  | exact inductive_read_rec_names_coherent h (by name_assumption)

/-- Returning `inductive.read_recs` executions preserve canonical structural names. -/
theorem inductive_read_recs_names_coherent : ∀ {input : parse.Input} {records : json.Value} {finalResult : ((core.result.Result (alloc.vec.Vec inductive.Rec) error_ast.Error) ×
    parse.Input)},
    inductive.read_recs input records = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro input records finalResult h hw
  unfold inductive.read_recs at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h inductive.read_rec
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_read_rec_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue147, namesValue148⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.read_recs_loop
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_read_recs_loop_names_coherent hr (by name_assumption)
       rcases result with (⟨namesValue149, ⟨namesValue150, namesValue151⟩⟩ | ⟨namesValue152, namesValue153⟩)
       try dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact inductive_read_rec_names_coherent h (by name_assumption)
  | exact inductive_read_recs_loop_names_coherent h (by name_assumption)

/-- Returning `inductive.read_ctors` executions preserve canonical structural names. -/
theorem inductive_read_ctors_names_coherent : ∀ {input : parse.Input} {records : json.Value} {finalResult : ((core.result.Result (alloc.vec.Vec inductive.Ctor) error_ast.Error) ×
    parse.Input)},
    inductive.read_ctors input records = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro input records finalResult h hw
  unfold inductive.read_ctors at h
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

/-- Returning `inductive.read_inds` executions preserve canonical structural names. -/
theorem inductive_read_inds_names_coherent : ∀ {input : parse.Input} {types : json.Value} {finalResult : ((core.result.Result (alloc.vec.Vec inductive.Ind) error_ast.Error) ×
    parse.Input)},
    inductive.read_inds input types = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro input types finalResult h hw
  unfold inductive.read_inds at h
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

/-- Installing computed inductive metadata preserves the canonical name tables. -/
theorem inductive_install_inductive_metadata_loop_names_coherent
    (recursive reflexive : Bool) (nested : Usize) :
    ∀ iter before after,
      inductive.install_inductive_metadata_loop iter before recursive reflexive nested = ok after →
      NamesCoherent before.env → NamesCoherent after.env := by
  partial_induct inductive.install_inductive_metadata_loop
  intro rec ih iter before after h hw
  dsimp only at h
  repeat' (first
    | (guard_cursor_call h inductive.replace
       obtain ⟨middle, replaced, h⟩ := bind_eq_ok h
       have coherent := inductive_replace_names_coherent replaced (by name_assumption))
    | dependency_step h)
  all_goals first
  | exact ih _ _ _ h (by name_assumption)
  | (cases Result.ok_injective h; name_finish)

/-- The public metadata installer retains canonical names in both declaration paths. -/
theorem inductive_install_inductive_metadata_names_coherent {before inds recursive reflexive nested after}
    (h : inductive.install_inductive_metadata before inds recursive reflexive nested = ok after)
    (hw : NamesCoherent before.env) : NamesCoherent after.env := by
  unfold inductive.install_inductive_metadata at h
  obtain ⟨iter, iteration, h⟩ := bind_eq_ok h
  exact inductive_install_inductive_metadata_loop_names_coherent recursive reflexive nested _ _ _ h hw

/-- Checking and installing a parsed or typed inductive block preserves canonical names. -/
theorem inductive_check_block_names_coherent {input inds ctors header records finalResult}
    (h : inductive.check_block input inds ctors header records = ok finalResult)
    (hw : NamesCoherent input.env) : NamesCoherent finalResult.2.env := by
  unfold inductive.check_block at h
  repeat' (first
    | (guard_cursor_call h inductive.reserved_recursor_names
       obtain ⟨⟨names, middle⟩, called, h⟩ := bind_eq_ok h
       have coherent := inductive_reserved_recursor_names_names_coherent called (by name_assumption))
    | (guard_cursor_call h inductive.generate_nested
       obtain ⟨⟨verdict, middle⟩, called, h⟩ := bind_eq_ok h
       have coherent := inductive_generate_nested_names_coherent called (by name_assumption))
    | (guard_cursor_call h inductive.verify_recs
       obtain ⟨⟨verdict, middle⟩, called, h⟩ := bind_eq_ok h
       have coherent := inductive_verify_recs_names_coherent called (by name_assumption))
    | (guard_cursor_call h inductive.install_inductive_metadata
       obtain ⟨middle, called, h⟩ := bind_eq_ok h
       have coherent := inductive_install_inductive_metadata_names_coherent called (by name_assumption))
    | dependency_step h)
  all_goals first
  | (cases Result.ok_injective h; name_finish)
  | exact inductive_validate_all_names_coherent h (by name_assumption)

/-- Preparing an inductive header changes term storage while retaining canonical names. -/
theorem inductive_block_header_names_coherent {input inds finalResult}
    (h : inductive.block_header input inds = ok finalResult)
    (hw : NamesCoherent input.env) : NamesCoherent finalResult.2.env := by
  unfold inductive.block_header at h
  repeat' dependency_step h
  all_goals
    cases Result.ok_injective h
    name_finish

/-- Returning `inductive.add` executions preserve canonical structural names. -/
theorem inductive_add_names_coherent : ∀ {input : parse.Input} {v : json.Value} {finalResult : ((core.result.Result Unit error_ast.Error) × parse.Input)},
    inductive.add input v = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro input v finalResult h hw
  unfold inductive.add at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨text, hr, h⟩ := step
       have hs := str_of_string_reads hr
       have hs' : StrReadable text := ⟨_,hs⟩)
    | (guard_cursor_call h inductive.generate
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_generate_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue154, namesValue155⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.generate_nested
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_generate_nested_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue156, namesValue157⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.verify_rec
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_verify_rec_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue158, namesValue159⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.verify_recs
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_verify_recs_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue160, namesValue161⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.validate_all
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_validate_all_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue162, namesValue163⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.reserved_recursor_names
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_reserved_recursor_names_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue164, namesValue165⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.read_rec
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_read_rec_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue166, namesValue167⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.read_recs
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_read_recs_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue168, namesValue169⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.read_ctors
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_read_ctors_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue170, namesValue171⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.read_inds
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := inductive_read_inds_names_coherent hr (by name_assumption)
       rcases result with ⟨namesValue172, namesValue173⟩
       try dsimp only at hf)
    | (guard_cursor_call h inductive.block_header
       obtain ⟨⟨verdict, middle⟩, called, h⟩ := bind_eq_ok h
       have coherent := inductive_block_header_names_coherent called (by name_assumption))
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)
  | exact inductive_generate_names_coherent h (by name_assumption)
  | exact inductive_generate_nested_names_coherent h (by name_assumption)
  | exact inductive_verify_rec_names_coherent h (by name_assumption)
  | exact inductive_verify_recs_names_coherent h (by name_assumption)
  | exact inductive_validate_all_names_coherent h (by name_assumption)
  | exact inductive_reserved_recursor_names_names_coherent h (by name_assumption)
  | exact inductive_read_rec_names_coherent h (by name_assumption)
  | exact inductive_read_recs_names_coherent h (by name_assumption)
  | exact inductive_read_ctors_names_coherent h (by name_assumption)
  | exact inductive_read_inds_names_coherent h (by name_assumption)
  | exact inductive_check_block_names_coherent h (by name_assumption)

/-- Quotient declaration installation preserves canonical structural names. -/
theorem quotient_declare_names_coherent : ∀ {input : parse.Input} {d : env.Decl} {kind : Str} {finalResult : ((core.result.Result Unit error_ast.Error) × parse.Input)},
    quotient.declare input d kind = ok finalResult → NamesCoherent input.env → NamesCoherent ((finalResult).2).env := by
  intro input d kind finalResult h hw
  unfold quotient.declare at h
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
       rcases result with ⟨namesValue174, namesValue175⟩
       try dsimp only at hf)
    | (guard_cursor_call h env.Environment.insert
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hr, h⟩ := step
       have hf := environment_insert_names_coherent (by name_assumption) hr
       rcases result with ⟨namesValue176, namesValue177⟩
       try dsimp only at hf)
    | dependency_step h)
  all_goals first
  | (have hm := congrArg Result.match (by assumption : Result.fail _ = ok _); simp only [Result.match.fail, Result.match.ok, reduceCtorEq] at hm; done)
  | (cases Result.ok_injective h; name_finish)

/-- The JSON quotient wrapper retains the shared installer's canonical names. -/
theorem quotient_add_names_coherent {input v finalResult}
    (h : quotient.add input v = ok finalResult) (hw : NamesCoherent input.env) :
    NamesCoherent finalResult.2.env := by
  unfold quotient.add at h
  repeat' dependency_step h
  all_goals first
  | (cases Result.ok_injective h; name_finish)
  | exact quotient_declare_names_coherent h (by name_assumption)

end
end Kernel.Proof.Reader
