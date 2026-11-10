import Proof.Inductive.NameTransformFrame

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

set_option maxRecDepth 4096
set_option synthInstance.maxSize 2147483648
set_option maxHeartbeats 2000000

/-- Closing nested parameter binders retains the parser's declaration environment. -/
theorem nested_bind_environment {nested before handle lambda result after}
    (h : inductive.Nested.bind nested before handle lambda = ok (result, after)) :
    after.env = before.env := by
  unfold inductive.Nested.bind at h
  repeat' dependency_step h
  all_goals cases Result.ok_injective h; rfl

/-- Parameter instantiation changes only syntax and preserves the environment on both Rust verdicts. -/
theorem nested_instantiate_params_loop_environment :
    ∀ params before handle result after,
      inductive.Nested.instantiate_params_loop params before handle = ok (result, after) →
      after.env = before.env := by
  partial_induct inductive.Nested.instantiate_params_loop
  intro rec ih params before handle result after h
  dsimp only at h
  repeat' dependency_step h
  all_goals first
  | (have tail := ih _ _ _ _ _ h; exact tail)
  | (cases Result.ok_injective h; rfl)

/-- Public nested parameter instantiation retains every declaration and structural name. -/
theorem nested_instantiate_params_environment {nested before handle params result after}
    (h : inductive.Nested.instantiate_params nested before handle params = ok (result, after)) :
    after.env = before.env := by
  unfold inductive.Nested.instantiate_params at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact nested_instantiate_params_loop_environment _ _ _ _ _ h

/-- Building an auxiliary constructor allocates its renamed structural name and syntax without installing declarations. -/
theorem add_auxiliary_ctor_declarations {nested before j aux index ctor us params result next after}
    (h : inductive.Nested.add_auxiliary_ctor nested before j aux index ctor us params = ok (result, next, after)) :
    after.env.decls = before.env.decls := by
  unfold inductive.Nested.add_auxiliary_ctor at h
  repeat' (first
    | (guard_cursor_call h env.Environment.replace_prefix
       obtain ⟨⟨_, middle⟩, call, h⟩ := bind_eq_ok h
       have frame := replace_prefix_declarations _ _ _ _ _ _ call)
    | (guard_cursor_call h inductive.Nested.instantiate_params
       obtain ⟨⟨_, middle⟩, call, h⟩ := bind_eq_ok h
       have frame := nested_instantiate_params_environment call)
    | (guard_cursor_call h inductive.Nested.bind
       obtain ⟨⟨_, middle⟩, call, h⟩ := bind_eq_ok h
       have frame := nested_bind_environment call)
    | dependency_step h)
  all_goals cases Result.ok_injective h; simp_all only

/-- Auxiliary-name search changes only structural-name storage, including collision retries. -/
theorem auxiliary_name_loop_declarations (j : U32) :
    ∀ nested before result next after,
      inductive.Nested.auxiliary_name_loop nested before j = ok (result, next, after) →
      after.env.decls = before.env.decls := by
  partial_induct inductive.Nested.auxiliary_name_loop
  intro rec ih nested before result next after h
  dsimp only at h
  repeat' (first
    | (guard_cursor_call h env.Environment.name
       obtain ⟨⟨_, middle⟩, call, h⟩ := bind_eq_ok h
       have frame := name_declarations call)
    | (guard_cursor_call h env.Environment.replace_prefix
       obtain ⟨⟨_, middle⟩, call, h⟩ := bind_eq_ok h
       have frame := replace_prefix_declarations _ _ _ _ _ _ call)
    | (guard_cursor_call h env.Environment.append_after
       obtain ⟨⟨_, middle⟩, call, h⟩ := bind_eq_ok h
       have frame := append_after_declarations call)
    | dependency_step h)
  all_goals first
  | (have tail := ih _ _ _ _ _ h; simp_all only)
  | (cases Result.ok_injective h; simp_all only)

/-- Naming an auxiliary preserves all declaration bindings. -/
theorem auxiliary_name_declarations {nested before j result next after}
    (h : inductive.Nested.auxiliary_name nested before j = ok (result, next, after)) :
    after.env.decls = before.env.decls :=
  auxiliary_name_loop_declarations _ _ _ _ _ _ h

/-- The constructor-collection loop preserves declarations on normal completion and early error. -/
theorem add_auxiliary_loop_declarations (us params : Slice U32) (j aux : U32) :
    ∀ iter nested before constructors out,
      inductive.Nested.add_auxiliary_loop us params iter nested before j aux constructors = ok out →
      (match out with | .inl (_, after, _) => after.env.decls | .inr (_, _, after) => after.env.decls) =
        before.env.decls := by
  partial_induct inductive.Nested.add_auxiliary_loop
  intro rec ih iter nested before constructors out h
  dsimp only at h
  obtain ⟨⟨item, next⟩, _, h⟩ := bind_eq_ok h
  cases item with
  | none => cases Result.ok_injective h; rfl
  | some pair =>
    obtain ⟨⟨result, nested', middle⟩, call, h⟩ := bind_eq_ok h
    have frame := add_auxiliary_ctor_declarations call
    cases result with
    | Err error => cases Result.ok_injective h; exact frame
    | Ok handle =>
      obtain ⟨pushed, _, h⟩ := bind_eq_ok h
      exact (ih _ _ _ _ _ h).trans frame

/-- Creating an auxiliary former and its constructor records allocates names and syntax without inserting declarations. -/
theorem add_auxiliary_declarations {nested before j us params result next after}
    (h : inductive.Nested.add_auxiliary nested before j us params = ok (result, next, after)) :
    after.env.decls = before.env.decls := by
  unfold inductive.Nested.add_auxiliary at h
  repeat' (first
    | (guard_cursor_call h inductive.Nested.auxiliary_name
       obtain ⟨⟨_, _, middle⟩, call, h⟩ := bind_eq_ok h
       have frame := auxiliary_name_declarations call)
    | (guard_cursor_call h inductive.Nested.instantiate_params
       obtain ⟨⟨_, middle⟩, call, h⟩ := bind_eq_ok h
       have frame := nested_instantiate_params_environment call)
    | (guard_cursor_call h inductive.Nested.bind
       obtain ⟨⟨_, middle⟩, call, h⟩ := bind_eq_ok h
       have frame := nested_bind_environment call)
    | (guard_cursor_call h inductive.Nested.add_auxiliary_loop
       obtain ⟨out, call, h⟩ := bind_eq_ok h
       have frame := add_auxiliary_loop_declarations _ _ _ _ _ _ _ _ _ call
       cases out <;> dsimp only at frame)
    | dependency_step h)
  all_goals cases Result.ok_injective h; simp_all only

/-- Expanding all members of a nested container's mutual group allocates auxiliary records without changing installed declarations. -/
theorem replace_uncached_loop_declarations :
    ∀ nested before e f args n n1 us d params index v flag reflexive nestedCount all declName ps type unsafe_ partial_ identity np nestedTerm result iter verdict next after,
      inductive.Nested.replace_uncached_loop nested before e f args n n1 us d params index v flag reflexive nestedCount all declName ps type unsafe_ partial_ identity np nestedTerm result iter = ok (verdict, next, after) →
      after.env.decls = before.env.decls := by
  partial_induct inductive.Nested.replace_uncached_loop
  intro rec ih nested before e f args n n1 us d params index v flag reflexive nestedCount all declName ps type unsafe_ partial_ identity np nestedTerm result iter verdict next after h
  dsimp only at h
  repeat' (first
    | (guard_cursor_call h inductive.Nested.add_auxiliary
       obtain ⟨⟨_, _, middle⟩, call, h⟩ := bind_eq_ok h
       have frame := add_auxiliary_declarations call)
    | dependency_step h)
  all_goals first
  | (have tail := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; simp_all only)
  | (cases Result.ok_injective h; simp_all only)

/-- The mutually recursive nested-expression replacement and its memo preserve every installed declaration on all return paths. -/
theorem nested_replace_declarations :
    ∀ nested before term result next after,
      inductive.Nested.replace nested before term = ok (result, next, after) →
      after.env.decls = before.env.decls := by
  apply inductive.Nested.replace.fixpoint_induct
    (motive_1 := fun callback => ∀ nested before term result next after,
      callback nested before term = ok (result, next, after) → after.env.decls = before.env.decls)
    (motive_2 := fun callback => ∀ nested before term result next after,
      callback nested before term = ok (result, next, after) → after.env.decls = before.env.decls)
  · admissible_ok_imp
  · admissible_ok_imp
  · intro callback ih nested before term result next after h
    dsimp only at h
    repeat' (first
      | (guard_cursor_bind h
         obtain ⟨⟨_, _, middle⟩, call, h⟩ := bind_eq_ok h
         have frame := ih _ _ _ _ _ _ call)
      | dependency_step h)
    all_goals cases Result.ok_injective h; simp_all only
  · intro callback ih nested before term result next after h
    dsimp only at h
    repeat' (first
      | (guard_cursor_call h inductive.Nested.replace_uncached_loop
         obtain ⟨⟨_, _, middle⟩, call, h⟩ := bind_eq_ok h
         have frame := replace_uncached_loop_declarations _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ call)
      | (guard_cursor_bind h
         obtain ⟨⟨_, _, middle⟩, call, h⟩ := bind_eq_ok h
         have frame := ih _ _ _ _ _ _ call)
      | dependency_step h)
    all_goals cases Result.ok_injective h; simp_all only

/-- Replacing constructor signatures, including all newly appended auxiliary constructors, retains the declaration map. -/
theorem replace_ctors_loop_declarations :
    ∀ nested before index result next after,
      inductive.Nested.replace_ctors_loop nested before index = ok (result, next, after) →
      after.env.decls = before.env.decls := by
  partial_induct inductive.Nested.replace_ctors_loop
  intro rec ih nested before index result next after h
  dsimp only at h
  repeat' (first
    | (guard_cursor_call h inductive.Nested.instantiate_params
       obtain ⟨⟨_, middle⟩, call, h⟩ := bind_eq_ok h
       have frame := nested_instantiate_params_environment call)
    | (guard_cursor_call h inductive.Nested.replace
       obtain ⟨⟨_, _, middle⟩, call, h⟩ := bind_eq_ok h
       have frame := nested_replace_declarations _ _ _ _ _ _ call)
    | (guard_cursor_call h inductive.Nested.bind
       obtain ⟨⟨_, middle⟩, call, h⟩ := bind_eq_ok h
       have frame := nested_bind_environment call)
    | dependency_step h)
  all_goals first
  | (have tail := ih _ _ _ _ _ _ h; simp_all only)
  | (cases Result.ok_injective h; simp_all only)

/-- Public nested-constructor expansion preserves all installed declarations. -/
theorem replace_ctors_declarations {nested before result next after}
    (h : inductive.Nested.replace_ctors nested before = ok (result, next, after)) :
    after.env.decls = before.env.decls :=
  replace_ctors_loop_declarations _ _ _ _ _ _ h

/-- Initial nested-block preparation retains the exact declaration environment. -/
theorem nested_new_environment {before inds ctors result after}
    (h : inductive.Nested.new before inds ctors = ok (result, after)) :
    after.env = before.env := by
  unfold inductive.Nested.new at h
  repeat' dependency_step h
  all_goals cases Result.ok_injective h; rfl

/-- Choosing names for auxiliary recursors changes structural names but preserves declarations, including collision errors. -/
theorem nested_recursor_names_loop_declarations (inds : Slice inductive.Ind) :
    ∀ iter before auxiliaryNames recmap result after,
      inductive.Nested.recursor_names_loop inds iter before auxiliaryNames recmap = ok (result, after) →
      after.env.decls = before.env.decls := by
  partial_induct inductive.Nested.recursor_names_loop
  intro rec ih iter before auxiliaryNames recmap result after h
  dsimp only at h
  repeat' (first
    | (guard_cursor_call h env.Environment.str_name
       obtain ⟨⟨_, middle⟩, call, h⟩ := bind_eq_ok h
       have frame := str_name_declarations call)
    | dependency_step h)
  all_goals first
  | (have tail := ih _ _ _ _ _ _ h; simp_all only)
  | (cases Result.ok_injective h; simp_all only)

/-- The public auxiliary-recursor naming phase preserves the complete declaration map. -/
theorem nested_recursor_names_declarations {nested before inds recnames result after}
    (h : inductive.Nested.recursor_names nested before inds recnames = ok (result, after)) :
    after.env.decls = before.env.decls := by
  unfold inductive.Nested.recursor_names at h
  iterate 4 obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact nested_recursor_names_loop_declarations _ _ _ _ _ _ _ h

end Kernel.Proof.Inductive
