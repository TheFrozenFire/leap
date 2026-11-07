import Proof.Inductive.NameDeclarationFrame

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Interning a numeric name component preserves every declaration binding. -/
theorem num_name_declarations {before after parent part resultName}
    (h : env.Environment.num_name before parent part = ok (resultName, after)) :
    after.decls = before.decls := by
  unfold env.Environment.num_name at h
  exact intern_name_declarations h

/-- Replacing a structural name prefix preserves declarations on every return, including an absent prefix. -/
theorem replace_prefix_declarations (before : env.Environment) (old new : U32) :
    ∀ input resultName after,
      env.Environment.replace_prefix before input old new = ok (resultName, after) →
      after.decls = before.decls := by
  partial_induct env.Environment.replace_prefix
  intro rec ih input resultName after h
  dsimp only at h
  repeat' (first
    | (guard_cursor_call h env.Environment.str_name
       obtain ⟨⟨_, middle⟩, call, h⟩ := bind_eq_ok h
       have frame := str_name_declarations call)
    | (guard_cursor_call h env.Environment.num_name
       obtain ⟨⟨_, middle⟩, call, h⟩ := bind_eq_ok h
       have frame := num_name_declarations call)
    | (guard_cursor_bind h
       obtain ⟨⟨found, middle⟩, call, h⟩ := bind_eq_ok h
       have frame := ih _ _ _ call
       cases found)
    | dependency_step h)
  all_goals cases Result.ok_injective h; simp_all only

/-- Appending a textual suffix changes no declaration binding. -/
theorem append_after_declarations {before after input suffix resultName}
    (h : env.Environment.append_after before input suffix = ok (resultName, after)) :
    after.decls = before.decls := by
  unfold env.Environment.append_after at h
  repeat' dependency_step h
  all_goals exact str_name_declarations h

end Kernel.Proof.Inductive
