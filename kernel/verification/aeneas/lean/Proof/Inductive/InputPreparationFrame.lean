import Proof.Inductive.NameDeclarationFrame

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

set_option maxHeartbeats 2000000

/-- Reading inductive type records retains the complete parser input. -/
theorem read_inds_frame {before value result after}
    (h : inductive.read_inds before value = ok (result, after)) : after = before := by
  unfold inductive.read_inds at h
  repeat' dependency_step h
  all_goals cases Result.ok_injective h; rfl

/-- Reading constructor records retains the complete parser input. -/
theorem read_ctors_frame {before value result after}
    (h : inductive.read_ctors before value = ok (result, after)) : after = before := by
  unfold inductive.read_ctors at h
  repeat' dependency_step h
  all_goals cases Result.ok_injective h; rfl

/-- Reading one supplied recursor retains the complete parser input. -/
theorem read_rec_frame {before value result after}
    (h : inductive.read_rec before value = ok (result, after)) : after = before := by
  unfold inductive.read_rec at h
  repeat' dependency_step h
  all_goals cases Result.ok_injective h; rfl

/-- Ordered supplied-recursors parsing preserves every parser field on normal completion and early error. -/
theorem read_recs_loop_frame :
    ∀ iter before recs out,
      inductive.read_recs_loop iter before recs = ok out →
      (match out with | .inl (after, _, _) => after | .inr (_, after) => after) = before := by
  partial_induct inductive.read_recs_loop
  intro rec ih iter before recs out h
  dsimp only at h
  repeat' (first
    | (guard_cursor_call h inductive.read_rec
       obtain ⟨⟨_, middle⟩, call, h⟩ := bind_eq_ok h
       have frame := read_rec_frame call
       subst middle)
    | dependency_step h)
  all_goals first
  | exact ih _ _ _ _ h
  | (cases Result.ok_injective h; rfl)

/-- Reading the supplied-recursors list changes no input state. -/
theorem read_recs_frame {before value result after}
    (h : inductive.read_recs before value = ok (result, after)) : after = before := by
  unfold inductive.read_recs at h
  repeat' (first
    | (guard_cursor_call h inductive.read_recs_loop
       obtain ⟨out, call, h⟩ := bind_eq_ok h
       have frame := read_recs_loop_frame _ _ _ _ call
       cases out <;> dsimp only at frame)
    | dependency_step h)
  all_goals cases Result.ok_injective h; first | exact frame | rfl

/-- Reserved recursor naming allocates structural names without installing declarations. -/
theorem reserved_recursor_names_loop_declarations :
    ∀ iter before names results after,
      inductive.reserved_recursor_names_loop iter before names = ok (results, after) →
      after.env.decls = before.env.decls := by
  partial_induct inductive.reserved_recursor_names_loop
  intro rec ih iter before names results after h
  dsimp only at h
  repeat' (first
    | (guard_cursor_call h env.Environment.str_name
       obtain ⟨⟨_, middle⟩, call, h⟩ := bind_eq_ok h
       have frame := str_name_declarations call)
    | dependency_step h)
  all_goals first
  | (have tail := ih _ _ _ _ _ h; simp_all only)
  | (cases Result.ok_injective h; rfl)

/-- The public reserved-name preparation changes no declaration binding. -/
theorem reserved_recursor_names_declarations {before names results after}
    (h : inductive.reserved_recursor_names before names = ok (results, after)) :
    after.env.decls = before.env.decls := by
  unfold inductive.reserved_recursor_names at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact reserved_recursor_names_loop_declarations _ _ _ _ _ h

end Kernel.Proof.Inductive
