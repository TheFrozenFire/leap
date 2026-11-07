import Proof.Reader.DeclarationCapture
import Proof.Inductive.Install

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Structural-name interning preserves the complete declaration map. -/
theorem intern_name_declarations {before after key resultName}
    (h : env.Environment.intern_name before key = ok (resultName, after)) :
    after.decls = before.decls := by
  unfold env.Environment.intern_name at h
  repeat' dependency_step h
  all_goals cases Result.ok_injective h; rfl

/-- Interning a string component changes no installed declaration. -/
theorem str_name_declarations {before after parent part resultName}
    (h : env.Environment.str_name before parent part = ok (resultName, after)) :
    after.decls = before.decls := by
  unfold env.Environment.str_name at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact intern_name_declarations h

/-- The displayed-name parser preserves declarations through all interned components. -/
theorem name_loop_declarations (s : Str) (bytes : Slice U8) :
    ∀ before n start i resultName after,
      env.Environment.name_loop s before bytes n start i = ok (resultName, after) →
      after.decls = before.decls := by
  partial_induct env.Environment.name_loop
  intro rec ih before n start i resultName after h
  dsimp only at h
  split at h
  · obtain ⟨branch, selection, h⟩ := bind_eq_ok h
    obtain ⟨⟨middle, current, nextStart⟩, head, h⟩ := bind_eq_ok h
    have frame : middle.decls = before.decls := by
      cases branch with
      | inr state =>
        split at selection
        · simp at selection
        · obtain ⟨_, _, selection⟩ := bind_eq_ok selection
          split at selection
          · simp at selection
          · cases Result.ok_injective selection
            cases Result.ok_injective head
            rfl
      | inl ignored =>
        obtain ⟨⟨prepared, index⟩, preparedCall, head⟩ := bind_eq_ok head
        have preparedFrame : prepared.decls = before.decls := by
          split at preparedCall
          · obtain ⟨part, _, preparedCall⟩ := bind_eq_ok preparedCall
            obtain ⟨⟨result, updated⟩, interned, preparedCall⟩ := bind_eq_ok preparedCall
            cases Result.ok_injective preparedCall
            exact str_name_declarations interned
          · cases Result.ok_injective preparedCall; rfl
        obtain ⟨_, _, head⟩ := bind_eq_ok head
        cases Result.ok_injective head
        exact preparedFrame
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact (ih _ _ _ _ _ _ h).trans frame
  · cases Result.ok_injective h
    rfl

/-- Interning a displayed name retains the exact declaration map on both hits and allocation. -/
theorem name_declarations {before after text resultName}
    (h : env.Environment.name before text = ok (resultName, after)) :
    after.decls = before.decls := by
  unfold env.Environment.name at h
  simp only [alloc.sync.Arc.deref, lift, bind_ok] at h
  obtain ⟨found, _, h⟩ := bind_eq_ok h
  cases found with
  | some value => cases Result.ok_injective h; rfl
  | none =>
    obtain ⟨bytes, _, h⟩ := bind_eq_ok h
    exact name_loop_declarations text bytes _ _ _ _ _ _ h

/-- Choosing and interning the elimination universe changes no declaration binding. -/
theorem fresh_universe_declarations {before after params resultName}
    (h : inductive.fresh_universe before params = ok (resultName, after)) :
    after.decls = before.decls := by
  unfold inductive.fresh_universe at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact name_declarations h

end Kernel.Proof.Inductive
