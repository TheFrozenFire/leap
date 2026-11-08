import Proof.Nbe.LevelListEquality

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxHeartbeats 2000000

/-- Level comparison changes no term-local identity, declaration or evaluation memo. -/
theorem level_eq_prefix_state {self en : nbe.Engine} {a b answer}
    (call : nbe.Engine.level_eq self a b = ok (answer, en)) :
    en.s.local_ids = self.s.local_ids ∧ en.s.locals = self.s.locals ∧ en.s.eval = self.s.eval := by
  rw [level_eq_state call]
  exact ⟨rfl, rfl, rfl⟩

private def levelLoopEngine : nbe.Engine ⊕ nbe.Engine → nbe.Engine
  | .inl en | .inr en => en

private theorem levels_eq_loop_prefix_state (a b : nbe.List) :
    ∀ iter self out, nbe.Engine.levels_eq_loop iter self a b = ok out →
      (levelLoopEngine out).s.local_ids = self.s.local_ids ∧
      (levelLoopEngine out).s.locals = self.s.locals ∧
      (levelLoopEngine out).s.eval = self.s.eval := by
  partial_induct nbe.Engine.levels_eq_loop
  intro loop ih iter self out call
  obtain ⟨⟨next, iter'⟩, _, call⟩ := bind_eq_ok call
  cases next with
  | none =>
    cases Result.ok_injective call
    exact ⟨rfl, rfl, rfl⟩
  | some i =>
    obtain ⟨view, _, call⟩ := bind_eq_ok call
    obtain ⟨ls, _, call⟩ := bind_eq_ok call
    obtain ⟨l, _, call⟩ := bind_eq_ok call
    obtain ⟨rs, _, call⟩ := bind_eq_ok call
    obtain ⟨r, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨answer, en⟩, compared, call⟩ := bind_eq_ok call
    have unchanged := level_eq_prefix_state compared
    dsimp! at call
    split at call
    · obtain ⟨ids, locals, eval⟩ := ih _ _ _ call
      exact ⟨ids.trans unchanged.1, locals.trans unchanged.2.1, eval.trans unchanged.2.2⟩
    · cases Result.ok_injective call
      exact unchanged

/-- Comparing universe argument lists preserves the local-prefix state exactly. -/
theorem levels_eq_prefix_state {self en : nbe.Engine} {a b answer}
    (call : nbe.Engine.levels_eq self a b = ok (answer, en)) :
    en.s.local_ids = self.s.local_ids ∧ en.s.locals = self.s.locals ∧ en.s.eval = self.s.eval := by
  unfold nbe.Engine.levels_eq at call
  simp only [nbe.List.Insts.CoreCmpPartialEqList.eq, bind_ok] at call
  split at call
  · cases Result.ok_injective call
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨view, _, call⟩ := bind_eq_ok call
    obtain ⟨len, _, call⟩ := bind_eq_ok call
    obtain ⟨len', _, call⟩ := bind_eq_ok call
    split at call
    · cases Result.ok_injective call
      exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨out, looped, call⟩ := bind_eq_ok call
      have unchanged := levels_eq_loop_prefix_state a b _ _ _ looped
      cases out <;> dsimp! at call <;> cases Result.ok_injective call
      all_goals exact unchanged

end Kernel.Proof.Nbe
