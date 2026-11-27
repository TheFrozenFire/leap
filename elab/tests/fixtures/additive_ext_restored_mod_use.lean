module

public import Mathlib.Algebra.Group.Action.Defs

/-! An attribute Lean code applies (`to_additive`'s `attr := ext`) runs `ext`'s tactic scripts, whose `rfl` alternatives
fail and are rolled back with their state (`expandEval`'s restore): the extra module uses they recorded go with it. -/

public section

structure ExtIterateAddAct {α : Type*} (f : α → α) where
  val : ℕ

@[to_additive (attr := ext)]
structure ExtIterateMulAct {α : Type*} (f : α → α) where
  val : ℕ
