import Mathlib.Tactic.Linter.UnusedTactic

#guard_msgs in
theorem scopedPendingTacticInfo (p : Prop) : p ∨ ¬p :=
  open scoped Classical in
  if h : p then by exact Or.inl h else by exact Or.inr h

set_option linter.unusedVariables true

#guard_msgs in
private def scopedVariableUse (f : Nat → Nat) (j : Nat → Nat) : Nat → Nat := fun b =>
  open scoped Classical in
  if h : ∃ a, f a = b then f (Classical.choose h) else j b
