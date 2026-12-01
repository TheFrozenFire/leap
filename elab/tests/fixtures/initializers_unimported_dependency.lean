/-! A module sees the initializers of its own imports alone: those of the dependency set's other modules (Mathlib's
`linter.style.longLine` option, its `parity_simps` simp set) did not run for it, as they do not in a `lean` process. -/

/-- error: Unknown option `linter.style.longLine` -/
#guard_msgs in
set_option linter.style.longLine false in
theorem a : True := trivial

/-- error: Unknown attribute `[parity_simps]` -/
#guard_msgs in
@[parity_simps] theorem b : True := trivial
