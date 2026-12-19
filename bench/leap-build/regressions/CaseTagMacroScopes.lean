-- A goal a macro names gets its tag with the macro's scopes; `split` appends `isFalse` after them, and
-- `case isFalse` finds it by the tag without macro scopes.
macro "mk_goal" : tactic => `(tactic| refine ?g)

example (n : Nat) (h : (if n = 0 then 1 else 2) = 3) : False := by
  mk_goal
  split at h
  case isFalse => simp at h
  simp at h
