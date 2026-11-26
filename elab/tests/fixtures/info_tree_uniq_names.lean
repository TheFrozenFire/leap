/-! The universe metavariables of the native elaborator's info trees are named as Lean's name generator names them
(`_uniq.n`). -/

/-- [Completion-Id] Nat : some Sort.{?_uniq. -/
#guard_msgs (substring := true) in
#info_trees in
#check fun (n : Nat) => n
