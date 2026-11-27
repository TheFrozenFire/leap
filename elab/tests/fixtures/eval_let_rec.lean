import Lean.Elab.Command

set_option eval.type true

/-- info: 37 : Nat -/
#guard_msgs in #eval
  let rec bar : Nat := 1
  37

/-- info: 120 : Nat -/
#guard_msgs in #eval
  let rec fact (n : Nat) : Nat :=
    match n with
    | 0 => 1
    | n' + 1 => n * fact n'
  fact 5
