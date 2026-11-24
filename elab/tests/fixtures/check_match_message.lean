module
public meta import Lean.Elab.Command

open Lean Elab Command

/-! `#check` elaborates its term under `withoutModifyingEnv` and renders the message afterwards in the environment
the elaboration left: the `match` the term makes shows through its matcher's info there, though going back to the
earlier environment took the matcher's record out of the module's states. -/

/--
info: fun b =>
  (match (motive := Bool → Bool → Bool) b with
    | false => fun x => x
    | true => fun x => !x)
    b : Bool → Bool
-/
#guard_msgs in
#check (fun b : Bool => (match b with | false => fun x => x | true => fun x => !x) b)

run_cmd elabCommand (← `(def runCmdMatcher (n : Nat) : Nat := match n with | 0 => 1 | _ => 2))

/--
info: fun s =>
  match s with
  | "a" => "b"
  | x => "c" : String → String
-/
#guard_msgs in
#check fun (s : String) => match s with | "a" => "b" | _ => "c"
