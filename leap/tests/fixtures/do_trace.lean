/-! `trace.Elab.do`, `trace.Elab.do.step`, and `trace.Elab.do.match` emit the same traces as stock Lean. -/

set_option trace.Elab.do true in
/--
trace: [Elab.do] pure 42
-/
#guard_msgs (trace) in
example : Id Nat := do return 42

set_option trace.Elab.do.step true in
/--
trace: [Elab.do.step] do element: let x := 1
---
trace: [Elab.do.step] do element: return x + 2
-/
#guard_msgs (trace) in
example : Id Nat := do
  let x := 1
  return x + 2

set_option trace.Elab.do.match true in
/--
trace: [Elab.do.match] discrs: [o], nondupDec.resultType: Nat, may postpone: true
[Elab.do.match] discr o : Option Nat
[Elab.do.match] result: match o with
    | none => pure 0
    | some n => pure n
---
trace: [Elab.do.match] patternVars: []
[Elab.do.match] patterns: [none]
[Elab.do.match] elabMatchAlt: failed to pretty print term (use 'set_option pp.rawOnError true' for raw representation)
[Elab.do.match] rhs: fun _ => pure 0
---
trace: [Elab.do.match] patternVars: [n]
[Elab.do.match] patterns: [some n]
[Elab.do.match] elabMatchAlt: failed to pretty print term (use 'set_option pp.rawOnError true' for raw representation)
[Elab.do.match] rhs: fun n => pure n
-/
#guard_msgs (trace) in
example (o : Option Nat) : Id Nat := do
  match o with
  | none => return 0
  | some n => return n
