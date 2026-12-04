module

public section

/-! A recursive call under `if rest.any …` (Strata's `EliminateExceptions.lowerStmts`): the well-founded
preprocessing puts the condition in the termination goal's context, so `simp_all` rewrites it with
`List.any_eq_true` and `Bool.not_eq_eq_eq_not`, and the module records their modules' extra uses, as stock does. -/

private def wfIfLabels (n : Nat) : List Nat := if n == 0 then [] else [n]

private def wfIfLower (stmts : List Nat) : List Nat :=
  match stmts with
  | [] => []
  | s :: rest =>
      if rest.any (fun r => !(wfIfLabels r).isEmpty) then s :: wfIfLower rest
      else [s]
  termination_by sizeOf stmts
  decreasing_by
    all_goals simp_wf
    all_goals (try (simp_all; omega))

/-! The same call in `do` notation, a nested action under the `if` (as `lowerStmts` is written). -/
private def wfIfLowerM (stmts : List Nat) : StateM Nat (List Nat) := do
  match stmts with
  | [] => pure []
  | s :: rest =>
      if rest.any (fun r => !(wfIfLabels r).isEmpty) then pure (s :: (← wfIfLowerM rest))
      else pure [s]
  termination_by sizeOf stmts
  decreasing_by
    all_goals simp_wf
    all_goals (try (simp_all; omega))

/-! As `lowerStmts`: a `let` bound by a nested action before a `match` whose or-pattern arm holds the `if` and whose
default arm makes the same call. Lean's termination goals keep the `if` arm's condition: each arm's context is its own,
so the default arm's goal does not subsume the others (`assignSubsumed`). -/
private def wfIfStep (n : Nat) : StateM Nat (List Nat) := pure [n]

private def wfIfLowerArms (stmts : List Nat) : StateM Nat (List Nat) := do
  match stmts with
  | [] => pure []
  | s :: rest =>
      let s' := [s] ++ (← wfIfStep s)
      match s with
      | 0 | 1 | 2 =>
        if rest.any (fun r => !(wfIfLabels r).isEmpty) then pure (s' ++ (← wfIfLowerArms rest))
        else pure s'
      | _ => pure (s' ++ (← wfIfLowerArms rest))
  termination_by sizeOf stmts
  decreasing_by
    all_goals simp_wf
    all_goals (try (simp_all; omega))
    all_goals omega
