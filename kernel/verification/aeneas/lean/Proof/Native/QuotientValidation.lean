import Proof.Native.BuiltinInstallation

open Aeneas Aeneas.Std Result Proof.Fixpoint
namespace Kernel.Proof.Native

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- A successful primitive quotient signature check retains its positive
conversion comparison and the subsequent full sort check, both in their
actual checking snapshots. The canonical representative belongs to that
source snapshot, independently of the installer's later scratch rewind. -/
theorem quotient_signature_comparison {before after : check.Checker}
    {declaration kind quot mk eq u v}
    (accepted : quotient.check_quotient_type before declaration kind quot mk eq u v =
      ok (.Ok (), after)) :
    ∃ generated compared expected level,
      check.Checker.defeq generated declaration.ty expected = ok (.Ok true, compared) ∧
      check.Checker.infer_sort compared declaration.ty true = ok (.Ok level, after) := by
  unfold quotient.check_quotient_type at accepted
  repeat' first
  | (guard_cursor_call accepted check.Checker.defeq
     obtain ⟨⟨verdict, compared⟩, comparison, accepted⟩ := bind_eq_ok accepted
     cases verdict with
     | Err error => cases Result.ok_injective accepted
     | Ok answer =>
       cases answer with
       | false =>
         obtain ⟨_, _, accepted⟩ := bind_eq_ok accepted
         cases Result.ok_injective accepted
       | true =>
         obtain ⟨⟨sort, final⟩, inferred, accepted⟩ := bind_eq_ok accepted
         cases sort with
         | Err error => cases Result.ok_injective accepted
         | Ok level =>
           cases Result.ok_injective accepted
           exact ⟨_, compared, _, level, comparison, inferred⟩)
  | (fail_if_no_progress dsimp! (config := {zeta := true, iota := true, proj := true}) only at accepted)
  | (fail_if_no_progress simp only [lift, bind_ok, Aeneas.Std.bind_assoc, massert] at accepted)
  | split at accepted
  | (guard_cursor_bind accepted
     obtain ⟨value, run, accepted⟩ := bind_eq_ok accepted)
  all_goals simp_all

private theorem checked_pair_success {α β : Type} {computation : Result (core.result.Result α error_ast.Error × β)}
    {pair : core.result.Result α error_ast.Error × β} {value : α}
    (run : computation = ok pair) (status : pair.1 = .Ok value) :
    computation = ok (.Ok value, pair.2) := by
  rw [run]
  exact congrArg Result.ok (Prod.ext status rfl)

private theorem quotient_signature_witness {source record rawKind declaration checker pair kind quot mk eq u v returned}
    (parsed : parse.Input.base_decl source record (.Quot rawKind) = ok (.Ok declaration))
    (checked : quotient.check_quotient_type checker declaration kind quot mk eq u v = ok pair)
    (status : pair.1 = .Ok returned) :
    ∃ source rawKind declaration checker checked kind quot mk eq u v,
      parse.Input.base_decl source record (.Quot rawKind) = ok (.Ok declaration) ∧
      quotient.check_quotient_type checker declaration kind quot mk eq u v = ok (.Ok (), checked) := by
  cases returned
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, parsed, checked_pair_success checked status⟩

private theorem quotient_successful_status {α : Type} {r : core.result.Result Unit error_ast.Error} {state after : α}
    (run : (ok (r, state) : Result (core.result.Result Unit error_ast.Error × α)) = ok (.Ok (), after)) :
    r = .Ok () := congrArg Prod.fst (Result.ok_injective run)

private theorem quotient_status_contradiction {r : core.result.Result Unit error_ast.Error} {error}
    (bad : r = .Err error) (good : r = .Ok ()) : False := by
  rw [bad] at good
  cases good

open Lean Meta Elab Tactic in
elab "finish_quotient_site " accepted:ident : tactic => withMainContext do
  let mut parsed : Option Expr := none
  let mut checked : Option Expr := none
  let mut equalities : Array (Expr × Expr × Expr) := #[]
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      let some (_, lhs, rhs) := decl.type.eq? | continue
      let proof := mkFVar decl.fvarId
      equalities := equalities.push (lhs, rhs, proof)
      if lhs.isAppOf ``parse.Input.base_decl && rhs.isAppOf ``Result.ok &&
          rhs.appArg!.isAppOf ``core.result.Result.Ok then parsed := some proof
      if lhs.isAppOf ``quotient.check_quotient_type && rhs.isAppOf ``Result.ok then
        checked := some proof
  if let some parsedProof := parsed then
    if let some checkedProof := checked then
      let (_, _, rhs) := (← inferType checkedProof).eq?.get!
      let pair := rhs.appArg!
      let first ← whnf (← mkAppM ``Prod.fst #[pair])
      for (lhs, rhs, status) in equalities do
        if (← whnf lhs) == first && rhs.isAppOf ``core.result.Result.Ok then
          let proof ← mkAppM ``quotient_signature_witness #[parsedProof, checkedProof, status]
          (← getMainGoal).assign proof
          replaceMainGoal []
          return
  let run := mkFVar (← getFVarId accepted)
  let good ← mkAppM ``quotient_successful_status #[run]
  let (_, r, _) := (← inferType good).eq?.get!
  for (lhs, rhs, bad) in equalities do
    if (← whnf lhs) == (← whnf r) && rhs.isAppOf ``core.result.Result.Err then
      let impossible ← mkAppM ``quotient_status_contradiction #[bad, good]
      let goal ← getMainGoal
      goal.assign (← mkFalseElim (← goal.getType) impossible)
      replaceMainGoal []
      return
  throwError "no successful quotient signature site or error contradiction"

/-- A successful quotient installation contains the actual quotient signature
check for the declaration parsed from that source record. The checked type
comparison is retained in its source checker, before commit rewinds scratch
syntax. No typing of a reduced quotient representative is asserted. -/
theorem quotient_add_signature_site {before after : parse.Input} {record}
    (accepted : quotient.add before record = ok (.Ok (), after)) :
    ∃ source rawKind declaration checker checked kind quot mk eq u v,
      parse.Input.base_decl source record (.Quot rawKind) = ok (.Ok declaration) ∧
      quotient.check_quotient_type checker declaration kind quot mk eq u v = ok (.Ok (), checked) := by
  unfold quotient.add at accepted
  repeat' first
  | (simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at accepted; done)
  | (fail_if_no_progress dsimp! (config := {zeta := true, iota := true, proj := true}) only at accepted)
  | (fail_if_no_progress simp only [lift, bind_ok, Aeneas.Std.bind_assoc, massert] at accepted)
  | split at accepted
  | (guard_cursor_bind accepted
     have splitRun := bind_eq_ok accepted
     clear accepted
     obtain ⟨value, run, accepted⟩ := splitRun)
  all_goals finish_quotient_site accepted

end Kernel.Proof.Native
