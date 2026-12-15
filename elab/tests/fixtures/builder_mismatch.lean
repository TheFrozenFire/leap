import Lean

open Lean Meta

private def takesNat {α : Type} (x : Nat) (y : α) := (x, y)

private def expectMismatch (action : MetaM Expr) (needle : String) : MetaM Unit := do
  let msg ← try
    discard <| action
    pure ""
  catch ex =>
    ex.toMessageData.toString
  unless msg.contains "Application type mismatch" && msg.contains needle do
    throwError "unexpected diagnostic: {msg}"

run_meta do
  withLocalDeclD `flag (mkConst ``Bool) fun x => do
    let m ← mkFreshExprMVar (mkSort 1)
    let y ← mkFreshExprMVar m
    expectMismatch (mkAppM ``Nat.succ #[x]) "Nat.succ flag"
    expectMismatch (mkAppM' (mkConst ``Nat.succ) #[x]) "Nat.succ flag"
    expectMismatch (mkAppM ``takesNat #[x]) "takesNat"
    expectMismatch (mkAppM ``Nat.succ #[y]) "Nat.succ"
    if ← m.mvarId!.isAssigned then
      throwError "builder assigned a caller metavariable"
