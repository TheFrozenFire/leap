import Lean
open Lean Meta

/-! Terms Lean code holds across a restore of the metavariable context mean what their metavariables name then: after
the restore retires the names and undoes their assignments, after the names are declared again with other types, for
universe metavariables and for native terms inside Lean's. -/

#eval show MetaM Unit from do
  let stable := mkApp2 (mkConst ``Nat.add) (mkNatLit 2) (mkNatLit 3)
  guard (← isDefEq stable (mkNatLit 5))
  let ngen ← getNGen
  let s ← saveState
  let m ← mkFreshExprMVar (mkConst ``Nat)
  let held := mkApp2 (mkConst ``Nat.add) m m
  guard (← isDefEq (← inferType held) (mkConst ``Nat))
  guard (← isDefEq (← inferType m) (mkConst ``Nat))
  guard (← isDefEq m (mkNatLit 1))
  guard ((← instantiateMVars held) == mkApp2 (mkConst ``Nat.add) (mkNatLit 1) (mkNatLit 1))
  s.restore
  guard ((← instantiateMVars held) == held)
  guard (← isDefEq stable (mkNatLit 5))
  setNGen ngen
  let m' ← mkFreshExprMVar (mkConst ``Bool)
  guard (m' == m)
  guard (← isDefEq (← inferType m) (mkConst ``Bool))
  guard (← isDefEq m (mkConst ``true))
  guard ((← instantiateMVars held) == mkApp2 (mkConst ``Nat.add) (mkConst ``true) (mkConst ``true))

#eval show MetaM Unit from do
  let ngen ← getNGen
  let s ← saveState
  let u ← mkFreshLevelMVar
  let held := mkSort u
  guard (← isDefEq held (mkSort levelOne))
  guard ((← instantiateMVars held) == mkSort levelOne)
  s.restore
  guard ((← instantiateMVars held) == held)
  setNGen ngen
  let u' ← mkFreshLevelMVar
  guard (u' == u)
  guard (← isDefEq held (mkSort levelZero))
  guard ((← instantiateMVars held) == mkSort levelZero)

#eval show MetaM Unit from do
  let list (α : Expr) := mkApp (mkConst ``List [levelZero]) α
  let ngen ← getNGen
  let s ← saveState
  let α ← mkFreshTypeMVar
  let x ← mkFreshExprMVar α
  let held := list (← inferType x)
  guard (← isDefEq held (list (mkConst ``Nat)))
  s.restore
  setNGen ngen
  let α' ← mkFreshTypeMVar
  guard (α' == α)
  guard (← isDefEq held (list (mkConst ``Bool)))
  guard ((← instantiateMVars held) == list (mkConst ``Bool))
