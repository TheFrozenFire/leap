module
public meta import Lean.Elab.Tactic.Basic
open Lean Meta Elab Tactic

/-! Native backtracking drops an alternative whose Lean code added a declaration; the Lean code around the native
work goes on in its own environment, which does not see the dropped declaration, and adds its own. -/

meta def natDecl (n : Name) (v : Nat) : Declaration :=
  .defnDecl { name := n, levelParams := [], type := mkConst ``Nat, value := mkNatLit v, hints := .abbrev, safety := .safe }

/-- Lean code adding a declaration, run by the native `first` below. -/
elab "epoch_add " n:ident : tactic => do
  addDecl (natDecl n.getId 1)

/-- Lean code around native work that backtracks: what it sees and adds after the native `first`. -/
elab "epoch_around " n:ident t:tacticSeq : tactic => do
  evalTactic t
  if (← getEnv).contains `epochDropped then throwError "sees a constant of the alternative `first` dropped"
  addDecl (natDecl n.getId 2)

theorem epochDropping : True := by
  epoch_around epochKept (first | (epoch_add epochDropped; fail) | skip)
  trivial

theorem epochDroppingTwice : True := by
  epoch_around epochKept2 (first | (epoch_add epochDropped; fail) | (epoch_add epochDroppedB; fail) | skip)
  epoch_around epochKept3 (first | (epoch_add epochDroppedC; fail) | skip)
  trivial
