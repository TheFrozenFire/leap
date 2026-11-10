import Proof.Nbe.AtomicSyntax
import Proof.Nbe.ClosedArgument

open Aeneas Aeneas.Std Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

/-- A stored atomic reading selects an atomic world node. -/
theorem _root_.Kernel.Proof.Spec.ExprReads.atomic_node
    {W : World} {assignment term expression}
    (nodes : W.SyntaxStored)
    (reading : ExprReads W.terms W.environment assignment term expression)
    (atomic : AtomicExpr expression) :
    ∃ node, W.node term = some node ∧ AtomicNode node := by
  dsimp only [World.SyntaxStored] at nodes
  cases reading with
  | bound stored => exact ⟨.Bound _, by simpa only [nodes] using stored, trivial⟩
  | free stored _ => exact ⟨.Free _, by simpa only [nodes] using stored, trivial⟩
  | sort stored _ => exact ⟨.Sort _, by simpa only [nodes] using stored, trivial⟩
  | const stored _ _ => exact ⟨.Const _ _, by simpa only [nodes] using stored, trivial⟩
  | nat stored _ => exact ⟨.Nat _, by simpa only [nodes] using stored, trivial⟩
  | str stored => exact ⟨.Str _, by simpa only [nodes] using stored, trivial⟩
  | app | lam | pi | letE | proj => cases atomic

/-- A bound-variable reading identifies its raw index without equating syntax handles. -/
theorem _root_.Kernel.Proof.Spec.ExprReads.bvar_node
    {W : World} {assignment term index}
    (nodes : W.SyntaxStored)
    (reading : ExprReads W.terms W.environment assignment term (.bvar index)) :
    ∃ raw, W.node term = some (.Bound raw) ∧ raw.val = index := by
  dsimp only [World.SyntaxStored] at nodes
  generalize equality : ConLeche.Expr.bvar index = expression at reading
  cases reading <;> simp_all

/-- Substitution of an atomic argument into an atomic body preserves the exact full inferred type, for independently stored occurrences of all three expressions. The innermost bound case uses the argument's value typing, retained outer indices decrement, and the remaining atomic forms ignore the removed capture. -/
theorem InferD.substitute_atomic
    {W G frame names engine assignment captured body argument substituted bodyExpr argumentExpr value type}
    (invariant : Inv W G frame names engine) (nodes : W.SyntaxStored)
    (source : ExprReads W.terms W.environment assignment body bodyExpr)
    (argumentRead : ExprReads W.terms W.environment assignment argument argumentExpr)
    (target : ExprReads W.terms W.environment assignment substituted
      (bodyExpr.instantiate1 argumentExpr))
    (bodyAtomic : AtomicExpr bodyExpr) (argumentAtomic : AtomicExpr argumentExpr)
    (evaluated : EvalD W frame captured argument value)
    (checked : InferD W frame .full (captured.push value) body type) :
    InferD W frame .full captured substituted type := by
  cases bodyExpr with
  | bvar index =>
    obtain ⟨raw, stored, rawIndex⟩ := source.bvar_node nodes
    cases index with
    | zero =>
      have rawZero : raw = 0#u32 := UScalar.eq_of_val_eq (by simpa using rawIndex)
      subst raw
      obtain ⟨node, argumentStored, atomic⟩ := argumentRead.atomic_node nodes argumentAtomic
      have argumentChecked := checked.substitute_bound_atomic stored argumentStored atomic evaluated
      exact argumentChecked.atomic_reading invariant nodes argumentRead
        (by simpa [ConLeche.Expr.instantiate1] using target) argumentAtomic
    | succ index =>
      obtain ⟨targetRaw, targetStored, targetIndex⟩ :=
        (show ExprReads W.terms W.environment assignment substituted (.bvar index) from by
          simpa [ConLeche.Expr.instantiate1] using target).bvar_node nodes
      exact checked.substitute_outer_bound stored targetStored (by omega)
  | fvar | sort | const | lit =>
    have retained := checked.closed_argument (σ' := captured) invariant nodes source (by rfl) (by rfl)
    exact retained.atomic_reading invariant nodes source
      (by simpa only [ConLeche.Expr.instantiate1] using target) bodyAtomic
  | app | lam | forallE | letE | proj => cases bodyAtomic

end Kernel.Proof.Nbe
