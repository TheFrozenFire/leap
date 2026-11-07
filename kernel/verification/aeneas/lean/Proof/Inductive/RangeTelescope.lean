import Proof.Inductive.CloseLocals

namespace Kernel.Proof.Inductive

open ConLeche (Expr)

/-- Empty interval abstraction retains every expression. -/
theorem abstract_interval_zero (expr : Expr) (low depth : Nat) :
    expr.abstractRange low 0 depth = expr := by
  induction expr generalizing depth <;> simp_all [Expr.abstractRange]

/-- Bulk interval abstraction is the innermost-first sequence of single-local abstractions. -/
theorem abstract_interval_succ (expr : Expr) (low count depth : Nat) :
    expr.abstractRange low (count + 1) depth =
      (expr.abstract1 (low + count) depth).abstractRange low count (depth + 1) := by
  induction expr generalizing depth with
  | fvar idx ty _ =>
    by_cases top : idx = low + count
    · subst idx
      simp [Expr.abstractRange, Expr.abstract1, show low ≤ low + count by omega,
        show low + count < low + (count + 1) by omega]
    · by_cases inside : low ≤ idx ∧ idx < low + count
      · have inside' : low ≤ idx ∧ idx < low + (count + 1) := by omega
        simp only [Expr.abstractRange, Expr.abstract1, top, inside, inside', ↓reduceIte]
        congr 2 <;> omega
      · have outside : ¬ (low ≤ idx ∧ idx < low + (count + 1)) := by omega
        simp [Expr.abstractRange, Expr.abstract1, top, inside, outside]
  | _ => simp_all [Expr.abstractRange, Expr.abstract1]

/-- A telescope whose local identifiers form one increasing interval. -/
def intervalLocals (types : Nat → Expr) (low count : Nat) : List Local :=
  (List.range count).map fun offset => ⟨low + offset, types (low + offset)⟩

/-- Interval closure abstracts each domain over the preceding locals and wraps the already abstracted body from the innermost binder outwards. -/
def wrapInterval (lambda : Bool) (types : Nat → Expr) (low : Nat) : Nat → Expr → Expr
  | 0, body => body
  | count + 1, body =>
    let domain := (types (low + count)).abstractRange low count 0
    wrapInterval lambda types low count (if lambda then .lam domain body else .forallE domain body)

/-- Bulk interval closure equals the specification's ordinary telescope closure. -/
theorem wrap_interval_eq (lambda : Bool) (types : Nat → Expr) (low count : Nat) (body : Expr) :
    wrapInterval lambda types low count (body.abstractRange low count 0) =
      (intervalLocals types low count).foldr (closeLocal lambda) body := by
  induction count generalizing body with
  | zero => simp [wrapInterval, intervalLocals, abstract_interval_zero]
  | succ count ih =>
    rw [wrapInterval]
    have node : (if lambda then
        .lam ((types (low + count)).abstractRange low count 0)
          (body.abstractRange low (count + 1) 0)
      else .forallE ((types (low + count)).abstractRange low count 0)
          (body.abstractRange low (count + 1) 0)) =
        (closeLocal lambda ⟨low + count, types (low + count)⟩ body).abstractRange low count 0 := by
      cases lambda <;> simp only [Bool.false_eq_true, ↓reduceIte, closeLocal,
        Expr.abstractRange, abstract_interval_succ]
    rw [node, ih]
    simp [intervalLocals, List.range_succ, List.foldr_append]

end Kernel.Proof.Inductive
