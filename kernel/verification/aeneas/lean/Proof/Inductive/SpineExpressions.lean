import Proof.Inductive.Nested

namespace Kernel.Proof.Inductive

open ConLeche (Expr)

/-- Applying a second argument list continues the first application spine. -/
theorem apps_append (head : Expr) (left right : List Expr) :
    apps head (left ++ right) = apps (apps head left) right := by
  simp only [apps, List.foldl_append]

/-- Rebuilding the syntactic head and argument list gives the original expression. -/
theorem apps_spine (expr : Expr) : apps expr.getAppFn expr.getAppArgs = expr := by
  induction expr <;> try rfl
  case app f a ihf _ =>
    change apps f.getAppFn (f.getAppArgs ++ [a]) = .app f a
    rw [apps_append, ihf]
    rfl

/-- Each application argument is strictly smaller than the original expression, even when its head contains a longer application spine. -/
theorem spine_argument_smaller {expr argument : Expr} (member : argument ∈ expr.getAppArgs) :
    sizeOf argument < sizeOf expr := by
  induction expr with
  | app f a ihf _ =>
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at member
    rcases member with earlier | rfl
    · have small := ihf earlier
      simp only [Expr.app.sizeOf_spec]
      omega
    · simp only [Expr.app.sizeOf_spec]
      omega
  | _ => simp [Expr.getAppArgs] at member

/-- Appending arguments retains the mathematical head. -/
theorem apps_head (head : Expr) (args : List Expr) :
    (apps head args).getAppFn = head.getAppFn := by
  induction args generalizing head with
  | nil => rfl
  | cons first rest ih =>
    simpa only [apps, List.foldl_cons, Expr.getAppFn] using ih (.app head first)

/-- Appending arguments extends the mathematical argument list in source order. -/
theorem apps_arguments (head : Expr) (args : List Expr) :
    (apps head args).getAppArgs = head.getAppArgs ++ args := by
  induction args generalizing head with
  | nil => simp [apps]
  | cons first rest ih =>
    simpa only [apps, List.foldl_cons, Expr.getAppArgs, List.append_assoc, List.singleton_append] using
      ih (.app head first)

/-- A restoration's ordinary-head condition is unchanged when one application argument is removed. -/
theorem ordinary_app_function {m : Restoration} {f a : Expr}
    (ordinary : m.Ordinary (.app f a)) : m.Ordinary f := by
  simpa only [Restoration.Ordinary, Expr.getAppFn] using ordinary

end Kernel.Proof.Inductive
