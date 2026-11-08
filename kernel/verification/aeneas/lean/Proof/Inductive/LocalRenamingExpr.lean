import Proof.Inductive.Syntax
import Proof.Terms.ExprOps

namespace Kernel.Proof.Inductive

open ConLeche (Expr)

/-- Renaming explicit local levels transforms their type annotations as well as every syntactic occurrence. Bound indices, constants and universe parameters retain their identities. -/
def renameLocals (rename : Nat → Nat) : Expr → Expr
  | .bvar i => .bvar i
  | .fvar i type => .fvar (rename i) (renameLocals rename type)
  | .sort u => .sort u
  | .const n us => .const n us
  | .app f a => .app (renameLocals rename f) (renameLocals rename a)
  | .lam a b => .lam (renameLocals rename a) (renameLocals rename b)
  | .forallE a b => .forallE (renameLocals rename a) (renameLocals rename b)
  | .letE a v b => .letE (renameLocals rename a) (renameLocals rename v) (renameLocals rename b)
  | .proj n i a => .proj n i (renameLocals rename a)
  | .lit literal => .lit literal

/-- Mathematical telescope locals transform together with their annotated types. -/
def Local.rename (rename : Nat → Nat) (binder : Local) : Local :=
  ⟨rename binder.id, renameLocals rename binder.type⟩

@[simp] theorem renameLocals_id (expr : Expr) : renameLocals id expr = expr := by
  induction expr <;> simp_all [renameLocals]

/-- Successive local renamings compose on annotations and terms alike. -/
theorem renameLocals_comp (first second : Nat → Nat) (expr : Expr) :
    renameLocals second (renameLocals first expr) = renameLocals (second ∘ first) expr := by
  induction expr <;> simp_all [renameLocals]

/-- A bijective change of local levels preserves distinctions between mathematical expressions. -/
theorem renameLocals_injective (rename : Nat ≃ Nat) : Function.Injective (renameLocals rename) := by
  intro left right equal
  have mapped := congrArg (renameLocals rename.symm) equal
  simpa only [renameLocals_comp, show (rename.symm ∘ rename : Nat → Nat) = id by funext i; simp,
    renameLocals_id] using mapped

@[simp] theorem Local.rename_expr (rename : Nat → Nat) (binder : Local) :
    (binder.rename rename).expr = renameLocals rename binder.expr := rfl

/-- Application arguments transform in telescope order. -/
theorem rename_arguments (rename : Nat → Nat) (locals : List Local) :
    arguments (locals.map (Local.rename rename)) = (arguments locals).map (renameLocals rename) := by
  simp only [arguments, List.map_map, Function.comp_def, Local.rename_expr]

/-- Local renaming preserves an expression's application spine. -/
theorem rename_apps (rename : Nat → Nat) (head : Expr) (args : List Expr) :
    renameLocals rename (apps head args) = apps (renameLocals rename head) (args.map (renameLocals rename)) := by
  induction args generalizing head with
  | nil => rfl
  | cons arg args ih => exact ih (.app head arg)

@[simp] theorem rename_getAppFn (rename : Nat → Nat) (expr : Expr) :
    (renameLocals rename expr).getAppFn = renameLocals rename expr.getAppFn := by
  induction expr <;> simp_all [renameLocals, Expr.getAppFn]

@[simp] theorem rename_getAppArgs (rename : Nat → Nat) (expr : Expr) :
    (renameLocals rename expr).getAppArgs = expr.getAppArgs.map (renameLocals rename) := by
  induction expr <;> simp_all [renameLocals, Expr.getAppArgs]

/-- Shifting loose bound variables commutes with changes of explicit local levels. -/
theorem rename_lift (rename : Nat → Nat) (expr : Expr) (amount depth : Nat) :
    renameLocals rename (expr.liftLooseBVars amount depth) =
      (renameLocals rename expr).liftLooseBVars amount depth := by
  induction expr generalizing depth <;> simp_all [renameLocals, Expr.liftLooseBVars]
  split <;> rfl

/-- Capture-avoiding single substitution commutes with local renaming. -/
theorem rename_instantiateLift (rename : Nat → Nat) (expr value : Expr) (depth : Nat) :
    renameLocals rename (expr.instantiate1Lift value depth) =
      (renameLocals rename expr).instantiate1Lift (renameLocals rename value) depth := by
  induction expr generalizing depth <;>
    simp_all [renameLocals, Expr.instantiate1Lift]
  split
  · exact rename_lift _ _ _ _
  · split <;> rfl

/-- Syntactic telescope opening commutes with local renaming for con-leche's closed-value substitution too. -/
theorem rename_instantiate (rename : Nat → Nat) (expr value : Expr) (depth : Nat) :
    renameLocals rename (expr.instantiate1 value depth) =
      (renameLocals rename expr).instantiate1 (renameLocals rename value) depth := by
  induction expr generalizing depth <;> simp_all [renameLocals, Expr.instantiate1]
  split
  · rfl
  · split <;> rfl

/-- Simultaneous substitution retains oldest-to-newest argument order under local renaming. -/
theorem rename_instantiateMany (rename : Nat → Nat) (expr : Expr) (values : List Expr) (depth : Nat) :
    renameLocals rename (Terms.instantiateMany values depth expr) =
      Terms.instantiateMany (values.map (renameLocals rename)) depth (renameLocals rename expr) := by
  induction expr generalizing depth <;> simp_all [renameLocals, Terms.instantiateMany]
  split
  · rfl
  · split
    · simp only [rename_lift]
    · rfl

/-- Abstracting a typed local commutes with any injective renaming of local levels. -/
theorem rename_abstract (rename : Nat → Nat) (injective : Function.Injective rename)
    (expr : Expr) (binder depth : Nat) :
    renameLocals rename (expr.abstract1 binder depth) =
      (renameLocals rename expr).abstract1 (rename binder) depth := by
  induction expr generalizing depth <;> simp_all [renameLocals, Expr.abstract1, injective.eq_iff]
  split <;> rfl

/-- Closing a Π telescope is independent of the choice of its local levels. -/
theorem rename_bindPi (rename : Nat → Nat) (injective : Function.Injective rename)
    (locals : List Local) (body : Expr) :
    renameLocals rename (bindPi locals body) =
      bindPi (locals.map (Local.rename rename)) (renameLocals rename body) := by
  induction locals with
  | nil => rfl
  | cons binder locals ih =>
    simp only [bindPi] at ih
    simp only [bindPi, List.foldr_cons, List.map_cons, renameLocals,
      rename_abstract rename injective, Local.rename, ih]

/-- Closing a λ telescope is independent of the choice of its local levels. -/
theorem rename_bindLambda (rename : Nat → Nat) (injective : Function.Injective rename)
    (locals : List Local) (body : Expr) :
    renameLocals rename (bindLambda locals body) =
      bindLambda (locals.map (Local.rename rename)) (renameLocals rename body) := by
  induction locals with
  | nil => rfl
  | cons binder locals ih =>
    simp only [bindLambda] at ih
    simp only [bindLambda, List.foldr_cons, List.map_cons, renameLocals,
      rename_abstract rename injective, Local.rename, ih]

/-- Syntactic member occurrences do not depend on local levels or local type annotations. -/
theorem occurs_rename (names : List ConLeche.Name) (rename : Nat → Nat) (expr : Expr) :
    occurs names (renameLocals rename expr) = occurs names expr := by
  induction expr <;> simp_all [renameLocals, occurs]

/-- The syntactic Π arity is independent of local levels. -/
theorem piArity_rename (rename : Nat → Nat) (expr : Expr) :
    piArity (renameLocals rename expr) = piArity expr := by
  induction expr <;> simp_all [renameLocals, piArity]

/-- Closed declaration syntax is fixed by every local renaming. -/
theorem rename_closed (rename : Nat → Nat) (expr : Expr) (closed : expr.hasFvar = false) :
    renameLocals rename expr = expr := by
  induction expr <;> simp_all [renameLocals, Expr.hasFvar]

end Kernel.Proof.Inductive
