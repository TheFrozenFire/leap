module

public import ConLeche.Kernel.ExprOps
public import ConLeche.Kernel.Env
public import ConLeche.Denotes
public import Batteries.Data.List.Basic

@[expose] public section

namespace Kernel.Proof.Inductive

open ConLeche (Expr Level Name ConstantVal)

/-- Syntactic occurrences inspected by the inductive checker. Local annotations, projection names and literal expansions are outside this traversal. Declaration dependency uses `Spec.ExprUses` instead. -/
def occurs (names : List Name) : Expr → Bool
  | .const n _ => names.contains n
  | .app a b | .lam a b | .forallE a b => occurs names a || occurs names b
  | .letE a v b => occurs names a || occurs names v || occurs names b
  | .proj _ _ a => occurs names a
  | _ => false

/-- Number of syntactically leading Π binders; no reduction is performed. -/
def piArity : Expr → Nat
  | .forallE _ b => piArity b + 1
  | _ => 0

/-- The block's syntactic recursion flag examines binder domains, including parameter domains. -/
def recursiveBinder (names : List Name) : Expr → Bool
  | .forallE a b => occurs names a || recursiveBinder names b
  | _ => false

/-- Universe equality at every natural assignment, including assignments sending parameters to zero. -/
def LevelEq (u v : Level) : Prop := ∀ φ, u.eval φ = v.eval φ

/-- Universe inequality at every natural assignment. -/
def LevelLE (u v : Level) : Prop := ∀ φ, u.eval φ ≤ v.eval φ

/-- A universe guaranteed to be positive at every assignment. -/
def PositiveLevel (u : Level) : Prop := ∀ φ, 0 < u.eval φ

/-- A typed local in the mathematical telescopes used to construct recursors. -/
structure Local where
  id : Nat
  type : Expr
  deriving DecidableEq

/-- The expression naming a telescope local. -/
def Local.expr (x : Local) : Expr := .fvar x.id x.type

/-- Telescope locals as application arguments, in outermost-first order. -/
def arguments (xs : List Local) : List Expr := xs.map Local.expr

/-- Closing a local telescope by Π binders. Earlier locals are abstracted in the types of later binders. -/
def bindPi (xs : List Local) (body : Expr) : Expr :=
  xs.foldr (fun x b => .forallE x.type (b.abstract1 x.id 0)) body

/-- Closing a local telescope by λ binders, with the same abstraction convention as `bindPi`. -/
def bindLambda (xs : List Local) (body : Expr) : Expr :=
  xs.foldr (fun x b => .lam x.type (b.abstract1 x.id 0)) body

/-- Applying a term to a list of arguments in application order. -/
def apps (f : Expr) (xs : List Expr) : Expr := xs.foldl Expr.app f

/-- The uniform-parameter check at a binder depth. A saturated parameter prefix must use the block's levels and its original parameter variables; further arguments are traversed separately. -/
def Uniform (names : List Name) (levels : List Level) (np : Nat) (depth : Nat)
    (e : Expr) : Prop :=
  if (match e.getAppFn with | .const n _ => names.contains n | _ => false) &&
      decide (e.getAppArgs.length ≤ np) then
    ∃ n us, e.getAppFn = .const n us ∧ us = levels ∧
      e.getAppArgs = (List.range np).map (fun i => .bvar (depth - 1 - i)) ∧ np ≤ depth
  else match e with
    | .forallE a b | .lam a b => Uniform names levels np depth a ∧ Uniform names levels np (depth + 1) b
    | .app a b => Uniform names levels np depth a ∧ Uniform names levels np depth b
    | .letE a v b => Uniform names levels np depth a ∧ Uniform names levels np depth v ∧
        Uniform names levels np (depth + 1) b
    | .proj _ _ a => Uniform names levels np depth a
    | _ => True
termination_by sizeOf e

/-- Mathematical checking judgments over con-leche syntax. The declaration lookup and universe scope are fixed by the caller; explicit locals are supplied in order. These relations contain no arena handles or evaluator state. -/
structure Checking where
  hasType : List Local → Bool → Expr → Expr → Prop
  whnf : List Local → Expr → Expr → Prop
  defeq : List Local → Expr → Expr → Prop
  /-- The actual inference and weak-head witness classifies the expression's inferred type: true exposes `Sort 0`; false exposes anything else, including a non-sort. The relation quantifies over that run's witness and requires neither quotation nor normalization determinism. -/
  isProp : List Local → Expr → Bool → Prop

/-- A prefix of a reduced Π telescope opened with specified local values. Each parameter domain is compared with the supplied local's type. -/
inductive Opens (J : Checking) : List Local → Expr → List Local → Expr → Prop
  | nil {Γ e} : Opens J Γ e [] e
  | cons {Γ e a b x xs rest} :
      J.whnf Γ e (.forallE a b) → J.defeq Γ a x.type → x.id ∉ Γ.map Local.id →
      Opens J (Γ ++ [x]) (b.instantiate1 x.expr) xs rest →
      Opens J Γ e (x :: xs) rest

/-- A fully exposed telescope whose residual expression is not a Π. -/
def FullTelescope (J : Checking) (Γ : List Local) (e : Expr) (xs : List Local) (rest : Expr) : Prop :=
  ∃ tail, Opens J Γ e xs tail ∧ J.whnf (Γ ++ xs) tail rest ∧
    (∀ a b, rest ≠ .forallE a b)

/-- A fully applied block member at uniform parameters, with no member occurrence in its indices. -/
def FamilyApp (names : List Name) (nindices : Name → Nat) (levels : List Level)
    (params : List Expr) (e : Expr) (n : Name) (indices : List Expr) : Prop :=
  n ∈ names ∧ indices.length = nindices n ∧
    e = apps (.const n levels) (params ++ indices) ∧
    ∀ i ∈ indices, occurs names i = false

/-- Strict positivity in an ordinary mutual block, after nested occurrences have been replaced by auxiliaries. A function domain cannot mention a member; the codomain is checked under its local. -/
inductive StrictPositive (J : Checking) (names : List Name) (nindices : Name → Nat)
    (levels : List Level) (params : List Expr) : List Local → Expr → Prop
  | absent {Γ e w} : J.whnf Γ e w → occurs names w = false →
      StrictPositive J names nindices levels params Γ e
  | function {Γ e a b x} : J.whnf Γ e (.forallE a b) →
      occurs names a = false → x.type = a → x.id ∉ Γ.map Local.id →
      StrictPositive J names nindices levels params (Γ ++ [x]) (b.instantiate1 x.expr) →
      StrictPositive J names nindices levels params Γ e
  | family {Γ e w n is} : J.whnf Γ e w → FamilyApp names nindices levels params w n is →
      StrictPositive J names nindices levels params Γ e

@[simp] theorem apps_nil (e : Expr) : apps e [] = e := rfl
@[simp] theorem bindPi_nil (e : Expr) : bindPi [] e = e := rfl
@[simp] theorem bindLambda_nil (e : Expr) : bindLambda [] e = e := rfl

/-- A negative direct occurrence in a function domain fails the positivity domain guard. -/
theorem recursive_domain_rejected {names n us} (h : n ∈ names) :
    occurs names (.const n us) ≠ false := by simp [occurs, h]

end Kernel.Proof.Inductive
