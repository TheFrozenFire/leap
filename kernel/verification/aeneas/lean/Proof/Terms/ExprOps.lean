import Proof.Spec.Read
import ConLeche.Kernel.ExprOps

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Terms

/-- Simultaneous capture-avoiding instantiation with arguments ordered oldest to newest. Inserted arguments are lifted past the traversal depth and are not themselves substituted. Con-leche's `instantiateList` instead composes dependent substitutions. Free-local annotations are opaque, as in `instantiate1Lift`. -/
def instantiateMany (values : List ConLeche.Expr) (depth : Nat) :
    ConLeche.Expr → ConLeche.Expr
  | .bvar i =>
    if i < depth then .bvar i
    else if h : i - depth < values.length then
      ConLeche.Expr.liftLooseBVars depth 0 values[values.length - 1 - (i - depth)]
    else .bvar (i - values.length)
  | .app f a => .app (instantiateMany values depth f) (instantiateMany values depth a)
  | .lam a b => .lam (instantiateMany values depth a) (instantiateMany values (depth + 1) b)
  | .forallE a b =>
    .forallE (instantiateMany values depth a) (instantiateMany values (depth + 1) b)
  | .letE a v b => .letE (instantiateMany values depth a)
      (instantiateMany values depth v) (instantiateMany values (depth + 1) b)
  | .proj n i a => .proj n i (instantiateMany values depth a)
  | e => e

/-- Universe-parameter occurrence in stored syntax; free-local type annotations belong to the local assignment, outside the arena. -/
def storedHasLevelParam : ConLeche.Expr → Bool
  | .sort u => u.hasParam
  | .const _ us => us.any ConLeche.Level.hasParam
  | .app a b | .lam a b | .forallE a b => storedHasLevelParam a || storedHasLevelParam b
  | .letE a v b => storedHasLevelParam a || storedHasLevelParam v || storedHasLevelParam b
  | .proj _ _ a => storedHasLevelParam a
  | _ => false

theorem instantiateMany_nil (e : ConLeche.Expr) (depth : Nat) :
    instantiateMany [] depth e = e := by
  induction e generalizing depth <;> simp_all [instantiateMany]

theorem instantiateMany_singleton (e v : ConLeche.Expr) (depth : Nat) :
    instantiateMany [v] depth e = e.instantiate1Lift v depth := by
  induction e generalizing depth <;>
    simp_all [instantiateMany, ConLeche.Expr.instantiate1Lift]
  next i =>
    by_cases hlt : i < depth
    · simp [hlt, show i ≠ depth by omega, show ¬i > depth by omega]
    · by_cases heq : i = depth
      · simp [heq]
      · simp [hlt, heq, show i > depth by omega, show i - depth ≠ 0 by omega]

/-- Level substitution acts on the external local-type assignment as well as the stored term. -/
def instantiateLocalTypes (locals : U32 → Option ConLeche.Expr)
    (params : List ConLeche.Name) (levels : List ConLeche.Level) :
    U32 → Option ConLeche.Expr :=
  fun i => (locals i).map (fun ty => ty.instantiateLevelParams params levels)

end Kernel.Proof.Terms
