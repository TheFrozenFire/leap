import Proof.Inductive.TelescopeRefinement

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- Lifting bound indices retains the number of leading syntactic Π binders. -/
theorem piArity_lift (expr : ConLeche.Expr) (amount depth : Nat) :
    piArity (expr.liftLooseBVars amount depth) = piArity expr := by
  induction expr generalizing depth <;> simp_all [ConLeche.Expr.liftLooseBVars, piArity]
  split <;> rfl

/-- Simultaneous instantiation with values having no leading Π cannot introduce additional telescope binders. This includes every typed local allocated by the checker. -/
theorem piArity_instantiateMany (expr : ConLeche.Expr) (values : List ConLeche.Expr)
    (nonPi : ∀ value ∈ values, piArity value = 0) (depth : Nat) :
    piArity (Terms.instantiateMany values depth expr) = piArity expr := by
  induction expr generalizing depth with
  | bvar index =>
    simp only [Terms.instantiateMany]
    split
    · rfl
    · split
      · rw [piArity_lift]
        exact nonPi _ (List.getElem_mem _)
      · rfl
  | forallE a b iha ihb => simp only [Terms.instantiateMany, piArity, ihb]
  | _ => rfl

/-- Values supplied by the callback satisfy every predicate established by its acceptance relation, in their original traversal order. -/
theorem TelescopeOpened.values {accept accumulated source values result}
    (opened : TelescopeOpened accept accumulated source values result)
    (property : ConLeche.Expr → Prop)
    (accepts : ∀ accumulated domain value, accept accumulated domain (some value) → property value) :
    ∀ value ∈ values, property value := by
  induction opened with
  | exhausted _ => simp
  | stopped _ => simp
  | step accepted tail ih =>
    intro value member
    rcases List.mem_cons.mp member with rfl | member
    · exact accepts _ _ _ accepted
    · exact ih value member

/-- Telescope opening splits the original Π arity between the values it consumes and its residual expression, when both accumulated and newly supplied values are non-Π. -/
theorem TelescopeOpened.arity {accept accumulated source values result}
    (opened : TelescopeOpened accept accumulated source values result)
    (initial : ∀ value ∈ accumulated, piArity value = 0)
    (supplied : ∀ accumulated domain value, accept accumulated domain (some value) → piArity value = 0) :
    piArity source = values.length + piArity result := by
  induction opened with
  | @exhausted accumulated source exhausted =>
    simp only [List.length_nil, Nat.zero_add, piArity_instantiateMany source accumulated initial]
  | @stopped accumulated a b accepted =>
    simp only [List.length_nil, Nat.zero_add, piArity_instantiateMany _ accumulated initial]
  | @step accumulated a b value suffix rest accepted tail ih =>
    have extended : ∀ expr ∈ accumulated ++ [value], piArity expr = 0 := by
      intro expr member
      rcases List.mem_append.mp member with old | fresh
      · exact initial expr old
      · obtain rfl := List.mem_singleton.mp fresh
        exact supplied _ _ _ accepted
    have count := ih extended
    simp only [piArity, List.length_cons]
    omega

/-- A callback that always supplies a value consumes exactly the original syntactic Π prefix. This count is independent of allocation and of the supplied values' types. -/
theorem TelescopeOpened.full_count {accept accumulated source values result}
    (opened : TelescopeOpened accept accumulated source values result)
    (continues : ∀ accumulated domain, ¬ accept accumulated domain none) :
    values.length = piArity source := by
  induction opened with
  | @exhausted accumulated source exhausted =>
    cases source <;> try rfl
    exact (exhausted _ _ rfl).elim
  | stopped accepted => exact (continues _ _ accepted).elim
  | step accepted tail ih => simpa only [List.length_cons, piArity] using congrArg (· + 1) ih

end Kernel.Proof.Inductive
