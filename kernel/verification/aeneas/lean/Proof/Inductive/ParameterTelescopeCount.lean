import Proof.Inductive.TelescopeArity

namespace Kernel.Proof.Inductive

/-- Parameter substitution supplies the next captured parameter and stops when the vector is exhausted. -/
def ParameterTelescopeAccept (params : List ConLeche.Expr) (accumulated : List ConLeche.Expr)
    (_ : ConLeche.Expr) (value : Option ConLeche.Expr) : Prop := value = params[accumulated.length]?

/-- Parameter-prefix opening cannot consume more parameters than its captured vector contains. -/
theorem TelescopeOpened.parameter_bound {params accumulated source values result}
    (opened : TelescopeOpened (ParameterTelescopeAccept params) accumulated source values result)
    (initial : accumulated.length ≤ params.length) :
    accumulated.length + values.length ≤ params.length := by
  induction opened with
  | exhausted _ | stopped _ => simpa only [List.length_nil, Nat.add_zero] using initial
  | @step accumulated a b value suffix rest accepted tail ih =>
    have inBounds : accumulated.length < params.length := (List.getElem?_eq_some_iff.mp accepted.symm).1
    have extended : (accumulated ++ [value]).length ≤ params.length := by
      simp only [List.length_append, List.length_singleton]
      omega
    have bound := ih extended
    simp only [List.length_append, List.length_cons] at bound ⊢
    omega

/-- Non-Π parameter values retain the source's complete syntactic arity while its parameter prefix is opened. -/
theorem TelescopeOpened.parameter_arity {params source values result}
    (opened : TelescopeOpened (ParameterTelescopeAccept params) [] source values result)
    (nonPi : ∀ value ∈ params, piArity value = 0) :
    piArity source = values.length + piArity result := by
  apply opened.arity (by simp)
  intro accumulated domain value accepted
  exact nonPi value (List.mem_of_getElem? accepted.symm)

end Kernel.Proof.Inductive
