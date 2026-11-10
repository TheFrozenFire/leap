import Proof.Terms.ExprOps

namespace Kernel.Proof.Terms

open ConLeche (Expr)

/-- Lifting leaves a term unchanged when its loose indices lie below the cutoff. Free-local annotations are outside the stored syntax. -/
theorem liftLooseBVars_of_bvarBound_le {expression : Expr} {cutoff : Nat}
    (bounded : expression.bvarBound ≤ cutoff) (amount : Nat) :
    expression.liftLooseBVars amount cutoff = expression := by
  induction expression generalizing cutoff <;>
    simp_all [Expr.liftLooseBVars, Expr.bvarBound]

/-- Simultaneous instantiation removes the supplied loose indices. Closed arguments introduce no loose indices at any traversal depth. -/
theorem instantiateMany_bvarBound {expression : Expr} {values : List Expr} {depth : Nat}
    (bounded : expression.bvarBound ≤ depth + values.length)
    (closed : ∀ value ∈ values, value.bvarBound = 0) :
    (instantiateMany values depth expression).bvarBound ≤ depth := by
  induction expression generalizing depth with
  | bvar index =>
    simp only [Expr.bvarBound] at bounded
    simp only [instantiateMany]
    split
    · simp only [Expr.bvarBound]; omega
    · split
      · rw [liftLooseBVars_of_bvarBound_le (by rw [closed _ (List.getElem_mem _)])]
        rw [closed _ (List.getElem_mem _)]
        omega
      · simp only [Expr.bvarBound]; omega
  | fvar | sort | const | lit => simp [instantiateMany, Expr.bvarBound]
  | app f a ihf iha =>
    simp only [Expr.bvarBound, Nat.max_le] at bounded
    exact Nat.max_le.mpr ⟨ihf bounded.1, iha bounded.2⟩
  | lam a b iha ihb | forallE a b iha ihb =>
    simp only [Expr.bvarBound, Nat.max_le] at bounded
    have ha := iha bounded.1
    have hb := ihb (depth := depth + 1) (by omega)
    simp only [instantiateMany, Expr.bvarBound, Nat.max_le]
    exact ⟨ha, by omega⟩
  | letE a v b iha ihv ihb =>
    simp only [Expr.bvarBound, Nat.max_le] at bounded
    have ha := iha bounded.1.1
    have hv := ihv bounded.1.2
    have hb := ihb (depth := depth + 1) (by omega)
    simp only [instantiateMany, Expr.bvarBound, Nat.max_le]
    exact ⟨⟨ha, hv⟩, by omega⟩
  | proj nm index a ih => exact ih bounded

/-- Substituting every remaining binder by a closed argument yields a closed stored term. -/
theorem instantiateMany_bvarBound_zero {expression : Expr} {values : List Expr}
    (bounded : expression.bvarBound ≤ values.length)
    (closed : ∀ value ∈ values, value.bvarBound = 0) :
    (instantiateMany values 0 expression).bvarBound = 0 := by
  exact Nat.eq_zero_of_le_zero (instantiateMany_bvarBound (by simpa using bounded) closed)

end Kernel.Proof.Terms
