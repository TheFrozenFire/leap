/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Builtin.Blocks
public import Metalean.SetSemantics.Consistency.Environment

/-!
# Semantic characterization of public `False`
-/

public section

universe u

namespace Metalean.False

open ZFSet

variable {ζ : Sigs} {E : Env ζ}

/-- Every modeled `False` inductive (zero constructors) denotes the empty set. -/
theorem empty (m : Env.Model.{u} E) (η : Head ζ (.inductive False.sig)) :
    m.atoms (.ind η 0 ![] ![] ![]) = ∅ :=
  (m.sound.inductivePublic η ![]).emptySort 0 rfl ![] ![]

theorem not_mem (m : Env.Model.{u} E) (η : Head ζ (.inductive False.sig)) (v : ZFSet.{u}) :
    v ∉ m.atoms (.ind η 0 ![] ![] ![]) := by
  rw [empty]
  exact notMem_empty v

theorem not_inhabited (m : Env.Model.{u} E) (η : Head ζ (.inductive False.sig)) :
    ¬ ∃ v, v ∈ m.atoms[![]]⟦Expr.false η⟧ := by
  rintro ⟨v, hv⟩
  exact not_mem m η v (by simpa [Expr.false, Expr.denote, Fin.fun_vecEmpty] using hv)

theorem mem_truth (m : Env.Model.{u} E) (η : Head ζ (.inductive False.sig)) :
    m.atoms (.ind η 0 ![] ![] ![]) ∈ truth := by
  rw [empty]
  exact falsum_mem_truth

end Metalean.False
