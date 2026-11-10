import Proof.Inductive.ConsecutiveLocals
import Proof.Inductive.RangeTelescope

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- Consecutive binder readings determine both the mathematical interval telescope and the local-vector readings used by interval closure. The total type assignment is relevant only at binder identifiers. -/
theorem consecutive_binder_interval {checker vars locals binders}
    (types : Nat → ConLeche.Expr)
    (readings : List.Forall₂
      (BinderReading checker.en.t checker.en.env locals checker.en.locals) vars.val binders)
    (storage : ArenaWF checker.en.t.scope.nodes)
    (nonempty : 0 < binders.length)
    (agreement : ∀ binder ∈ binders, types binder.id = binder.type)
    (h : check.Checker.consecutive checker vars = ok true) :
    binders = intervalLocals types (binders[0]'nonempty).id binders.length ∧
    ∀ var : U32, (binders[0]'nonempty).id ≤ var.val →
      var.val < (binders[0]'nonempty).id + binders.length →
      ∃ ty value, checker.en.locals.val[var.val]? = some (ty, value) ∧
        ExprReads checker.en.t checker.en.env locals ty (types var.val) := by
  have ids := checker_consecutive_spec readings storage nonempty h
  constructor
  · apply List.ext_getElem (by simp [intervalLocals])
    intro index hi hi'
    have id := ids index hi
    have ty := agreement binders[index] (List.mem_of_getElem rfl)
    simp only [intervalLocals, List.getElem_map, List.getElem_range]
    rw [← id, ty]
  · intro var lower upper
    let index := var.val - (binders[0]'nonempty).id
    have hi : index < binders.length := by dsimp [index]; omega
    have id : binders[index].id = var.val := by
      rw [ids index hi]
      dsimp [index]
      omega
    obtain ⟨raw, ty, value, rawId, _, _, entry, read⟩ := binderReading_at readings index
      (by rw [readings.length_eq]; exact hi)
    have equal : raw = var := UScalar.eq_of_val_eq (rawId.symm.trans id)
    subst var
    refine ⟨ty, value, entry, ?_⟩
    have typeEq : types raw.val = binders[index].type := by
      rw [← rawId]
      exact agreement _ (List.mem_of_getElem rfl)
    rw [typeEq]
    exact read

end Kernel.Proof.Inductive
