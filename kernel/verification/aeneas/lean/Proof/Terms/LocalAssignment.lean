import Proof.Terms.Invariant

open Aeneas Aeneas.Std Kernel.Proof.Spec

namespace Kernel.Proof.Terms

/-- Extending a free-local assignment preserves the exact syntax of every existing reading. -/
theorem exprReads_locals_mono {t environment locals locals' e expr}
    (read : ExprReads t environment locals e expr)
    (extension : ∀ i type, locals i = some type → locals' i = some type) :
    ExprReads t environment locals' e expr := by
  induction read with
  | bound node => exact .bound node
  | free node type => exact .free node (extension _ _ type)
  | sort node level => exact .sort node level
  | const node named levels => exact .const node named levels
  | app node _ _ ihf iha => exact .app node ihf iha
  | lam node _ _ ihd ihb => exact .lam node ihd ihb
  | pi node _ _ ihd ihb => exact .pi node ihd ihb
  | letE node _ _ _ ihd ihv ihb => exact .letE node ihd ihv ihb
  | proj node named _ ih => exact .proj node named ih
  | nat node read => exact .nat node read
  | str node => exact .str node

/-- A term arena retains its invariant when missing free-local assignments acquire types. -/
theorem TermsWF.locals_mono {t environment locals locals'}
    (valid : TermsWF t environment locals)
    (extension : ∀ i type, locals i = some type → locals' i = some type) :
    TermsWF t environment locals' := by
  refine ⟨valid.levels, valid.lengths, valid.earlier, ?_, ?_, valid.nodes, valid.metas⟩
  · intro e node stored
    obtain ⟨expr, read⟩ := valid.reads e node stored
    exact ⟨expr, exprReads_locals_mono read extension⟩
  · intro e expr metadata read stored
    obtain ⟨node, occupied, _⟩ := exprReads_node read
    obtain ⟨original, originalRead⟩ := valid.reads e node occupied
    have eq := (exprReads_locals_mono originalRead extension).functional read
    rw [← eq]
    exact valid.metadata e original metadata originalRead stored

/-- Every well-formed arena admits an assignment covering every free-local index. -/
theorem TermsWF.total_locals {t environment locals} (valid : TermsWF t environment locals) :
    ∃ locals', (∀ i, (locals' i).isSome) ∧ TermsWF t environment locals' := by
  let full := fun i => (locals i).or (some (.sort .zero))
  refine ⟨full, ?_, valid.locals_mono ?_⟩
  · intro i
    simp only [full]
    cases locals i <;> rfl
  · intro i type assigned
    simp [full, assigned]

end Kernel.Proof.Terms
