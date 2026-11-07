import Proof.Inductive.SuppliedRecursorRefinement
import Proof.Inductive.SuppliedFlags

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

open Nbe

/-- Structural equality of two readable handles persists across arena growth. The source reading fixes their syntax even when new expressions are allocated. -/
theorem SameTerms.mono {t t' environment environment' locals actual expected expr}
    (same : SameTerms t environment locals actual expected)
    (source : ExprReads t environment locals actual expr)
    (growth : ReadingExtends t t' environment environment') :
    SameTerms t' environment' locals actual expected := by
  intro value reading
  have equal := (source.mono growth).functional reading
  subst value
  exact (same expr source).mono growth

/-- Positive rule flags give structural equality for every covered triple, in the final term storage. -/
theorem RuleFlagsSound.coverage {t t' environment environment' locals rhss rules flags}
    (sound : RuleFlagsSound t environment locals rhss rules flags)
    (sources : ∀ rhs ∈ rhss, ∃ expr, ExprReads t environment locals rhs expr)
    (growth : ReadingExtends t t' environment environment') :
    ∀ entry ∈ (rhss.zip rules).zip flags, entry.2 = true →
      SameTerms t' environment' locals entry.1.1 entry.1.2.rhs := by
  intro entry member positive
  obtain ⟨index, atIndex⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨pairAt, flagAt⟩ := List.getElem?_zip_eq_some.mp atIndex
  obtain ⟨rhsAt, ruleAt⟩ := List.getElem?_zip_eq_some.mp pairAt
  obtain ⟨expr, reading⟩ := sources entry.1.1 (List.mem_of_getElem? rhsAt)
  exact (sound index entry.1.1 entry.1.2 (positive ▸ flagAt) rhsAt ruleAt).mono reading growth

/-- All supplied signature and rule comparisons have actual structural equality or full typing and conversion evidence; Boolean flags carry no unresolved obligation. -/
theorem SuppliedCheckedAt.resolve {W Δ σ after locals tySame actual expected rhss rules flags} {before : nbe.Engine}
    (checked : SuppliedCheckedAt W Δ σ after locals tySame actual expected ((rhss.zip rules).zip flags))
    (sameType : tySame = true → SameTerms before.t before.env locals actual expected.ty)
    (typeRead : ∃ expr, ExprReads before.t before.env locals actual expr)
    (ruleFlags : RuleFlagsSound before.t before.env locals rhss rules flags)
    (ruleReads : ∀ rhs ∈ rhss, ∃ expr, ExprReads before.t before.env locals rhs expr)
    (growth : ReadingExtends before.t after.t before.env after.env) :
    (SameTerms after.t after.env locals actual expected.ty ∨
      CheckedTypeConversion W Δ σ after.t after.env actual expected.ty) ∧
    List.Forall (fun entry => SameTerms after.t after.env locals entry.1.1 entry.1.2.rhs ∨
      CheckedConversion W Δ σ after.t after.env locals entry.1.1 entry.1.2.rhs)
      ((rhss.zip rules).zip flags) := by
  change (_ ∨ _) ∧ List.Forall _ _ at checked
  constructor
  · rcases checked.1 with positive | conversion
    · obtain ⟨expr, reading⟩ := typeRead
      exact .inl ((sameType positive).mono reading growth)
    · exact .inr conversion
  · rw [List.forall_iff_forall_mem] at checked ⊢
    intro entry member
    rcases checked.2 entry member with positive | conversion
    · exact .inl (ruleFlags.coverage ruleReads growth entry member positive)
    · exact .inr conversion

end Kernel.Proof.Inductive
