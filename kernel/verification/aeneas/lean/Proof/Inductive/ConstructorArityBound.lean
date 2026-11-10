import Proof.Inductive.ConstructorFieldArity

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- A syntactic Π prefix follows strictly decreasing body handles, so its length fits the source handle's index. -/
theorem piArity_le_handle {terms environment locals handle expr}
    (valid : Terms.TermsWF terms environment locals)
    (reading : ExprReads terms environment locals handle expr) : piArity expr ≤ handle.val := by
  induction reading with
  | pi stored _ _ domain body =>
    have order := valid.earlier _ _ stored
    simp only [Terms.Earlier] at order
    simp only [piArity]
    omega
  | _ => simp [piArity]

/-- A constructor's source-arity certificate bounds its declared field count by the projection-index representation. -/
theorem constructor_fields_bound {terms environment locals source params} {ctor : inductive.Ctor}
    (valid : Terms.TermsWF terms environment locals)
    (reading : ExprReads terms environment locals ctor.d.ty source)
    (arity : params + ctor.fields.val = piArity source) : ctor.fields.val ≤ U32.max := by
  have bound := piArity_le_handle valid reading
  have handleBound : ctor.d.ty.val ≤ U32.max := by scalar_tac
  omega

/-- Source-arity agreement identifies the generated field vector's count with the constructor's declared count, even though generation allocates its own locals. -/
theorem ctor_fields_count_of_source_arity
    {before after ctor params fields rest environment locals source values}
    (names : Levels.NamesInjective environment.name_keys)
    (total : ∀ index, ∃ type, locals index = some type)
    (environmentEq : before.en.env = environment)
    (invariant : Terms.StoreInvariant before.en.t environment locals)
    (reading : ExprReads before.en.t environment locals ctor.d.ty source)
    (paramsRead : List.Forall₂ (ExprReads before.en.t environment locals) params.val values)
    (nonPi : ∀ value ∈ values, piArity value = 0)
    (arity : params.val.length + ctor.fields.val = piArity source)
    (run : inductive.ctor_fields before ctor params = ok (.Ok (fields, rest), after)) :
    fields.val.length = ctor.fields.val ∧ ctor.fields.val ≤ U32.max ∧
      after.en.env = environment ∧ Terms.StoreInvariant after.en.t environment locals ∧
      ReadingExtends before.en.t after.en.t environment environment := by
  obtain ⟨count, environmentAfter, preserved, growth⟩ :=
    ctor_fields_arity names total environmentEq invariant reading paramsRead nonPi run
  exact ⟨by omega, constructor_fields_bound invariant.terms reading arity,
    environmentAfter, preserved, growth⟩

end Kernel.Proof.Inductive
