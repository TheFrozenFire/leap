import Proof.Terms.Substitution

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- The public substitution adapter returns the con-leche instance and preserves its memo and the term invariant. -/
theorem subst_at_of_memo {t env locals e value depth result t' x v}
    (hw : TermsWF t env locals) (hm : SubstMemoWF t env locals t.scope.subst_cache)
    (hx : ExprReads t env locals e x) (hv : ExprReads t env locals value v)
    (h : term.Terms.subst_at t e value depth = ok (result, t')) :
    TermsWF t' env locals ∧ ReadingExtends t t' env env ∧
      SubstMemoWF t' env locals t'.scope.subst_cache ∧
      ExprReads t' env locals result (x.instantiate1Lift v depth.val) := by
  unfold term.Terms.subst_at term.scope_adapter.single scope_backend.Storage.single at h
  obtain ⟨⟨out, next⟩, hs, h⟩ := bind_eq_ok h
  obtain ⟨index, he, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hr := subst_spec t env locals value t.scope e depth (out, next) x v hw hm hx hv hs
  refine ⟨hr.wf, ⟨hr.extension, .refl _, .refl _⟩, hr.memo, hr.reads result ?_⟩
  cases out <;> simp_all [core.option.Option.expect, Result.ofOption]

/-- Substitution at the innermost binder implements con-leche's lifted single instantiation. -/
theorem terms_subst_of_memo {t env locals e value result t' x v}
    (hw : TermsWF t env locals) (hm : SubstMemoWF t env locals t.scope.subst_cache)
    (hx : ExprReads t env locals e x) (hv : ExprReads t env locals value v)
    (h : term.Terms.subst t e value = ok (result, t')) :
    TermsWF t' env locals ∧ ReadingExtends t t' env env ∧
      SubstMemoWF t' env locals t'.scope.subst_cache ∧
      ExprReads t' env locals result (x.instantiate1Lift v 0) := by
  exact subst_at_of_memo hw hm hx hv h

end Kernel.Proof.Terms
