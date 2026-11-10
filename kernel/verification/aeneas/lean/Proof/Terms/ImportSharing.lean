import Proof.Terms.Sharing

/-!
Imported compound nodes occupy distinct handles even when their immediate syntax agrees. Hash-consing completeness therefore applies to canonical interned representatives and construction requests. Scope caches are keyed by handles, positive hits carry reading proofs, and negative caches assert no semantic fact; duplicate imported readings do not require handle injectivity.
-/

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- Importing an application appends it directly to storage. -/
theorem import_app_appends {t t' a b index}
    (h : term.Terms.import_compound t (.App a b) = ok (index, t')) :
    ∃ metadata, scope_backend.Storage.append t.scope (.App a b) metadata =
      ok (index, t'.scope) := by
  unfold term.Terms.import_compound at h
  simp only [bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  all_goals
    obtain ⟨⟨result, next⟩, ha, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨_, ha⟩

/-- Equal imported applications occupy distinct consecutive handles. -/
theorem repeated_import_app_distinct {t t' t'' a b first second}
    (hw : BaseWF (alloc.sync.Arc.deref t.scope.nodes.base))
    (hfirst : term.Terms.import_compound t (.App a b) = ok (first, t'))
    (hsecond : term.Terms.import_compound t' (.App a b) = ok (second, t'')) :
    second.val = first.val + 1 ∧ first ≠ second := by
  obtain ⟨_, ha⟩ := import_app_appends hfirst
  obtain ⟨_, hb⟩ := import_app_appends hsecond
  obtain ⟨hi, hn, _⟩ := append_spec hw ha
  have hw' := append_base_wf hw ha
  obtain ⟨hj, _, _⟩ := append_spec hw' hb
  have hnext : second.val = first.val + 1 := by
    simp only [hj, hn, List.length_append, List.length_singleton, hi]
  refine ⟨hnext, ?_⟩
  intro heq
  subst second
  omega

end Kernel.Proof.Terms
