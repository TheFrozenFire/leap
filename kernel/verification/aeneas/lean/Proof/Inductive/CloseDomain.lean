import Proof.Inductive.RangeTelescope

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- The interval-closing optimization abstracts a binder's domain over exactly its preceding local identifiers. -/
theorem abstract_binder_domain_spec {before after environment locals handle out low current domain}
    (hi : Levels.NamesInjective environment.name_keys)
    (hw : Terms.StoreInvariant before environment locals)
    (hr : ExprReads before environment locals handle domain)
    (ordered : low.val ≤ current.val)
    (h : (if current > low then do
      let previous ← current - 1#u32
      let (closed, terms) ← term.Terms.abstract_range before handle low previous
      ok (terms, closed)
      else ok (before, handle)) = ok (after, out)) :
    Terms.StoreInvariant after environment locals ∧
    ReadingExtends before after environment environment ∧
    ExprReads after environment locals out (domain.abstractRange low.val (current.val - low.val) 0) := by
  split at h
  · obtain ⟨previous, hp, h⟩ := bind_eq_ok h
    obtain ⟨⟨closed, terms⟩, ha, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨_, growth, read⟩ := Terms.abstract_range_spec hi hw.terms hr ha
    have subtract := UScalar.sub_equiv current 1#u32
    rw [hp] at subtract
    simp only [Result.match.ok] at subtract
    have count : previous.val + 1 - low.val = current.val - low.val := by scalar_tac
    exact ⟨hw.abstract_range hi hr ha, growth, by simpa only [count] using read⟩
  · next hle =>
    cases Result.ok_injective h
    have equal : current.val = low.val := by scalar_tac
    rw [equal, Nat.sub_self, abstract_interval_zero]
    exact ⟨hw, Terms.readingExtends_refl _ _, hr⟩

end Kernel.Proof.Inductive
