import Proof.Terms.StoreInvariant
import Proof.Levels.Parameters

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- Formal universe construction retains the exact term scope arena. -/
theorem parameter_levels_scope {before after params levels}
    (run : term.Terms.param_levels before params = ok (levels, after)) :
    after.scope = before.scope := by
  unfold term.Terms.param_levels at run
  obtain ⟨_, _, run⟩ := Proof.Fixpoint.bind_eq_ok run
  cases Result.ok_injective run
  rfl

/-- Constructing a declaration's parameter universes extends the term-universe arena, preserves every persistent term-store invariant, and returns the structural parameter levels in declaration order. -/
theorem parameter_levels_spec {before after environment locals params names levels}
    (hw : Terms.StoreInvariant before environment locals)
    (hp : Levels.ParamsRead environment.name_keys params.val names)
    (h : term.Terms.param_levels before params = ok (levels, after)) :
    Terms.StoreInvariant after environment locals ∧
    ReadingExtends before after environment environment ∧
    List.Forall₂ (LevelReads environment.name_keys after.u.levels) levels.val (names.map .param) := by
  unfold term.Terms.param_levels at h
  obtain ⟨⟨result, universes⟩, hu, h⟩ := Proof.Fixpoint.bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨invariant, growth, readings⟩ := Levels.param_levels_spec hw.terms.levels hp hu
  exact ⟨hw.levels invariant growth, ⟨.refl _, growth, .refl _⟩, readings⟩

end Kernel.Proof.Inductive
