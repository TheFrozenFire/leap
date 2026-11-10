import Proof.Native.BuiltinConstruction

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Native

/-- Universe-successor construction preserves the complete syntax invariant
and exposes its exact level reading. -/
theorem builtin_successor_levels {before after : term.Terms} {environment locals index level result}
    (invariant : Terms.StoreInvariant before environment locals)
    (reading : LevelReads environment.name_keys before.u.levels index level)
    (run : term.Terms.succ before index = ok (result, after)) :
    Terms.StoreInvariant after environment locals ∧
      ReadingExtends before after environment environment ∧
      LevelReads environment.name_keys after.u.levels result (.succ level) := by
  unfold term.Terms.succ at run
  obtain ⟨⟨value, universes⟩, built, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  obtain ⟨growth, stored⟩ := Levels.succ_spec invariant.terms.levels.storage reading built
  have valid := Levels.level_wf invariant.terms.levels (.succ reading) built
  exact ⟨invariant.levels valid growth, ⟨.refl _, growth, .refl _⟩, stored⟩

/-- Sort construction retains all persistent syntax invariants and its exact
universe level. -/
theorem builtin_sort_reads {before after : term.Terms} {environment locals index level result}
    (invariant : Terms.StoreInvariant before environment locals)
    (names : Levels.NamesInjective environment.name_keys)
    (reading : LevelReads environment.name_keys before.u.levels index level)
    (run : term.Terms.node before (.Sort index) = ok (result, after)) :
    Terms.StoreInvariant after environment locals ∧
      ReadingExtends before after environment environment ∧
      ExprReads after environment locals result (.sort level) := by
  obtain ⟨growth, stored⟩ := Terms.node_spec invariant.terms.nodes (.sort reading) run
  exact ⟨invariant.node names (.sort reading) run, growth, stored⟩

end Kernel.Proof.Native
