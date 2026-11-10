import Proof.Nbe.ConversionDispatchFootprint
import Proof.Nbe.Congruent

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Recording a congruence verdict changes only comparison tables. -/
theorem record_congruence_prefix_tables {store store' : nbe.Store} {eager key verdict decided}
    (call : nbe.Store.record_congruence store eager key verdict decided = ok store') :
    store'.locals = store.locals ∧ store'.eval = store.eval ∧ store'.local_ids = store.local_ids ∧
      ∃ equal unequal incongruent, store' = {store with equal, unequal, incongruent} := by
  unfold nbe.Store.record_congruence at call
  cases verdict
  · simp only [Bool.false_eq_true, ite_false] at call
    cases decided
    · cases Result.ok_injective call
      exact ⟨rfl, rfl, rfl, _, _, _, rfl⟩
    · obtain ⟨⟨tab, back⟩, _, call⟩ := bind_eq_ok call
      obtain ⟨tab', _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact ⟨rfl, rfl, rfl, _, _, _, rfl⟩
  · simp only [ite_true] at call
    obtain ⟨⟨tab, back⟩, _, call⟩ := bind_eq_ok call
    obtain ⟨tab', _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨rfl, rfl, rfl, _, _, _, rfl⟩

/-- Budget tests, closure identity and congruence-cache recording preserve the recursive comparison's prefix. -/
theorem congruent_footprint_body {W names fs}
    (step : CongruentFootprintContract W names (Proof.Core.congruent_step fs)) :
    CongruentFootprintContract W names (Proof.Core.congruent (Proof.Core.body fs)) := by
  intro self x y budget out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  dsimp only [Proof.Core.congruent, Proof.Core.body] at call
  simp only [nbe.V.Insts.CoreCmpPartialEqV.eq, bind_ok] at call
  split at call
  · cases Result.ok_injective call
    exact ⟨.refl _ _, prefixes⟩
  · split at call
    · cases Result.ok_injective call
      exact ⟨.refl _ _, prefixes⟩
    · obtain ⟨budget1, _, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨eager, _, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      split at call
      · cases Result.ok_injective call
        exact ⟨.refl _ _, prefixes⟩
      · obtain ⟨⟨same, en⟩, compared, call⟩ := bind_eq_ok call
        have engine : en = self := (same_closure_read compared inv hx hy).1
        subst en
        cases same with
        | Err err =>
          cases Result.ok_injective call
          exact ⟨.refl _ _, prefixes⟩
        | Ok same =>
          repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
          split at call
          · cases Result.ok_injective call
            exact ⟨.refl _ _, prefixes⟩
          · obtain ⟨_, _, call⟩ := bind_eq_ok call
            obtain ⟨_, _, call⟩ := bind_eq_ok call
            split at call
            · cases Result.ok_injective call
              exact ⟨.refl _ _, prefixes⟩
            · obtain ⟨⟨result, en1, budget2⟩, stepped, call⟩ := bind_eq_ok call
              obtain ⟨foot, prefixes1⟩ := step self x y budget1 _ stepped G Δ a b inv hx hy ba bb ux uy
                n prefixes withinA withinB
              cases result with
              | Err err =>
                repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
                cases Result.ok_injective call
                exact ⟨foot, prefixes1⟩
              | Ok verdict =>
                repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
                obtain ⟨store, recorded, call⟩ := bind_eq_ok call
                cases Result.ok_injective call
                obtain ⟨locals, eval, ids, equal, unequal, incongruent, rfl⟩ := record_congruence_prefix_tables recorded
                exact ⟨foot, prefixes1.transfer (comparisons_store_extends _ _ _ _) rfl rfl⟩

end Kernel.Proof.Nbe
