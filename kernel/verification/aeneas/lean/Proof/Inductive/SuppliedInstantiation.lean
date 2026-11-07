import Proof.Inductive.SuppliedMetadata
import Proof.Terms.StoreInvariant
import Proof.Terms.UniversePublic

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

private theorem pushed_values {α : Type} {before after : alloc.vec.Vec α} {value : α}
    (h : alloc.vec.Vec.push before value = ok after) : after.val = before.val ++ [value] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

/-- Supplied computation-rule instantiation processes every rule in order, preserves all persistent term-store invariants, and reads each resulting body as the source body with the selected universe parameters substituted. Universe normalization is compared at every valuation. -/
theorem supplied_rules_instantiate (params levels : alloc.vec.Vec U32) :
    ∀ iter before accumulated after result locals keys values bodies accumulatedBodies,
      Levels.NamesInjective before.env.name_keys →
      Terms.StoreInvariant before.t before.env locals →
      Levels.ParamsRead before.env.name_keys params.val keys →
      List.Forall₂ (LevelReads before.env.name_keys before.t.u.levels) levels.val values →
      List.Forall₂ (fun rule body => ExprReads before.t before.env locals rule.rhs body ∧ body.hasFvar = false)
        (iter.slice.val.drop iter.i) bodies →
      List.Forall₂ (Terms.EvalExprReads before.t before.env locals) accumulated.val accumulatedBodies →
      inductive.verify_rec_loop0_loop0 iter before params levels accumulated = ok (after, result) →
      after = {before with t := after.t} ∧
      ReadingExtends before.t after.t before.env before.env ∧
      Terms.StoreInvariant after.t before.env locals ∧
      List.Forall₂ (Terms.EvalExprReads after.t before.env locals) result.val
        (accumulatedBodies ++ bodies.map (fun body => body.instantiateLevelParams keys values)) := by
  partial_induct inductive.verify_rec_loop0_loop0
  intro rec ih iter before accumulated after result locals keys values bodies accumulatedBodies hi hw hp hl hr ha h
  dsimp only at h
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · next bound =>
    rw [List.drop_eq_getElem_cons bound] at hr
    cases hr with
    | cons head tail =>
      simp only [bind_ok] at h
      obtain ⟨⟨instantiated, terms⟩, hs, h⟩ := bind_eq_ok h
      obtain ⟨pushed, hv, h⟩ := bind_eq_ok h
      obtain ⟨_, growth, _, read⟩ := Terms.instantiate_levels_of_memo hi hw.terms hw.instances head.1 head.2
        (by simpa [alloc.vec.Vec.deref] using hp)
        (by simpa [alloc.vec.Vec.deref] using hl) hs
      have invariant := hw.instantiate_levels hi head.1 head.2
        (by simpa [alloc.vec.Vec.deref] using hp)
        (by simpa [alloc.vec.Vec.deref] using hl) hs
      have pushedRead := List.rel_append (ha.imp fun _ _ h => h.mono growth) (.cons read .nil)
      dsimp only at pushedRead
      rw [← pushed_values hv] at pushedRead
      obtain ⟨frame, more, invariant', read'⟩ := ih _ {before with t := terms} pushed after result
        locals keys values _ _ hi invariant hp
        (hl.imp fun _ _ h => h.mono (.refl _) growth.levels)
        (tail.imp fun _ _ h => ⟨h.1.mono growth, h.2⟩) pushedRead h
      exact ⟨by simpa using frame, Terms.readingExtends_trans growth more, invariant',
        by simpa [List.append_assoc] using read'⟩
  · simp only [bind_ok] at h
    cases Result.ok_injective h
    have bound : iter.slice.val.length ≤ iter.i := by scalar_tac
    rw [List.drop_eq_nil_of_le bound] at hr
    cases hr
    exact ⟨rfl, Terms.readingExtends_refl _ _, hw, by simpa using ha⟩

end Kernel.Proof.Inductive
