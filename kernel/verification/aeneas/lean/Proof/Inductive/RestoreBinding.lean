import Proof.Inductive.CheckerBinding
import Proof.Inductive.CheckerCreation

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Nested restoration closes its saved parameter telescope with the selected binder kind, retains the source environment, and preserves the complete term-store invariant. Checker creation and ownership transfers are discharged from their generated bodies. -/
theorem nested_bind_spec {nested before after handle out lambda locals expr binders}
    (types : Nat → ConLeche.Expr)
    (hi : Levels.NamesInjective before.env.name_keys)
    (hw : Terms.StoreInvariant before.t before.env locals)
    (hr : ExprReads before.t before.env locals handle expr)
    (bounded : nested.params.val.length ≤ U32.max)
    (readings : List.Forall₂ (BinderReading before.t before.env locals nested.locals) nested.params.val binders)
    (agreement : ∀ binder ∈ binders, types binder.id = binder.type)
    (h : inductive.Nested.bind nested before handle lambda = ok (out, after)) :
    after = {before with t := after.t, checks := after.checks} ∧
    Terms.StoreInvariant after.t before.env locals ∧
    ReadingExtends before.t after.t before.env before.env ∧
    ExprReads after.t before.env locals out
      (if lambda then bindLambda binders expr else bindPi binders expr) := by
  unfold inductive.Nested.bind at h
  obtain ⟨⟨terms, replacement⟩, ht, h⟩ := bind_eq_ok h
  have ht' : terms = before.t := mem_take_original ht
  subst terms
  obtain ⟨⟨store, replacement⟩, hs, h⟩ := bind_eq_ok h
  have hs' : store = before.checks := mem_take_original hs
  subst store
  obtain ⟨params, hp, h⟩ := bind_eq_ok h
  have hp' := Reader.vec_clone_result (clone := core.clone.CloneU32) (fun _ => rfl) hp
  subst params
  obtain ⟨checker, hc, h⟩ := bind_eq_ok h
  obtain ⟨terms, environment, _, _, _, _⟩ := checker_new_shape hc
  obtain ⟨context, hcontext, h⟩ := bind_eq_ok h
  have hcontext' := Reader.vec_clone_result
    (clone := BuiltinClone (U32 × Option U32)) (fun _ => rfl) hcontext
  subst context
  obtain ⟨⟨closed, checked⟩, hb, h⟩ := bind_eq_ok h
  obtain ⟨_, invariant, growth, read⟩ := checker_bind_spec types
    (by simpa only [environment] using hi)
    (by simpa only [terms, environment] using hw)
    (by simpa only [terms, environment] using hr)
    (by simpa [alloc.vec.Vec.deref] using bounded)
    (by simpa [terms, environment, alloc.vec.Vec.deref] using readings)
    agreement hb
  simp only [check.Checker.into_parts, nbe.Engine.into_parts, bind_ok] at h
  cases Result.ok_injective h
  exact ⟨rfl, by simpa only [environment] using invariant,
    by simpa only [terms, environment] using growth,
    by simpa only [environment] using read⟩

end Kernel.Proof.Inductive
