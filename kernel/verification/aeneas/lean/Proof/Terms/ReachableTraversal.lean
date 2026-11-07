import Proof.Terms.Reachable

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint
open Kernel.Proof.Levels (NamesInjective ParamsRead)

namespace Kernel.Proof.Terms

/-- Single substitution in a reachable store refines con-leche instantiation without an input-cache premise. -/
theorem subst_at_spec {t env locals e value depth result t' x v}
    (hi : NamesInjective env.name_keys) (hw : StoreReachable env locals t)
    (hx : ExprReads t env locals e x) (hv : ExprReads t env locals value v)
    (h : term.Terms.subst_at t e value depth = ok (result, t')) :
    StoreReachable env locals t' ∧ ReadingExtends t t' env env ∧
      ExprReads t' env locals result (x.instantiate1Lift v depth.val) := by
  have hs := hw.invariant hi
  obtain ⟨_, he, _, hr⟩ := subst_at_of_memo hs.terms hs.scopes.subst hx hv h
  exact ⟨hw.subst_at hx hv h, he, hr⟩

/-- Substitution at the innermost binder has no cache-soundness premise on reachable stores. -/
theorem terms_subst_spec {t env locals e value result t' x v}
    (hi : NamesInjective env.name_keys) (hw : StoreReachable env locals t)
    (hx : ExprReads t env locals e x) (hv : ExprReads t env locals value v)
    (h : term.Terms.subst t e value = ok (result, t')) :
    StoreReachable env locals t' ∧ ReadingExtends t t' env env ∧
      ExprReads t' env locals result (x.instantiate1Lift v 0) :=
  subst_at_spec hi hw hx hv h

/-- Simultaneous substitution in a reachable store uses its own sound caches and preserves reachability. -/
theorem subst_many_spec {t env locals values xs e x result t'}
    (hi : NamesInjective env.name_keys) (hw : StoreReachable env locals t)
    (hr : ExprReads t env locals e x)
    (ha : List.Forall₂ (ExprReads t env locals) values.val xs)
    (h : term.Terms.subst_many t e values = ok (result, t')) :
    StoreReachable env locals t' ∧ ReadingExtends t t' env env ∧
      ExprReads t' env locals result (instantiateMany xs 0 x) := by
  have hs := hw.invariant hi
  obtain ⟨_, he, hout⟩ := subst_many_of_memo hs.terms hs.scopes.block hs.scopes.subst hr ha h
  exact ⟨hw.subst_many hr ha h, he, hout⟩

/-- Single-local abstraction in reachable storage derives both cache soundness and canonical-target uniqueness. -/
theorem abstract_free_spec {t env locals e x var ty depth result t'}
    (hi : NamesInjective env.name_keys) (hw : StoreReachable env locals t)
    (hl : locals var = some ty) (hr : ExprReads t env locals e x)
    (h : term.Terms.abstract_free t e var depth = ok (result, t')) :
    StoreReachable env locals t' ∧ ReadingExtends t t' env env ∧
      ExprReads t' env locals result (x.abstract1 var.val depth.val) := by
  have hs := hw.invariant hi
  obtain ⟨_, he, _, hout⟩ := abstract_free_of_memo hi hs.terms hs.scopes.abstract hl hr hs.frees h
  exact ⟨hw.abstract_free hl hr h, he, hout⟩

/-- Universe instantiation in reachable storage derives the persistent memo's soundness. Declaration terms have no free locals; readings identify levels by their values at every valuation. -/
theorem instantiate_levels_spec {t env locals e x ps us ks vs result t'}
    (hi : NamesInjective env.name_keys) (hw : StoreReachable env locals t)
    (hr : ExprReads t env locals e x) (hf : x.hasFvar = false)
    (hp : ParamsRead env.name_keys ps.val ks)
    (ha : List.Forall₂ (LevelReads env.name_keys t.u.levels) us.val vs)
    (h : term.Terms.instantiate_levels t e ps us = ok (result, t')) :
    StoreReachable env locals t' ∧ ReadingExtends t t' env env ∧
      EvalExprReads t' env locals result (x.instantiateLevelParams ks vs) := by
  have hs := hw.invariant hi
  obtain ⟨_, he, _, hout⟩ := instantiate_levels_of_memo hi hs.terms hs.instances hr hf hp ha h
  exact ⟨hw.instantiate_levels hr hf hp ha h, he, hout⟩

/-- A reachable store supplies the substitution traversal's cache invariant. -/
theorem subst_reachable {t env locals e x value v depth out}
    (hi : NamesInjective env.name_keys) (hw : StoreReachable env locals t)
    (hx : ExprReads t env locals e x) (hv : ExprReads t env locals value v)
    (h : verified_scope_engine.subst scope_backend.Storage.Insts.Leap_kernelScope_storeStore
      t.scope e value depth = ok out) :
    StoreReachable env locals {t with scope := out.2} ∧
      SubstResult t env locals t.scope (x.instantiate1Lift v depth.val) out := by
  have hs := hw.invariant hi
  exact ⟨hw.subst hx hv h, subst_spec t env locals value t.scope e depth out x v
    hs.terms hs.scopes.subst hx hv h⟩

/-- A reachable block context supplies the simultaneous-substitution memo invariant. -/
theorem block_reachable {t env locals e x depth out xs}
    (hi : NamesInjective env.name_keys) (hw : StoreReachable env locals t)
    (hx : ExprReads t env locals e x)
    (ha : List.Forall₂ (ExprReads t env locals) t.scope.values.val xs)
    (h : verified_scope_engine.block scope_backend.Storage.Insts.Leap_kernelScope_storeStore
      t.scope e depth = ok out) :
    StoreReachable env locals {t with scope := out.2} ∧
      BlockResult t env locals t.scope xs (instantiateMany xs depth.val x) out := by
  have hs := hw.invariant hi
  exact ⟨hw.block hx ha h, block_spec t env locals xs t.scope e depth out x
    hs.terms (hs.scopes.block.for_context ha) hx ha h⟩

/-- A reachable local target supplies handle uniqueness and the atom-closer's cache invariant. -/
theorem close_reachable {t env locals e x target ty depth out} {var : U32}
    (hi : NamesInjective env.name_keys) (hw : StoreReachable env locals t)
    (hx : ExprReads t env locals e x) (hv : ExprReads t env locals target (.fvar var.val ty))
    (h : verified_scope_engine.close_atom scope_backend.Storage.Insts.Leap_kernelScope_storeStore
      t.scope e target depth = ok out) :
    StoreReachable env locals {t with scope := out.2} ∧
      AbstractResult t env locals t.scope (x.abstract1 var.val depth.val) out := by
  have hs := hw.invariant hi
  exact ⟨hw.close hx hv h, close_atom_spec t env locals target var ty (hs.frees.target hv)
    t.scope e depth out x hs.terms hs.scopes.abstract (.refl _) hx h⟩

end Kernel.Proof.Terms
