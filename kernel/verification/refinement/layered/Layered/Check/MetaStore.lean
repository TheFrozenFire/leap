import Layered.Check.GenerateInnerOk

/-!
# Rows written in order, and the store across the inductive metadata

Facts about row functions updated along a list of declarations, and the transport of a fresh checking store's invariant across `install_inductive_metadata`, which replaces the formers' rows by their metadata rows.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem foldl_update_mem_or {α : Type} (key : α → U32) (val : α → env.Decl) :
    ∀ (xs : List α) (base : U32 → Option env.Decl) (n : U32) (d : env.Decl),
      xs.foldl (fun (r : U32 → Option env.Decl) (x : α) => Function.update r (key x) (some (val x))) base n = some d →
      (∃ x ∈ xs, key x = n ∧ d = val x) ∨ (base n = some d ∧ ∀ x ∈ xs, key x ≠ n)
  | [], base, n, d, h => .inr ⟨h, fun _ hm => nomatch hm⟩
  | x :: xs, base, n, d, h => by
    rcases foldl_update_mem_or key val xs (Function.update base (key x) (some (val x))) n d h with
      ⟨y, hy, hkn, hdv⟩ | ⟨hb, hne⟩
    · exact .inl ⟨y, List.mem_cons_of_mem _ hy, hkn, hdv⟩
    · by_cases hxn : key x = n
      · rw [hxn, Function.update_self] at hb
        exact .inl ⟨x, List.mem_cons_self, hxn, (Option.some.inj hb).symm⟩
      · rw [Function.update_of_ne (Ne.symm hxn)] at hb
        refine .inr ⟨hb, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hxn
        · exact hne y hy'

theorem foldl_update_mem_index {α : Type} (key : α → U32) (val : α → env.Decl) :
    ∀ (xs : List α) (base : U32 → Option env.Decl) (n : U32) (d : env.Decl),
      xs.foldl (fun (r : U32 → Option env.Decl) (x : α) => Function.update r (key x) (some (val x))) base n = some d →
      (∃ (j : Nat) (hj : j < xs.length), key (xs[j]'hj) = n ∧ d = val (xs[j]'hj)) ∨
        (base n = some d ∧ ∀ x ∈ xs, key x ≠ n) := by
  intro xs base n d h
  rcases foldl_update_mem_or key val xs base n d h with ⟨x, hx, hkn, hdv⟩ | hbase
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact .inl ⟨j, hj, hkn, hdv⟩
  · exact .inr hbase

theorem foldl_update_eq_of_forall_ne {α : Type} (key : α → U32) (val : α → env.Decl) :
    ∀ (xs : List α) (base : U32 → Option env.Decl) (n : U32),
      (∀ x ∈ xs, key x ≠ n) →
      xs.foldl (fun (r : U32 → Option env.Decl) (x : α) => Function.update r (key x) (some (val x))) base n = base n
  | [], _, _, _ => rfl
  | x :: xs, base, n, hne => by
    rw [List.foldl_cons, foldl_update_eq_of_forall_ne key val xs _ n (fun y hy => hne y (List.mem_cons_of_mem _ hy))]
    exact Function.update_of_ne (Ne.symm (hne x List.mem_cons_self)) _ _


/-- Transports `∀ W', NativeOK W' ⟨checks, out4.env⟩ → StoreInv W' Ghost.init checks out4.env` across `install_inductive_metadata`
(`dsMeta` replacing the `IndRow` rows `ds`) to the same guard at `out`'s environment.
Any entry in `checks.heads` must have class `.Opaque` (by universal quantification over `W'`),
which is disjoint from `.Inductive`, `.Constructor`, and `.Recursor`, so `out.env` preserves both
`contains_decl` and `View.class` on every cached head. -/
theorem storeInv_of_meta_replace
    {out4 out : parse.Input} {rows : U32 → Option env.Decl}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {ils : alloc.vec.Vec U32} {decls : alloc.vec.Vec env.Decl}
    {ds dsMeta : List env.Decl} {i0 : inductive.Ind} {names : alloc.vec.Vec U32}
    {recursive reflexive : Bool} {res : U32} {checks : nbe.Store}
    (hst4 : ∀ W', NativeOK W' ⟨checks, out4.env⟩ → StoreInv W' Ghost.init checks out4.env)
    (hds : List.Forall₂ (IndRow i0.params recursive (alloc.vec.Vec.deref names) res) (inds.val.zip ils.val) ds)
    (hMetaRows : List.Forall₂ (MetaRow recursive reflexive 0#usize res) (inds.val.zip ils.val) dsMeta)
    (hDeclRec : ∀ d ∈ decls.val, ∃ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind)
    (hE4 : EnvOK out4.t out4.env synthetic.Context.LIVE
      (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
            Function.update r c.d.name (some (ctorRow i0.params c)))
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))))
    (hEOut : EnvOK out.t out.env synthetic.Context.LIVE
      (dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
          (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
              Function.update r c.d.name (some (ctorRow i0.params c)))
            (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))))) :
    ∀ W', NativeOK W' ⟨checks, out.env⟩ → StoreInv W' Ghost.init checks out.env := by
  sorry

end Layered.Check
