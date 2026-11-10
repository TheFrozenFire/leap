import Proof.Inductive.ReverseRemaining
import Proof.Inductive.Syntax
import Proof.Terms.StoreInvariant
import Mathlib.Data.List.Forall2

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- A binder handle is the specified local, with its type read from the checker's local vector. -/
def BinderReading (t : term.Terms) (environment : env.Environment)
    (locals : U32 → Option ConLeche.Expr) (context : alloc.vec.Vec (U32 × Option U32))
    (handle : U32) (binder : Local) : Prop :=
  ∃ var typeHandle value, binder.id = var.val ∧
    (arenaData t.scope.nodes)[handle.val]? = some (.Free var) ∧
    locals var = some binder.type ∧
    context.val[var.val]? = some (typeHandle, value) ∧
    ExprReads t environment locals typeHandle binder.type

/-- Binder readings survive append-only syntax allocation. -/
theorem BinderReading.mono {t t' environment locals context handle binder}
    (h : BinderReading t environment locals context handle binder)
    (growth : ReadingExtends t t' environment environment) :
    BinderReading t' environment locals context handle binder := by
  obtain ⟨var, ty, value, id, node, assignment, entry, type⟩ := h
  exact ⟨var, ty, value, id, growth.nodes _ _ node, assignment, entry, type.mono growth⟩

/-- One capture-avoiding binder closure. -/
def closeLocal (lambda : Bool) (binder : Local) (body : ConLeche.Expr) : ConLeche.Expr :=
  if lambda then .lam binder.type (body.abstract1 binder.id 0)
  else .forallE binder.type (body.abstract1 binder.id 0)

/-- The general binder-closing loop refines the mathematical telescope fold and preserves every term-store cache invariant. -/
theorem checker_bind_loop1_spec (environment : env.Environment)
    (locals : U32 → Option ConLeche.Expr) (context : alloc.vec.Vec (U32 × Option U32))
    (lambda : Bool) (hi : Levels.NamesInjective environment.name_keys) :
    ∀ iter before handle after out expr binders,
      Terms.StoreInvariant before environment locals →
      ExprReads before environment locals handle expr →
      List.Forall₂ (BinderReading before environment locals context)
        (iter.iter.slice.val.drop iter.iter.i).reverse binders →
      check.Checker.bind_loop1 iter before context handle lambda = ok (after, out) →
      Terms.StoreInvariant after environment locals ∧
      ReadingExtends before after environment environment ∧
      ExprReads after environment locals out (binders.foldl (fun body binder => closeLocal lambda binder body) expr) := by
  partial_induct check.Checker.bind_loop1
  intro rec ih iter before handle after out expr binders hw hr hb h
  dsimp only at h
  obtain ⟨⟨item, next⟩, hn, h⟩ := bind_eq_ok h
  have remaining := reverse_slice_next_remaining U32 _ _ _ hn
  cases item with
  | none =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    cases Result.ok_injective h
    rw [remaining] at hb
    cases hb
    exact ⟨hw, Terms.readingExtends_refl _ _, hr⟩
  | some localHandle =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    rw [remaining] at hb
    cases hb with
    | cons hb hbs =>
      rename_i binder binders
      obtain ⟨var, ty, val, hid, hfree, hassignment, hentry, htype⟩ := hb
      simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
      obtain ⟨node, hnode, h⟩ := bind_eq_ok h
      have hslot : (arenaData before.scope.nodes)[localHandle.val]? = some node := by
        simpa using Terms.node_index hnode hw.terms.nodes
      have he : node = .Free var := Option.some.inj (hslot.symm.trans hfree)
      subst node
      simp only at h
      obtain ⟨⟨abstracted, middle⟩, ha, h⟩ := bind_eq_ok h
      obtain ⟨hw', growth, _, read⟩ :=
        Terms.abstract_free_of_memo hi hw.terms hw.scopes.abstract hassignment hr hw.frees ha
      have invariant := hw.abstract_free hi hassignment hr ha
      obtain ⟨⟨typeHandle, value⟩, he, h⟩ := bind_eq_ok h
      simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize,
        alloc.vec.Vec.getElem?_Nat_eq, U32.cast_Usize_val_eq, hentry] at he
      cases Result.ok_injective he
      have ht := htype.mono growth
      have hclosed : ∃ node, Terms.NodeReads middle environment locals node
          (closeLocal lambda binder expr) ∧
          (if lambda then ok (.Lam ty abstracted) else ok (.Pi ty abstracted)) = ok node := by
        cases lambda <;> exact ⟨_, by simpa [closeLocal, hid] using
          (by first | exact Terms.NodeReads.pi ht read | exact Terms.NodeReads.lam ht read), rfl⟩
      obtain ⟨node, hn, he⟩ := hclosed
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      rw [he, bind_ok] at h
      obtain ⟨⟨closed, final⟩, hc, h⟩ := bind_eq_ok h
      obtain ⟨more, reading⟩ := Terms.node_spec invariant.terms.nodes hn hc
      obtain ⟨hw'', hg, hout⟩ := ih next final closed after out _ _
        (invariant.node hi hn hc) reading
        (hbs.imp fun _ _ hr => hr.mono (Terms.readingExtends_trans growth more)) h
      exact ⟨hw'', Terms.readingExtends_trans (Terms.readingExtends_trans growth more) hg, hout⟩

/-- Closing the remaining local telescope uses the specification's outermost-first Π or λ closure. -/
theorem checker_bind_loop1_telescope_spec {environment locals context lambda iter before handle after out expr binders}
    (hi : Levels.NamesInjective environment.name_keys)
    (hw : Terms.StoreInvariant before environment locals)
    (hr : ExprReads before environment locals handle expr)
    (hb : List.Forall₂ (BinderReading before environment locals context)
      (iter.iter.slice.val.drop iter.iter.i) binders)
    (h : check.Checker.bind_loop1 iter before context handle lambda = ok (after, out)) :
    Terms.StoreInvariant after environment locals ∧
    ReadingExtends before after environment environment ∧
    ExprReads after environment locals out
      (if lambda then bindLambda binders expr else bindPi binders expr) := by
  obtain ⟨invariant, growth, read⟩ := checker_bind_loop1_spec environment locals context lambda hi
    iter before handle after out expr binders.reverse hw hr (List.rel_reverse hb) h
  rw [← List.foldr_eq_foldl_reverse] at read
  refine ⟨invariant, growth, ?_⟩
  cases lambda <;> exact read

/-- The checker uses the general capture-avoiding closure when the selected local handles are not consecutive. -/
theorem checker_bind_nonconsecutive_spec {before after vars handle out lambda locals expr binders}
    (hi : Levels.NamesInjective before.en.env.name_keys)
    (hw : Terms.StoreInvariant before.en.t before.en.env locals)
    (hr : ExprReads before.en.t before.en.env locals handle expr)
    (hb : List.Forall₂ (BinderReading before.en.t before.en.env locals before.en.locals) vars.val binders)
    (nonconsecutive : check.Checker.consecutive before vars = ok false)
    (h : check.Checker.bind before vars handle lambda = ok (out, after)) :
    after = {en := {before.en with t := after.en.t}} ∧
    Terms.StoreInvariant after.en.t before.en.env locals ∧
    ReadingExtends before.en.t after.en.t before.en.env before.en.env ∧
    ExprReads after.en.t before.en.env locals out
      (if lambda then bindLambda binders expr else bindPi binders expr) := by
  unfold check.Checker.bind at h
  obtain ⟨first, _, h⟩ := bind_eq_ok h
  obtain ⟨last, _, h⟩ := bind_eq_ok h
  cases first <;> cases last <;>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
  all_goals try (rw [nonconsecutive] at h; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at h)
  all_goals
    simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.rev.trait_default,
      core.iter.traits.iterator.Iterator.rev.default, bind_ok] at h
    obtain ⟨⟨terms, closed⟩, hc, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨rfl, checker_bind_loop1_telescope_spec hi hw hr (by simpa using hb) hc⟩

end Kernel.Proof.Inductive
