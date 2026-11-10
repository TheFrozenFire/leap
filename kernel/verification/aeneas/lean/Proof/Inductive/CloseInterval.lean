import Proof.Inductive.CloseDomain
import Proof.Inductive.ReverseRange

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- The contiguous-local closing loop refines interval telescope closure and preserves all persistent term-store invariants. Its extra checker fields are the generated loop's fixed frame. -/
theorem checker_bind_loop0_spec (environment : env.Environment)
    (locals : U32 → Option ConLeche.Expr) (context : alloc.vec.Vec (U32 × Option U32))
    (lambda : Bool) (low : U32) (types : Nat → ConLeche.Expr)
    (store : nbe.Store) (params : alloc.vec.Vec U32) (scope : U32) (known : nbe.Known)
    (eager : Bool) (d depth : U32) (probe : Option U32) (exhausted aborted : Bool)
    (first last first1 last1 : U32) (hi : Levels.NamesInjective environment.name_keys) :
    ∀ iter before handle after out expr,
      Terms.StoreInvariant before environment locals →
      ExprReads before environment locals handle expr →
      iter.iter.start = low → low.val ≤ iter.iter.«end».val →
      (∀ var : U32, low.val ≤ var.val → var.val < iter.iter.«end».val →
        ∃ ty value, context.val[var.val]? = some (ty, value) ∧
          ExprReads before environment locals ty (types var.val)) →
      check.Checker.bind_loop0 iter before environment store params context scope known eager d depth
        probe exhausted aborted handle lambda first last first1 last1 low = ok (after, out) →
      Terms.StoreInvariant after environment locals ∧
      ReadingExtends before after environment environment ∧
      ExprReads after environment locals out
        (wrapInterval lambda types low.val (iter.iter.«end».val - low.val) expr) := by
  partial_induct check.Checker.bind_loop0
  intro rec ih iter before handle after out expr hw hr hlow hbound htypes h
  dsimp only at h
  obtain ⟨⟨item, next⟩, hn, h⟩ := bind_eq_ok h
  have remaining := reverse_range_next hn
  cases item with
  | none =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    cases Result.ok_injective h
    have equal : iter.iter.«end».val = low.val := by rw [hlow] at remaining; omega
    simp only [equal, Nat.sub_self, wrapInterval]
    exact ⟨hw, Terms.readingExtends_refl _ _, hr⟩
  | some var =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    obtain ⟨lower, upper, start, stop⟩ := remaining
    rw [hlow] at lower
    obtain ⟨typeHandle, value, hentry, htype⟩ := htypes var lower (by omega)
    simp only [lift, bind_ok] at h
    obtain ⟨⟨ty, val⟩, he, h⟩ := bind_eq_ok h
    simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize,
      alloc.vec.Vec.getElem?_Nat_eq, U32.cast_Usize_val_eq, hentry] at he
    cases Result.ok_injective he
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    obtain ⟨⟨terms, domain⟩, ha, h⟩ := bind_eq_ok h
    obtain ⟨invariant, growth, domainRead⟩ := abstract_binder_domain_spec hi hw htype lower ha
    obtain ⟨node, hnode, h⟩ := bind_eq_ok h
    have nodeRead : Terms.NodeReads terms environment locals node
        (if lambda then .lam ((types var.val).abstractRange low.val (var.val - low.val) 0) expr
        else .forallE ((types var.val).abstractRange low.val (var.val - low.val) 0) expr) := by
      cases lambda <;> cases Result.ok_injective hnode
      · exact .pi domainRead (hr.mono growth)
      · exact .lam domainRead (hr.mono growth)
    obtain ⟨⟨closed, final⟩, hc, h⟩ := bind_eq_ok h
    obtain ⟨more, reading⟩ := Terms.node_spec invariant.terms.nodes nodeRead hc
    have total := Terms.readingExtends_trans growth more
    obtain ⟨invariant', growth', read⟩ := ih next final closed after out _
      (invariant.node hi nodeRead hc) reading (start.trans hlow) (by rw [stop]; exact lower)
      (by
        intro localId hlo hhi
        obtain ⟨ty, val, entry, read⟩ := htypes localId hlo (by rw [stop] at hhi; omega)
        exact ⟨ty, val, entry, read.mono total⟩) h
    refine ⟨invariant', Terms.readingExtends_trans total growth', ?_⟩
    have count : iter.iter.«end».val - low.val = var.val - low.val + 1 := by omega
    have index : low.val + (var.val - low.val) = var.val := by omega
    simpa only [stop, count, wrapInterval, index] using read

end Kernel.Proof.Inductive
