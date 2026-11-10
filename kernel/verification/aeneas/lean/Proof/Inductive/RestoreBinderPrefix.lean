import Proof.Inductive.RestoreOpening

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Public restoration opens its complete saved parameter vector and selects lambda closure exactly when the input expression starts with a lambda. The structural restoration and closing calls retain their actual intermediate states. -/
theorem restore_binders_opening {locals nested recmap before handle out after expr params}
    (hw : Terms.StoreInvariant before.t before.env locals)
    (hr : ExprReads before.t before.env locals handle expr)
    (hp : List.Forall₂ (ExprReads before.t before.env locals) nested.params.val params)
    (h : inductive.Nested.restore_binders nested before handle recmap = ok (.Ok out, after)) :
      ∃ opened openedHandle body restored restoredHandle,
        opened = { before with t := opened.t } ∧
        ReadingExtends before.t opened.t before.env before.env ∧
        Terms.StoreInvariant opened.t before.env locals ∧
        OpenBinders expr params body ∧ ExprReads opened.t before.env locals openedHandle body ∧
        inductive.Nested.restore nested opened openedHandle recmap = ok (.Ok restoredHandle, restored) ∧
        inductive.Nested.bind nested restored restoredHandle (match expr with | .lam _ _ => true | _ => false) = ok (out, after) := by
  unfold inductive.Nested.restore_binders at h
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
  obtain ⟨node, hn, h⟩ := bind_eq_ok h
  have hn : (arenaData before.t.scope.nodes)[handle.val]? = some node := by
    simpa using Terms.node_index hn hw.terms.nodes
  obtain ⟨stored, hs, read⟩ := Terms.exprReads_node hr
  have equal := Option.some.inj (hn.symm.trans hs)
  subst node
  cases read <;> simp only [bind_ok,
    SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter, core.slice.Slice.iter] at h
  all_goals
    exact restore_binders_loop_opening locals nested recmap _ {slice := nested.params.slice, i := 0} before handle out after _ params hw hr
      (by simpa [alloc.vec.Vec.val] using hp) h

end Kernel.Proof.Inductive
