import Proof.Inductive.InstantiateParameters

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- The parameter-opening phase of restoration, with the two continuation calls retained explicitly. Every opened Π or λ binder uses capture-avoiding substitution and preserves the term-store and substitution-memo invariants. -/
theorem restore_binders_loop_opening (locals : U32 → Option ConLeche.Expr)
    (nested : inductive.Nested) (recmap : Slice (U32 × U32)) (lambda : Bool) :
    ∀ iter before handle out after expr params,
      Terms.TermsWF before.t before.env locals →
      Terms.SubstMemoWF before.t before.env locals before.t.scope.subst_cache →
      ExprReads before.t before.env locals handle expr →
      List.Forall₂ (ExprReads before.t before.env locals) (iter.slice.val.drop iter.i) params →
      inductive.Nested.restore_binders_loop recmap iter nested before handle lambda = ok (.Ok out, after) →
      ∃ opened openedHandle body restored restoredHandle,
        opened = { before with t := opened.t } ∧
        ReadingExtends before.t opened.t before.env before.env ∧
        Terms.TermsWF opened.t before.env locals ∧
        Terms.SubstMemoWF opened.t before.env locals opened.t.scope.subst_cache ∧
        OpenBinders expr params body ∧ ExprReads opened.t before.env locals openedHandle body ∧
        inductive.Nested.restore nested opened openedHandle recmap = ok (.Ok restoredHandle, restored) ∧
        inductive.Nested.bind nested restored restoredHandle lambda = ok (out, after) := by
  partial_induct inductive.Nested.restore_binders_loop
  intro rec ih iter before handle out after expr params hw hm hr hp h
  dsimp only at h
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · next hi =>
    rw [List.drop_eq_getElem_cons hi] at hp
    cases hp with
    | cons hx hxs =>
      simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
      obtain ⟨node, hn, h⟩ := bind_eq_ok h
      have hn : (arenaData before.t.scope.nodes)[handle.val]? = some node := by simpa using Terms.node_index hn
      obtain ⟨stored, hs, hnode⟩ := Terms.exprReads_node hr
      have he := Option.some.inj (hn.symm.trans hs)
      subst node
      cases hnode with
      | lam hA hB =>
        simp only [bind_ok] at h
        dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        obtain ⟨⟨next, terms⟩, hsubst, h⟩ := bind_eq_ok h
        obtain ⟨hw', growth, hm', hr'⟩ := Terms.terms_subst_of_memo hw hm hB hx hsubst
        obtain ⟨opened, openedHandle, body, restored, restoredHandle,
          frame, more, hw'', hm'', hb, hread, hrestore, hbind⟩ :=
          ih _ {before with t := terms} next out after _ _ hw' hm' hr'
            (hxs.imp fun _ _ hr => hr.mono growth) h
        refine ⟨opened, openedHandle, body, restored, restoredHandle,
          ?_, Terms.readingExtends_trans growth more, hw'', hm'', .lam hb, hread, hrestore, hbind⟩
        simpa using frame
      | pi hA hB =>
        simp only [bind_ok] at h
        dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        obtain ⟨⟨next, terms⟩, hsubst, h⟩ := bind_eq_ok h
        obtain ⟨hw', growth, hm', hr'⟩ := Terms.terms_subst_of_memo hw hm hB hx hsubst
        obtain ⟨opened, openedHandle, body, restored, restoredHandle,
          frame, more, hw'', hm'', hb, hread, hrestore, hbind⟩ :=
          ih _ {before with t := terms} next out after _ _ hw' hm' hr'
            (hxs.imp fun _ _ hr => hr.mono growth) h
        refine ⟨opened, openedHandle, body, restored, restoredHandle,
          ?_, Terms.readingExtends_trans growth more, hw'', hm'', .pi hb, hread, hrestore, hbind⟩
        simpa using frame
      | _ =>
        dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        obtain ⟨_, herr, h⟩ := bind_eq_ok h
        obtain ⟨_, _, herr⟩ := bind_eq_ok herr
        cases Result.ok_injective herr
        simp at h
  · simp only [bind_ok] at h
    obtain ⟨⟨result, restored⟩, hrestore, h⟩ := bind_eq_ok h
    cases result with
    | Err error => simp at h
    | Ok restoredHandle =>
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      obtain ⟨⟨result, final⟩, hbind, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have hi : iter.slice.val.length ≤ iter.i := by scalar_tac
      rw [List.drop_eq_nil_iff.mpr hi] at hp
      cases hp
      exact ⟨before, handle, expr, restored, restoredHandle, rfl,
        Terms.readingExtends_refl _ _, hw, hm, .nil, hr, hrestore, hbind⟩

end Kernel.Proof.Inductive
