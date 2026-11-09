import Proof.Inductive.Nested
import Proof.Terms.SubstPublic
import Proof.Terms.Reading
import Proof.Terms.Storage
import Proof.Terms.Interning

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- The actual nested-parameter loop opens precisely the supplied syntactic Π prefix. Every substitution preserves the term and memo invariants and extends the readable arenas. -/
theorem instantiate_params_loop_spec (locals : U32 → Option ConLeche.Expr) :
    ∀ iter before e out after x xs,
      Terms.TermsWF before.t before.env locals →
      Terms.SubstMemoWF before.t before.env locals before.t.scope.subst_cache →
      ExprReads before.t before.env locals e x →
      List.Forall₂ (ExprReads before.t before.env locals) (iter.slice.val.drop iter.i) xs →
      inductive.Nested.instantiate_params_loop iter before e = ok (.Ok out, after) →
      after = { before with t := after.t } ∧
      ReadingExtends before.t after.t before.env before.env ∧
      Terms.TermsWF after.t before.env locals ∧
      Terms.SubstMemoWF after.t before.env locals after.t.scope.subst_cache ∧
      ∃ result, InstantiateParameters x xs result ∧ ExprReads after.t before.env locals out result := by
  partial_induct inductive.Nested.instantiate_params_loop
  intro rec ih iter before e out after x xs hw hm hx hp h
  dsimp only at h
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · next hbound =>
    rw [List.drop_eq_getElem_cons hbound] at hp
    cases hp with
    | cons hp hps =>
      simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
      obtain ⟨node, hn, h⟩ := bind_eq_ok h
      have hslot : (arenaData before.t.scope.nodes)[e.val]? = some node := by
        simpa using Terms.node_index hn hw.nodes
      obtain ⟨stored, hstored, hnode⟩ := Terms.exprReads_node hx
      have he : node = stored := Option.some.inj (hslot.symm.trans hstored)
      subst node
      cases hnode <;> simp only at h
      all_goals try (obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h)
      next a b A B hA hB =>
        obtain ⟨⟨next, terms⟩, hs, h⟩ := bind_eq_ok h
        obtain ⟨hw', growth, hm', hx'⟩ := Terms.terms_subst_of_memo hw hm hB hp hs
        obtain ⟨frame, more, hw'', hm'', result, hr, hout⟩ := ih _ {before with t := terms}
          next out after _ _ hw' hm' hx' (hps.imp fun _ _ h => h.mono growth) h
        refine ⟨?_, Terms.readingExtends_trans growth more, hw'', hm'', result, .cons hr, hout⟩
        simpa using frame
  · simp only [bind_ok] at h
    cases Result.ok_injective h
    have hi : iter.slice.val.length ≤ iter.i := by scalar_tac
    rw [List.drop_eq_nil_iff.mpr hi] at hp
    cases hp
    exact ⟨rfl, Terms.readingExtends_refl _ _, hw, hm, x, .nil, hx⟩

/-- The generated nested specialization helper refines universe-independent Π-prefix instantiation, retaining every other input field. -/
theorem instantiate_params_spec {locals before after nested e out params x xs}
    (hw : Terms.TermsWF before.t before.env locals)
    (hm : Terms.SubstMemoWF before.t before.env locals before.t.scope.subst_cache)
    (hx : ExprReads before.t before.env locals e x)
    (hp : List.Forall₂ (ExprReads before.t before.env locals) params.val xs)
    (h : inductive.Nested.instantiate_params nested before e params = ok (.Ok out, after)) :
    after = { before with t := after.t } ∧
    ReadingExtends before.t after.t before.env before.env ∧
    Terms.TermsWF after.t before.env locals ∧
    Terms.SubstMemoWF after.t before.env locals after.t.scope.subst_cache ∧
    ∃ result, InstantiateParameters x xs result ∧ ExprReads after.t before.env locals out result := by
  unfold inductive.Nested.instantiate_params at h
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at h
  exact instantiate_params_loop_spec locals _ _ _ _ _ x xs hw hm hx (by simpa using hp) h

end Kernel.Proof.Inductive
