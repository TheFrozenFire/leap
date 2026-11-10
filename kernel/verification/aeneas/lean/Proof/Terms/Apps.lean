import Proof.Terms.PublicConstruction

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- Application construction refines the con-leche application constructor. -/
theorem app_spec {t env locals f a F A result t'}
    (hw : TermsWF t env locals)
    (hf : ExprReads t env locals f F) (ha : ExprReads t env locals a A)
    (h : term.Terms.app t f a = ok (result, t')) :
    ReadingExtends t t' env env ∧ ExprReads t' env locals result (.app F A) :=
  node_spec hw.nodes (.app hf ha) h

/-- Repeated application reads as left-associated application in argument order. -/
theorem apps_loop_spec (env : env.Environment) (locals : U32 → Option ConLeche.Expr) :
    ∀ iter t f result t' F xs,
      TermsWF t env locals → ExprReads t env locals f F →
      List.Forall₂ (ExprReads t env locals) (iter.slice.val.drop iter.i) xs →
      term.Terms.apps_loop iter t f = ok (result, t') →
      ReadingExtends t t' env env ∧
        ExprReads t' env locals result (xs.foldl ConLeche.Expr.app F) := by
  partial_induct term.Terms.apps_loop
  intro rec ih iter t f result t' F xs hw hf ha h
  dsimp only at h
  obtain ⟨⟨item, rest⟩, hn, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hn
  split at hn
  · next hlt =>
    cases Result.ok_injective hn
    have hl : iter.i < iter.slice.val.length := hlt
    have he : iter.slice.val.drop iter.i =
        iter.slice.val[iter.i] :: iter.slice.val.drop (iter.i + 1) := List.drop_eq_getElem_cons hl
    rw [he] at ha
    cases ha with
    | cons ha has =>
      obtain ⟨⟨f', next⟩, hc, h⟩ := bind_eq_ok h
      have helem : iter.slice[iter.i]'hlt = iter.slice.val[iter.i]'hl := rfl
      rw [helem] at hc
      obtain ⟨hg, hr⟩ := app_spec hw hf ha hc
      obtain ⟨hg', hr'⟩ := ih _ next f' result t' _ _ (app_wf hw hf ha hc) hr
        (has.imp fun _ _ h => h.mono hg) h
      exact ⟨readingExtends_trans hg hg', hr'⟩
  · next hge =>
    cases Result.ok_injective hn
    cases Result.ok_injective h
    have he : iter.slice.val.drop iter.i = [] := List.drop_eq_nil_iff.mpr (by simpa using hge)
    rw [he] at ha
    cases ha
    exact ⟨readingExtends_refl _ _, hf⟩

/-- The public application spine constructor preserves readings and consumes its arguments in order. -/
theorem apps_spec {t env locals f F args xs result t'}
    (hw : TermsWF t env locals)
    (hf : ExprReads t env locals f F)
    (ha : List.Forall₂ (ExprReads t env locals) args.val xs)
    (h : term.Terms.apps t f args = ok (result, t')) :
    ReadingExtends t t' env env ∧ ExprReads t' env locals result (xs.foldl ConLeche.Expr.app F) := by
  unfold term.Terms.apps at h
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at h
  exact apps_loop_spec env locals _ t f result t' F xs hw hf (by simpa using ha) h

end Kernel.Proof.Terms
