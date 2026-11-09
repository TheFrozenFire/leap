import Proof.Terms.LeafFlags

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint
open Kernel.Proof.Levels (NamesInjective)

namespace Kernel.Proof.Terms

/-- Public node construction preserves topological storage and the exact metadata invariant. -/
theorem node_wf {t env locals node x result t'}
    (hi : NamesInjective env.name_keys) (hw : TermsWF t env locals)
    (hr : NodeReads t env locals node x)
    (h : term.Terms.node t node = ok (result, t')) : TermsWF t' env locals := by
  unfold term.Terms.node scope_backend.Storage.construct at h
  obtain ⟨out, hc, h⟩ := bind_eq_ok h
  obtain ⟨leaf, hl, hc⟩ := bind_eq_ok hc
  obtain ⟨index, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  cases node <;> exact storage_node_wf hw hr (parameters_spec hi hw hr hl) hc

/-- Imported leaves can be shared; imported compounds are allocated with the same semantic and metadata contract. -/
theorem import_node_spec {t env locals node x result t'}
    (hi : NamesInjective env.name_keys) (hw : TermsWF t env locals)
    (hr : NodeReads t env locals node x)
    (h : term.Terms.import_node t node = ok (result, t')) :
    TermsWF t' env locals ∧ ReadingExtends t t' env env ∧ ExprReads t' env locals result x := by
  unfold term.Terms.import_node scope_backend.Storage.import at h
  obtain ⟨out, hc, h⟩ := bind_eq_ok h
  obtain ⟨leaf, hl, hc⟩ := bind_eq_ok hc
  obtain ⟨index, he, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hleaf := parameters_spec hi hw hr hl
  cases node <;> dsimp only at hc
  all_goals
    have hw' := storage_node_wf hw hr hleaf hc
    have hs := storage_node_spec hw.nodes hr hc
    refine ⟨hw', ⟨hs.1, .refl _, .refl _⟩, hs.2 result ?_⟩
    cases ho : out.1 <;> simp_all [core.option.Option.expect, Result.ofOption]

/-- Application construction preserves the store invariant. -/
theorem app_wf {t env locals f a F A result t'}
    (hw : TermsWF t env locals)
    (hf : ExprReads t env locals f F) (ha : ExprReads t env locals a A)
    (h : term.Terms.app t f a = ok (result, t')) : TermsWF t' env locals := by
  unfold term.Terms.app term.Terms.node scope_backend.Storage.construct at h
  obtain ⟨out, hc, h⟩ := bind_eq_ok h
  obtain ⟨leaf, _, hc⟩ := bind_eq_ok hc
  obtain ⟨index, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact storage_node_wf hw (.app hf ha) trivial hc

/-- Repeated application preserves the invariant throughout its allocation loop. -/
theorem apps_loop_wf (env : env.Environment) (locals : U32 → Option ConLeche.Expr)
    (hi : NamesInjective env.name_keys) :
    ∀ iter t f result t' F xs,
      TermsWF t env locals → ExprReads t env locals f F →
      List.Forall₂ (ExprReads t env locals) (iter.slice.val.drop iter.i) xs →
      term.Terms.apps_loop iter t f = ok (result, t') → TermsWF t' env locals := by
  partial_induct term.Terms.apps_loop
  intro rec ih iter t f result t' F xs hw hf ha h
  dsimp only at h
  obtain ⟨⟨item, rest⟩, hn, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hn
  split at hn
  · next hlt =>
    cases Result.ok_injective hn
    rw [List.drop_eq_getElem_cons hlt] at ha
    cases ha with
    | cons ha has =>
      obtain ⟨⟨f', next⟩, hc, h⟩ := bind_eq_ok h
      have helem : iter.slice[iter.i]'hlt = iter.slice.val[iter.i]'hlt := rfl
      rw [helem] at hc
      obtain ⟨hg, hr⟩ := node_spec hw.nodes (.app hf ha) hc
      exact ih _ next f' result t' _ _ (app_wf hw hf ha hc) hr
        (has.imp fun _ _ h => h.mono hg) h
  · cases Result.ok_injective hn
    cases Result.ok_injective h
    exact hw

/-- The public application-spine constructor preserves the term-store invariant. -/
theorem apps_wf {t env locals f F args xs result t'}
    (hi : NamesInjective env.name_keys) (hw : TermsWF t env locals)
    (hf : ExprReads t env locals f F)
    (ha : List.Forall₂ (ExprReads t env locals) args.val xs)
    (h : term.Terms.apps t f args = ok (result, t')) : TermsWF t' env locals := by
  unfold term.Terms.apps at h
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at h
  exact apps_loop_wf env locals hi _ t f result t' F xs hw hf (by simpa using ha) h

/-- Reserving expression and metadata capacity preserves the invariant and all readings. -/
theorem reserve_spec {t env locals t' n} (hw : TermsWF t env locals)
    (h : term.Terms.reserve t n = ok t') :
    TermsWF t' env locals ∧ ReadingExtends t t' env env := by
  unfold term.Terms.reserve at h
  obtain ⟨nodes, hn, h⟩ := bind_eq_ok h
  obtain ⟨metadata, hm, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hnodes := arena_reserve hn
  have hmeta := arena_reserve hm
  exact ⟨hw.transport (arena_reserve_eq hn) (arena_reserve_eq hm) rfl,
    ⟨fun _ _ hi => by simpa only [hnodes] using hi, .refl _, .refl _⟩⟩

end Kernel.Proof.Terms
