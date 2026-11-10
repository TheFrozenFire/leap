import Proof.Terms.Abstraction
import Proof.Terms.FreeEffects

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint
open Kernel.Proof.Levels (NamesInjective)

namespace Kernel.Proof.Terms

/-- Public free-local abstraction refines con-leche abstraction using the canonical free-name table and preserves the term store and memo. -/
theorem abstract_free_of_memo {t env locals e x var ty depth result t'}
    (hi : NamesInjective env.name_keys) (hw : TermsWF t env locals)
    (hm : AbstractMemoWF t env locals t.scope.abstract_cache)
    (hl : locals var = some ty) (hr : ExprReads t env locals e x)
    (hf : FreeNamesWF t.scope)
    (h : term.Terms.abstract_free t e var depth = ok (result, t')) :
    TermsWF t' env locals ∧ ReadingExtends t t' env env ∧
      AbstractMemoWF t' env locals t'.scope.abstract_cache ∧
      ExprReads t' env locals result (x.abstract1 var.val depth.val) := by
  unfold term.Terms.abstract_free at h
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
  obtain ⟨metadata, hmeta, h⟩ := bind_eq_ok h
  have hfree := (hw.metadata.index hw.metas hr hmeta).free
  split at h
  · cases Result.ok_injective h
    rw [ConLeche.Expr.abstract1_of_fvarRange_le x var.val depth.val (by scalar_tac)]
    exact ⟨hw, readingExtends_refl _ _, hm, hr⟩
  · unfold term.scope_adapter.close at h
    obtain ⟨⟨target, next⟩, hn, h⟩ := bind_eq_ok h
    obtain ⟨hg, htarget⟩ := node_spec hw.nodes (.free hl) hn
    have hw' := node_wf hi hw (.free hl) hn
    have hm' := hm.mono hg
    rw [← (free_node_scope_frame hn).abstract] at hm'
    have ht : FreeTarget next env locals target var ty := (hf.node hn).target htarget
    obtain ⟨⟨out, final⟩, hc, h⟩ := bind_eq_ok h
    obtain ⟨index, he, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hout := close_atom_spec next env locals target var ty ht next.scope e depth (out, final) x
      hw' hm' (.refl _) (hr.mono hg) hc
    refine ⟨hout.wf, readingExtends_trans hg ⟨hout.extension, .refl _, .refl _⟩,
      hout.memo, hout.reads result ?_⟩
    cases out <;> simp_all [core.option.Option.expect, Result.ofOption]

end Kernel.Proof.Terms
