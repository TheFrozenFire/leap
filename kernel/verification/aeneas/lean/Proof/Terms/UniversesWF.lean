import Proof.Terms.Invariant
import Proof.Levels.Instantiation

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- Extending universe storage retains all term readings and their metadata. -/
theorem TermsWF.universes {t env locals u'} (hw : TermsWF t env locals)
    (hu : Kernel.Proof.Levels.UniversesWF env.name_keys u')
    (he : ArenaExtends t.u.levels u'.levels) : TermsWF {t with u := u'} env locals := by
  have hg : ReadingExtends t {t with u := u'} env env := ⟨.refl _, he, .refl _⟩
  refine ⟨hu, hw.lengths, hw.earlier, ?_, ?_, hw.nodes, hw.metas⟩
  · intro i node hi
    obtain ⟨x, hr⟩ := hw.reads i node hi
    exact ⟨x, hr.mono hg⟩
  · intro i x m hr hm
    obtain ⟨node, hi, _⟩ := exprReads_node hr
    obtain ⟨y, hy⟩ := hw.reads i node hi
    rw [hr.functional (hy.mono hg)]
    exact hw.metadata i y m hy hm

/-- General universe construction preserves the term store and returns the requested universe syntax. -/
theorem terms_level_wf {t env locals node u result t'}
    (hw : TermsWF t env locals)
    (hr : Kernel.Proof.Levels.NodeReads env.name_keys t.u.levels node u)
    (h : term.Terms.level t node = ok (result, t')) :
    TermsWF t' env locals ∧ ReadingExtends t t' env env ∧ LevelReads env.name_keys t'.u.levels result u := by
  unfold term.Terms.level at h
  obtain ⟨⟨i, univs⟩, hu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨he, hr'⟩ := Kernel.Proof.Levels.level_spec hw.levels.storage hr hu
  exact ⟨hw.universes (Kernel.Proof.Levels.level_wf hw.levels hr hu) he, ⟨.refl _, he, .refl _⟩, hr'⟩

/-- Universe successor preserves the term invariant. -/
theorem terms_succ_wf {t env locals index u result t'}
    (hw : TermsWF t env locals) (hr : LevelReads env.name_keys t.u.levels index u)
    (h : term.Terms.succ t index = ok (result, t')) :
    TermsWF t' env locals ∧ ReadingExtends t t' env env ∧
      LevelReads env.name_keys t'.u.levels result (.succ u) :=
  terms_level_wf hw (.succ hr) h

/-- Universe maximum preserves term metadata and has the maximum's value at every valuation. -/
theorem terms_max_wf {t env locals a b u v result t'}
    (hw : TermsWF t env locals) (ha : LevelReads env.name_keys t.u.levels a u)
    (hb : LevelReads env.name_keys t.u.levels b v)
    (h : term.Terms.max t a b = ok (result, t')) :
    TermsWF t' env locals ∧ ReadingExtends t t' env env ∧
      Kernel.Proof.Levels.EvalReads env.name_keys t'.u.levels result (.max u v) := by
  unfold term.Terms.max at h
  obtain ⟨⟨i, univs⟩, hu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hw', he, hr⟩ := Kernel.Proof.Levels.max_spec hw.levels ha hb hu
  exact ⟨hw.universes hw' he, ⟨.refl _, he, .refl _⟩, hr⟩

/-- Impredicative universe maximum preserves the term invariant under every valuation. -/
theorem terms_imax_wf {t env locals a b u v result t'}
    (hw : TermsWF t env locals) (ha : LevelReads env.name_keys t.u.levels a u)
    (hb : LevelReads env.name_keys t.u.levels b v)
    (h : term.Terms.imax t a b = ok (result, t')) :
    TermsWF t' env locals ∧ ReadingExtends t t' env env ∧
      Kernel.Proof.Levels.EvalReads env.name_keys t'.u.levels result (.imax u v) := by
  unfold term.Terms.imax at h
  obtain ⟨⟨i, univs⟩, hu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hw', he, hr⟩ := Kernel.Proof.Levels.imax_spec hw.levels ha hb hu
  exact ⟨hw.universes hw' he, ⟨.refl _, he, .refl _⟩, hr⟩

/-- Substitution into one universe preserves the whole term-store invariant. -/
theorem terms_subst_level_wf {t env locals index u ps args ks vs result t'}
    (hi : Kernel.Proof.Levels.NamesInjective env.name_keys) (hw : TermsWF t env locals)
    (hr : LevelReads env.name_keys t.u.levels index u)
    (hp : Kernel.Proof.Levels.ParamsRead env.name_keys ps.val ks)
    (ha : List.Forall₂ (LevelReads env.name_keys t.u.levels) args.val vs)
    (h : term.Terms.subst_level t index ps args = ok (result, t')) :
    TermsWF t' env locals ∧ ReadingExtends t t' env env ∧
      Kernel.Proof.Levels.EvalReads env.name_keys t'.u.levels result (ConLeche.Level.subst ks vs u) := by
  unfold term.Terms.subst_level at h
  obtain ⟨⟨i, univs⟩, hu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hw', he, hr'⟩ := Kernel.Proof.Levels.subst_level_spec hi hw.levels hr hp ha hu
  exact ⟨hw.universes hw' he, ⟨.refl _, he, .refl _⟩, hr'⟩

end Kernel.Proof.Terms
