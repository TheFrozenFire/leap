import Proof.Terms.ScopeLifecycle
import Proof.Terms.CrossCacheFrames
import Proof.Terms.FreeLifecycle

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- A single-substitution traversal preserves all three persistent scope caches. -/
theorem ScopeCachesWF.subst_preserves {t env locals e x value v depth out}
    (hw : TermsWF t env locals) (hc : ScopeCachesWF t env locals)
    (hx : ExprReads t env locals e x) (hv : ExprReads t env locals value v)
    (h : verified_scope_engine.subst scope_backend.Storage.Insts.Leap_kernelScope_storeStore
      t.scope e value depth = ok out) : ScopeCachesWF {t with scope := out.2} env locals := by
  have hs := subst_spec t env locals value t.scope e depth out x v hw hc.subst hx hv h
  have he : ReadingExtends t {t with scope := out.2} env env := ⟨hs.extension, .refl _, .refl _⟩
  have hf := subst_block_context value _ _ _ _ h
  obtain ⟨xs, ha, hm⟩ := hc.block
  refine ⟨hs.memo, ?_, xs, ?_, ?_⟩
  · rw [hf.abstract]; exact hc.abstract.mono he
  · rw [hf.values]; exact ha.imp fun _ _ hr => hr.mono he
  · rw [hf.cache]; exact hm.mono he

/-- A simultaneous-substitution traversal preserves all persistent scope caches and its readable context. -/
theorem ScopeCachesWF.block_preserves {t env locals e x depth out xs}
    (hw : TermsWF t env locals) (hc : ScopeCachesWF t env locals)
    (hx : ExprReads t env locals e x)
    (ha : List.Forall₂ (ExprReads t env locals) t.scope.values.val xs)
    (hm : BlockMemoWF t env locals xs t.scope.block_cache)
    (h : verified_scope_engine.block scope_backend.Storage.Insts.Leap_kernelScope_storeStore
      t.scope e depth = ok out) : ScopeCachesWF {t with scope := out.2} env locals := by
  have hs := block_spec t env locals xs t.scope e depth out x hw hm hx ha h
  have he : ReadingExtends t {t with scope := out.2} env env := ⟨hs.extension, .refl _, .refl _⟩
  obtain ⟨hf, hg, _⟩ := block_other_caches h
  refine ⟨?_, ?_, xs, hs.arguments ha, hs.memo⟩
  · rw [hf]; exact hc.subst.mono he
  · rw [hg]; exact hc.abstract.mono he

/-- Single-local abstraction preserves caches of all scope traversals. -/
theorem ScopeCachesWF.close {t env locals e x target var ty depth out}
    (hw : TermsWF t env locals) (hc : ScopeCachesWF t env locals)
    (ht : FreeTarget t env locals target var ty) (hx : ExprReads t env locals e x)
    (h : verified_scope_engine.close_atom scope_backend.Storage.Insts.Leap_kernelScope_storeStore
      t.scope e target depth = ok out) : ScopeCachesWF {t with scope := out.2} env locals := by
  have hs := close_atom_spec t env locals target var ty ht t.scope e depth out x
    hw hc.abstract (.refl _) hx h
  have he : ReadingExtends t {t with scope := out.2} env env := ⟨hs.extension, .refl _, .refl _⟩
  obtain ⟨hf, hg, hv⟩ := close_other_caches h
  obtain ⟨xs, ha, hm⟩ := hc.block
  refine ⟨?_, hs.memo, xs, ?_, ?_⟩
  · rw [hf]; exact hc.subst.mono he
  · rw [hv]; exact ha.imp fun _ _ hr => hr.mono he
  · rw [hg]; exact hm.mono he

/-- Replacing block arguments clears their cache when the vector changes and retains the other two caches. -/
theorem ScopeCachesWF.set_arguments {t env locals values xs next}
    (hw : TermsWF t env locals) (hc : ScopeCachesWF t env locals)
    (ha : List.Forall₂ (ExprReads t env locals) values.val xs)
    (h : scope_backend.Storage.set_arguments t.scope values = ok next) :
    ScopeCachesWF {t with scope := next} env locals := by
  obtain ⟨hw', he, hv, hm⟩ := set_arguments_spec hw hc.block ha h
  have hf : next.subst_cache = t.scope.subst_cache ∧ next.abstract_cache = t.scope.abstract_cache := by
    unfold scope_backend.Storage.set_arguments at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨same, _, h⟩ := bind_eq_ok h
    cases same with
    | true => cases Result.ok_injective h; exact ⟨rfl, rfl⟩
    | false =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_, xs, ?_, hm⟩
  · rw [hf.1]; exact hc.subst.mono he
  · rw [hf.2]; exact hc.abstract.mono he
  · rw [hv]; exact ha.imp fun _ _ hr => hr.mono he

/-- The public single-substitution adapter preserves all scope caches. -/
theorem ScopeCachesWF.subst_at {t t' env locals e x value v depth result}
    (hw : TermsWF t env locals) (hc : ScopeCachesWF t env locals)
    (hx : ExprReads t env locals e x) (hv : ExprReads t env locals value v)
    (h : term.Terms.subst_at t e value depth = ok (result, t')) : ScopeCachesWF t' env locals := by
  unfold term.Terms.subst_at term.scope_adapter.single scope_backend.Storage.single at h
  obtain ⟨⟨out, next⟩, hs, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact hc.subst_preserves hw hx hv hs

/-- The public abstraction adapter preserves all scope caches and canonical free-local representatives. -/
theorem abstract_free_invariants {t t' env locals e x var ty depth result}
    (hi : Kernel.Proof.Levels.NamesInjective env.name_keys)
    (hw : TermsWF t env locals) (hc : ScopeCachesWF t env locals)
    (hf : FreeNamesWF t.scope) (hl : locals var = some ty) (hx : ExprReads t env locals e x)
    (h : term.Terms.abstract_free t e var depth = ok (result, t')) :
    ScopeCachesWF t' env locals ∧ FreeNamesWF t'.scope := by
  unfold term.Terms.abstract_free at h
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · cases Result.ok_injective h; exact ⟨hc, hf⟩
  · unfold term.scope_adapter.close at h
    obtain ⟨⟨target, next⟩, hn, h⟩ := bind_eq_ok h
    have hw' := node_wf hi hw (.free hl) hn
    have hc' := hc.node (.free hl) hn
    have hf' := hf.node hn
    have hg := node_spec (env := env) hw.nodes (.free hl) hn
    have ht := hf'.target hg.2
    obtain ⟨⟨out, final⟩, hclose, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨hc'.close hw' ht (hx.mono hg.1) hclose, hf'.close hclose⟩

/-- The public simultaneous-substitution fast paths preserve all scope caches. -/
theorem ScopeCachesWF.many {t env locals values xs e x out}
    (hw : TermsWF t env locals) (hc : ScopeCachesWF t env locals)
    (hr : ExprReads t env locals e x)
    (ha : List.Forall₂ (ExprReads t env locals) values.val xs)
    (h : scope_backend.Storage.many t.scope e values = ok out) :
    ScopeCachesWF {t with scope := out.2} env locals := by
  unfold scope_backend.Storage.many at h
  obtain ⟨empty, he, h⟩ := bind_eq_ok h
  cases empty with
  | true =>
    cases Result.ok_injective h
    exact hc
  | false =>
    have hv : values.val ≠ [] := by simpa [alloc.vec.Vec.is_empty] using he
    have hxpos : 0 < xs.length := by rw [← ha.length_eq]; exact List.length_pos_iff.mpr hv
    have hx : xs ≠ [] := List.ne_nil_of_length_pos hxpos
    obtain ⟨bound, hb, h⟩ := bind_eq_ok h
    have hbound := bound_spec hw hr hb
    split at h
    · cases Result.ok_injective h
      exact hc
    · split at h
      · obtain ⟨last, hl, h⟩ := bind_eq_ok h
        obtain ⟨value, hvalue, h⟩ := bind_eq_ok h
        have hlast : last.val = values.val.length - 1 := by
          have hh := UScalar.sub_equiv (alloc.vec.Vec.len values) 1#usize
          rw [hl] at hh
          simp only [Result.match.ok] at hh
          scalar_tac
        have hlt : last.val < values.val.length := by
          have hp := List.length_pos_iff.mpr hv
          omega
        rw [alloc.vec.Vec.index_slice_index] at hvalue
        have hidx := alloc.vec.Vec.index_usize_spec values last hlt
        rw [hvalue, WP.spec_ok] at hidx
        have hread : ExprReads t env locals value (xs[xs.length - 1]'(by omega)) := by
          rw [hidx]
          have hrel := ha.get hlt (by rw [← ha.length_eq]; exact hlt)
          simpa only [List.get_eq_getElem, hlast, ha.length_eq] using hrel
        exact hc.subst_preserves hw hr hread h
      · obtain ⟨next, hset, h⟩ := bind_eq_ok h
        obtain ⟨hw', hg, hvalues, hm'⟩ := set_arguments_spec hw hc.block ha hset
        have ha' : List.Forall₂ (ExprReads {t with scope := next} env locals) next.values.val xs := by
          rw [hvalues]
          exact ha.imp fun _ _ h => h.mono hg
        have hc' := hc.set_arguments hw ha hset
        exact ScopeCachesWF.block_preserves (t := {t with scope := next}) hw' hc' (hr.mono hg) ha' hm' h

/-- The slice adapter preserves all persistent scope caches. -/
theorem ScopeCachesWF.subst_many {t env locals values xs e x result t'}
    (hw : TermsWF t env locals) (hc : ScopeCachesWF t env locals)
    (hr : ExprReads t env locals e x)
    (ha : List.Forall₂ (ExprReads t env locals) values.val xs)
    (h : term.Terms.subst_many t e values = ok (result, t')) :
    ScopeCachesWF t' env locals := by
  unfold term.Terms.subst_many term.scope_adapter.many at h
  dsimp only at h
  split at h
  · obtain ⟨value, hvalue, h⟩ := bind_eq_ok h
    have hlen : values.val.length = 1 := by scalar_tac
    have hvl : values.val = [value] := by
      have hv := Slice.index_usize_spec values 0#usize (by scalar_tac)
      rw [hvalue, WP.spec_ok] at hv
      have hlist := List.eq_cons_of_length_one hlen
      simp only [show (0#usize : Usize).val = 0 from rfl] at hv
      simpa only [List.get_eq_getElem, List.singleton] using hlist.trans (congrArg List.singleton hv.symm)
    rw [hvl] at ha
    cases ha with
    | cons hv has =>
      cases has
      exact hc.subst_at hw hr hv h
  · obtain ⟨copied, hcopy, h⟩ := bind_eq_ok h
    obtain ⟨⟨out, next⟩, hmany, h⟩ := bind_eq_ok h
    obtain ⟨index, he, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact hc.many hw hr (by simpa only [handles_to_vec hcopy] using ha) hmany

end Kernel.Proof.Terms
