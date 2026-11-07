import Proof.Terms.EvalConstruction

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint
open Kernel.Proof.Levels (NamesInjective ParamsRead EvalReads)

namespace Kernel.Proof.Terms

/-- Substituting a vector of universes preserves the term invariant and each result's value at every valuation. -/
theorem subst_levels_loop_spec (env : env.Environment) (locals : U32 → Option ConLeche.Expr)
    (ps us : Slice U32) (ks : List ConLeche.Name) (vs : List ConLeche.Level)
    (hi : NamesInjective env.name_keys) (hp : ParamsRead env.name_keys ps.val ks) :
    ∀ iter t out t' out' levels accum,
      TermsWF t env locals →
      List.Forall₂ (LevelReads env.name_keys t.u.levels) us.val vs →
      List.Forall₂ (LevelReads env.name_keys t.u.levels) (iter.slice.val.drop iter.i) levels →
      List.Forall₂ (EvalReads env.name_keys t.u.levels) out.val accum →
      term.Terms.instantiate_levels.subst_levels_loop ps us iter t out = ok (t', out') →
      TermsWF t' env locals ∧ ReadingExtends t t' env env ∧
        List.Forall₂ (EvalReads env.name_keys t'.u.levels) out'.val
          (accum ++ levels.map (ConLeche.Level.subst ks vs)) := by
  partial_induct term.Terms.instantiate_levels.subst_levels_loop
  intro rec ih iter t out t' out' levels accum hw ha hl ho h
  dsimp only at h
  obtain ⟨⟨item, rest⟩, hn, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hn
  split at hn
  · next hlt =>
    cases Result.ok_injective hn
    rw [List.drop_eq_getElem_cons hlt] at hl
    cases hl with
    | @cons index u ids rest hl hls =>
      obtain ⟨⟨i, next⟩, hs, h⟩ := bind_eq_ok h
      have helem : iter.slice[iter.i]'hlt = iter.slice.val[iter.i]'hlt := rfl
      rw [helem] at hs
      obtain ⟨hw', hg, hr⟩ := terms_subst_level_wf hi hw hl hp ha hs
      obtain ⟨out1, hout, h⟩ := bind_eq_ok h
      have hout' : out1.val = out.val ++ [i] := by
        unfold alloc.vec.Vec.push at hout
        dsimp only at hout
        split at hout
        · cases Result.ok_injective hout; simp [List.concat_eq_append]
        · simp at hout
      have ho' : List.Forall₂ (EvalReads env.name_keys next.u.levels) out1.val
          (accum ++ [ConLeche.Level.subst ks vs u]) := by
        rw [hout']
        exact List.rel_append (ho.imp fun _ _ h => h.mono hg.levels) (.cons hr .nil)
      obtain ⟨hw'', hg', hr'⟩ := ih _ next out1 t' out' _ _ hw'
        (ha.imp fun _ _ h => h.mono (.refl _) hg.levels)
        (hls.imp fun _ _ h => h.mono (.refl _) hg.levels) ho' h
      refine ⟨hw'', readingExtends_trans hg hg', ?_⟩
      simpa only [List.map_cons, List.append_assoc, List.singleton_append] using hr'
  · next hge =>
    cases Result.ok_injective hn
    cases Result.ok_injective h
    rw [List.drop_eq_nil_iff.mpr (by simpa using hge)] at hl
    cases hl
    exact ⟨hw, readingExtends_refl _ _, by simpa using ho⟩

/-- Wrapping an allocated universe vector preserves its logical contents. -/
theorem universe_args_new {values args}
    (h : expr_ast.universe_args.UniverseArgs.new values = ok args) :
    universeIds args = values.val := by
  unfold expr_ast.universe_args.UniverseArgs.new at h
  simp only [alloc.vec.Vec.is_empty, bind_ok] at h
  split at h
  · next he =>
    cases Result.ok_injective h
    simpa only [universeIds] using (List.isEmpty_iff.mp he).symm
  · simp only [lift, bind_ok, alloc.sync.Arc.new] at h
    cases Result.ok_injective h
    rfl

/-- The generated universe-argument substitution wraps its vector without changing any readings. -/
theorem subst_levels_spec {t env locals ls ps us ks vs levels args t'}
    (hi : NamesInjective env.name_keys) (hw : TermsWF t env locals)
    (hp : ParamsRead env.name_keys ps.val ks)
    (ha : List.Forall₂ (LevelReads env.name_keys t.u.levels) us.val vs)
    (hl : List.Forall₂ (LevelReads env.name_keys t.u.levels) ls.val levels)
    (h : term.Terms.instantiate_levels.subst_levels t ls ps us = ok (args, t')) :
    TermsWF t' env locals ∧ ReadingExtends t t' env env ∧
      List.Forall₂ (EvalReads env.name_keys t'.u.levels) (universeIds args)
        (levels.map (ConLeche.Level.subst ks vs)) := by
  unfold term.Terms.instantiate_levels.subst_levels at h
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at h
  obtain ⟨⟨next, out⟩, hs, h⟩ := bind_eq_ok h
  obtain ⟨args', ha', h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hw', hg, hr⟩ := subst_levels_loop_spec env locals ps us ks vs hi hp
    _ t _ t' out levels [] hw ha (by simpa using hl) .nil hs
  refine ⟨hw', hg, ?_⟩
  have hargs := universe_args_new ha'
  simpa only [hargs, List.nil_append] using hr

end Kernel.Proof.Terms
