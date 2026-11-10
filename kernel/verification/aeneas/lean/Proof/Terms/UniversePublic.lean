import Proof.Terms.UniverseFrame

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint
open Kernel.Proof.Levels (NamesInjective ParamsRead)

namespace Kernel.Proof.Terms

/-- The persistent term-instance cache is sound for the exact parameter and argument vectors stored beside it. -/
def InstanceCacheWF (t : term.Terms) (env : env.Environment)
    (locals : U32 → Option ConLeche.Expr) : Prop :=
  ∃ ks vs, ParamsRead env.name_keys t.instance_params.val ks ∧
    List.Forall₂ (LevelReads env.name_keys t.u.levels) t.instance_levels.val vs ∧
    UniverseMemoWF t env locals ks vs t.instantiated

private theorem list_read_functional {α β : Type} {R : α → β → Prop}
    (hu : ∀ a b c, R a b → R a c → b = c) {ids xs ys}
    (hx : List.Forall₂ R ids xs) (hy : List.Forall₂ R ids ys) : xs = ys := by
  induction hx generalizing ys with
  | nil => cases hy; rfl
  | cons hx hxs ih =>
    cases hy with
    | cons hy hys => exact congrArg₂ List.cons (hu _ _ _ hx hy) (ih hys)

/-- A stored universe context has unique structural readings. -/
theorem InstanceCacheWF.for_context {t env locals ks vs} (hw : InstanceCacheWF t env locals)
    (hp : ParamsRead env.name_keys t.instance_params.val ks)
    (ha : List.Forall₂ (LevelReads env.name_keys t.u.levels) t.instance_levels.val vs) :
    UniverseMemoWF t env locals ks vs t.instantiated := by
  obtain ⟨ps, us, hps, hus, hm⟩ := hw
  have he : ps = ks := list_read_functional (fun _ _ _ hx hy => by
    obtain ⟨n, hn, rfl⟩ := hx
    obtain ⟨m, hm, rfl⟩ := hy
    rw [hn.functional hm]) hps hp
  have he' : us = vs := list_read_functional (fun _ _ _ hx hy => hx.functional hy) hus ha
  simpa only [he, he'] using hm

/-- Preserved context vectors and extending readings preserve the persistent instance cache. -/
theorem InstanceCacheWF.mono {t t' env locals} (hw : InstanceCacheWF t env locals)
    (he : ReadingExtends t t' env env) (hf : InstanceFrame t t') : InstanceCacheWF t' env locals := by
  obtain ⟨ks, vs, hp, ha, hm⟩ := hw
  refine ⟨ks, vs, ?_, ?_, ?_⟩
  · simpa only [hf.params] using hp
  · simpa only [hf.levels] using ha.imp (fun _ _ h => h.mono (.refl _) he.levels)
  · simpa only [hf.memo] using hm.mono he

/-- An empty persistent memo with empty vectors denotes the empty substitution context. -/
theorem instance_cache_empty {t env locals}
    (hp : t.instance_params.val = []) (ha : t.instance_levels.val = [])
    (hm : t.instantiated.contents.entries = []) : InstanceCacheWF t env locals := by
  refine ⟨[], [], ?_, ?_, ?_⟩
  · rw [hp]; exact .nil
  · rw [ha]; exact .nil
  · intro i r hr
    simp only [hm, List.not_mem_nil] at hr

private theorem clear_extend_u32 {initial empty result : alloc.vec.Vec U32} {args}
    (hc : alloc.vec.Vec.clear alloc.alloc.Global initial = ok empty)
    (he : alloc.vec.Vec.extend_from_slice core.clone.CloneU32 empty args = ok result) :
    result.val = args.val := by
  cases Result.ok_injective hc
  unfold alloc.vec.Vec.extend_from_slice at he
  split at he
  · obtain ⟨copied, hcopy, he⟩ := bind_eq_ok he
    have hs := List.clone_spec (clone := core.clone.CloneU32.clone) (l := args.val)
      (by intros; rfl)
    rw [hcopy, WP.spec_ok] at hs
    cases Result.ok_injective he
    simpa [hs.1, alloc.vec.Vec.new]
  · simp at he

/-- A traversal's memo can be installed with the unchanged readable context. -/
theorem instance_cache_result {before after env locals ks vs memo}
    (hg : ReadingExtends before after env env) (hf : InstanceFrame before after)
    (hp : ParamsRead env.name_keys before.instance_params.val ks)
    (ha : List.Forall₂ (LevelReads env.name_keys before.u.levels) before.instance_levels.val vs)
    (hm : UniverseMemoWF after env locals ks vs memo) :
    InstanceCacheWF {after with instantiated := memo} env locals := by
  have he : ReadingExtends after {after with instantiated := memo} env env := ⟨.refl _, .refl _, .refl _⟩
  refine ⟨ks, vs, ?_, ?_, hm.mono he⟩
  · simpa only [hf.params] using hp
  · simpa only [hf.levels] using ha.imp (fun _ _ h => h.mono (.refl _) hg.levels)

private theorem all_eq_zip (a b : List U32) (hl : a.length = b.length) :
    List.allM (fun (x, y) => core.cmp.PartialEqU32.eq x y) (a.zip b) = ok (decide (a = b)) := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [List.allM, Pure.pure]
  | cons a tail ih =>
    cases b with
    | nil => simp at hl
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [List.zip_cons_cons, List.allM]
      by_cases hab : a = b <;>
        simp [core.cmp.PartialEqU32, liftFun2, core.cmp.impls.PartialEqU32.eq, hab, Pure.pure, ih bs hl]

/-- The context comparison is exact equality of primitive universe handles. -/
theorem vec_slice_ne {a : alloc.vec.Vec U32} {b : Slice U32} :
    alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.ne alloc.alloc.Global core.cmp.PartialEqU32 a b =
      ok (decide (a.val ≠ b.val)) := by
  unfold alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.ne StdModel.sliceEq
  split
  · next he =>
    rw [all_eq_zip _ _ he]
    simp only [bind_ok, decide_not]; rfl
  · next hne =>
    have hne' : a.val ≠ b.val := fun h => hne (congrArg List.length h)
    simp [hne']

/-- The public whole-term instantiator refines con-leche substitution under every universe valuation and preserves the term-store invariant. The caller supplies absence of reachable free locals and correctness of the persistent cache's stored context. -/
theorem instantiate_levels_of_memo {t env locals e x ps us ks vs result t'}
    (hi : NamesInjective env.name_keys) (hw : TermsWF t env locals)
    (hm : InstanceCacheWF t env locals) (hr : ExprReads t env locals e x) (hf : x.hasFvar = false)
    (hp : ParamsRead env.name_keys ps.val ks)
    (ha : List.Forall₂ (LevelReads env.name_keys t.u.levels) us.val vs)
    (h : term.Terms.instantiate_levels t e ps us = ok (result, t')) :
    TermsWF t' env locals ∧ ReadingExtends t t' env env ∧ InstanceCacheWF t' env locals ∧
      EvalExprReads t' env locals result (x.instantiateLevelParams ks vs) := by
  unfold term.Terms.instantiate_levels at h
  obtain ⟨empty, hempty, h⟩ := bind_eq_ok h
  cases empty with
  | true =>
    cases Result.ok_injective h
    have he : ps.val = [] := by simpa [core.slice.Slice.is_empty, Slice.length] using hempty
    rw [he] at hp
    cases hp
    rw [Kernel.Proof.Levels.instantiate_nil]
    exact ⟨hw, readingExtends_refl _ _, hm, .of_reads hr⟩
  | false =>
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
    obtain ⟨metadata, hmetadata, h⟩ := bind_eq_ok h
    have hmeta := hw.metadata.index hw.metas hr hmetadata
    cases hpoly : metadata.polymorphic with
    | false =>
      simp only [hpoly, Bool.false_eq_true, ↓reduceIte] at h
      cases Result.ok_injective h
      rw [instantiateLevelParams_nonpolymorphic hf (hmeta.polymorphic.symm.trans hpoly)]
      exact ⟨hw, readingExtends_refl _ _, hm, .of_reads hr⟩
    | true =>
      simp only [hpoly, ↓reduceIte] at h
      obtain ⟨identity, hid, h⟩ := bind_eq_ok h
      cases identity with
      | true =>
        cases Result.ok_injective h
        rw [Kernel.Proof.Levels.identity_spec hw.levels.storage hp ha hid, Kernel.Proof.Levels.instantiate_params]
        exact ⟨hw, readingExtends_refl _ _, hm, .of_reads hr⟩
      | false =>
        obtain ⟨⟨cache, replacement⟩, htake, h⟩ := bind_eq_ok h
        unfold core.mem.take at htake
        obtain ⟨newCache, _, htake⟩ := bind_eq_ok htake
        cases Result.ok_injective htake
        obtain ⟨paramsDiffer, hparams, h⟩ := bind_eq_ok h
        rw [vec_slice_ne] at hparams
        cases paramsDiffer with
        | true =>
          obtain ⟨cache1, hclear, h⟩ := bind_eq_ok h
          obtain ⟨params0, hcparams, h⟩ := bind_eq_ok h
          obtain ⟨params1, heparams, h⟩ := bind_eq_ok h
          obtain ⟨levels0, hclevels, h⟩ := bind_eq_ok h
          obtain ⟨levels1, helevels, h⟩ := bind_eq_ok h
          obtain ⟨⟨index, next, final⟩, hgo, h⟩ := bind_eq_ok h
          have hframe := instantiate_levels_go_frame ps us _ _ _ _ _ _ hgo
          cases Result.ok_injective h
          have hw0 : TermsWF {t with instantiated := replacement, instance_params := params1, instance_levels := levels1} env locals := hw.transport rfl rfl rfl
          obtain ⟨hw', hg, hmem, hout⟩ := instantiate_levels_go_spec env locals ps us ks vs hi hp
            _ e cache1 result next final x hw0 ha (universe_memo_clear hclear) (hr.mono ⟨.refl _, .refl _, .refl _⟩) hf hgo
          have hpc := clear_extend_u32 hcparams heparams
          have hlc := clear_extend_u32 hclevels helevels
          have hcache := instance_cache_result hg hframe
            (by simpa only [hpc] using hp) (by simpa only [hlc] using ha) hmem
          exact ⟨hw'.transport rfl rfl rfl, ⟨hg.nodes, hg.levels, hg.names⟩, hcache,
            hout.mono ⟨.refl _, .refl _, .refl _⟩⟩
        | false =>
          have hparams' : t.instance_params.val = ps.val := by simpa using hparams
          obtain ⟨levelsDiffer, hlevels, h⟩ := bind_eq_ok h
          rw [vec_slice_ne] at hlevels
          cases levelsDiffer with
          | true =>
            obtain ⟨cache1, hclear, h⟩ := bind_eq_ok h
            obtain ⟨params0, hcparams, h⟩ := bind_eq_ok h
            obtain ⟨params1, heparams, h⟩ := bind_eq_ok h
            obtain ⟨levels0, hclevels, h⟩ := bind_eq_ok h
            obtain ⟨levels1, helevels, h⟩ := bind_eq_ok h
            obtain ⟨⟨index, next, final⟩, hgo, h⟩ := bind_eq_ok h
            have hframe := instantiate_levels_go_frame ps us _ _ _ _ _ _ hgo
            cases Result.ok_injective h
            have hw0 : TermsWF {t with instantiated := replacement, instance_params := params1, instance_levels := levels1} env locals := hw.transport rfl rfl rfl
            obtain ⟨hw', hg, hmem, hout⟩ := instantiate_levels_go_spec env locals ps us ks vs hi hp
              _ e cache1 result next final x hw0 ha (universe_memo_clear hclear) (hr.mono ⟨.refl _, .refl _, .refl _⟩) hf hgo
            have hpc := clear_extend_u32 hcparams heparams
            have hlc := clear_extend_u32 hclevels helevels
            have hcache := instance_cache_result hg hframe
              (by simpa only [hpc] using hp) (by simpa only [hlc] using ha) hmem
            exact ⟨hw'.transport rfl rfl rfl, ⟨hg.nodes, hg.levels, hg.names⟩, hcache,
              hout.mono ⟨.refl _, .refl _, .refl _⟩⟩
          | false =>
            have hlevels' : t.instance_levels.val = us.val := by simpa using hlevels
            have hm0 : UniverseMemoWF t env locals ks vs t.instantiated :=
              hm.for_context (by simpa only [hparams'] using hp) (by simpa only [hlevels'] using ha)
            obtain ⟨⟨index, next, final⟩, hgo, h⟩ := bind_eq_ok h
            have hframe := instantiate_levels_go_frame ps us _ _ _ _ _ _ hgo
            cases Result.ok_injective h
            have he : ReadingExtends t {t with instantiated := replacement} env env :=
              ⟨.refl _, .refl _, .refl _⟩
            obtain ⟨hw', hg, hmem, hout⟩ := instantiate_levels_go_spec env locals ps us ks vs hi hp
              _ e t.instantiated result next final x (hw.transport (t' := {t with instantiated := replacement}) rfl rfl rfl) ha (hm0.mono he) (hr.mono he) hf hgo
            have hcache := instance_cache_result hg hframe
              (by simpa only [hparams'] using hp) (by simpa only [hlevels'] using ha) hmem
            exact ⟨hw'.transport rfl rfl rfl, ⟨hg.nodes, hg.levels, hg.names⟩, hcache,
              hout.mono ⟨.refl _, .refl _, .refl _⟩⟩

end Kernel.Proof.Terms
