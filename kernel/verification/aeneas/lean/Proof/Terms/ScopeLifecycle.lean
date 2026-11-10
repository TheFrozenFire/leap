import Proof.Terms.NodePrefix
import Proof.Terms.BlockPublic
import Proof.Terms.AbstractPublic
import Proof.Terms.Rewind

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- All persistent scope-operation caches are sound in the current term store. -/
structure ScopeCachesWF (t : term.Terms) (env : env.Environment)
    (locals : U32 → Option ConLeche.Expr) : Prop where
  subst : SubstMemoWF t env locals t.scope.subst_cache
  abstract : AbstractMemoWF t env locals t.scope.abstract_cache
  block : BlockCacheWF t env locals

/-- Extending readings with unchanged cache records and argument vector preserves all scope caches. -/
theorem ScopeCachesWF.mono {t t' env locals} (hw : ScopeCachesWF t env locals)
    (he : ReadingExtends t t' env env) (hf : ScopeFrame t.scope t'.scope) :
    ScopeCachesWF t' env locals := by
  obtain ⟨xs, ha, hm⟩ := hw.block
  refine ⟨?_, ?_, xs, ?_, ?_⟩
  · rw [hf.subst]; exact hw.subst.mono he
  · rw [hf.abstract]; exact hw.abstract.mono he
  · rw [hf.values]; exact ha.imp fun _ _ h => h.mono he
  · rw [hf.block]; exact hm.mono he

private theorem cache_default_empty {cache}
    (h : verified_cache.Cache.Insts.CoreDefaultDefault.default = ok cache) :
    cache.data.contents.entries = [] := by
  unfold verified_cache.Cache.Insts.CoreDefaultDefault.default at h
  obtain ⟨map, hm, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hm
  obtain ⟨_, _, hm⟩ := bind_eq_ok hm
  cases Result.ok_injective hm
  rfl

/-- Empty scope caches denote no stored computations and the empty argument context. -/
theorem scope_caches_empty {t env locals}
    (hs : t.scope.subst_cache.data.contents.entries = [])
    (ha : t.scope.abstract_cache.data.contents.entries = [])
    (hb : t.scope.block_cache.data.contents.entries = []) (hv : t.scope.values.val = []) :
    ScopeCachesWF t env locals := by
  refine ⟨?_, ?_, [], ?_, ?_⟩
  · intro key value h; simp [hs] at h
  · intro key value h; simp [ha] at h
  · rw [hv]; exact .nil
  · intro key value h; simp [hb] at h

private theorem scope_default_cache_data {s}
    (h : scope_backend.Storage.Insts.CoreDefaultDefault.default = ok s) :
    s.subst_cache.data.contents.entries = [] ∧ s.abstract_cache.data.contents.entries = [] ∧
      s.block_cache.data.contents.entries = [] ∧ s.values.val = [] := by
  unfold scope_backend.Storage.Insts.CoreDefaultDefault.default at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨cache, hc, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have he := cache_default_empty hc
  exact ⟨he, he, he, rfl⟩

/-- Initial term storage has sound empty scope-operation caches. -/
theorem terms_default_scope_caches {t env locals}
    (h : term.Terms.Insts.CoreDefaultDefault.default = ok t) : ScopeCachesWF t env locals := by
  unfold term.Terms.Insts.CoreDefaultDefault.default at h
  obtain ⟨scope, hs, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hs, ha, hb, hv⟩ := scope_default_cache_data hs
  exact scope_caches_empty hs ha hb hv

private theorem scope_fork_cache_data {s s'} (h : scope_backend.Storage.fork s = ok s') :
    s'.subst_cache.data.contents.entries = [] ∧ s'.abstract_cache.data.contents.entries = [] ∧
      s'.block_cache.data.contents.entries = [] ∧ s'.values.val = [] := by
  unfold scope_backend.Storage.fork at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨cache, hc, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have he := cache_default_empty hc
  exact ⟨he, he, he, rfl⟩

/-- Forked workers have empty scope-operation caches and argument vectors. -/
theorem terms_fork_scope_caches {t t' env locals} (h : term.Terms.fork t = ok t') :
    ScopeCachesWF t' env locals := by
  unfold term.Terms.fork at h
  obtain ⟨scope, hs, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hs, ha, hb, hv⟩ := scope_fork_cache_data hs
  exact scope_caches_empty hs ha hb hv

private theorem scope_freeze_frame {s answer s'} (h : scope_backend.Storage.freeze s = ok (answer, s')) :
    ScopeFrame s s' := by
  unfold scope_backend.Storage.freeze at h
  obtain ⟨⟨flag, nodes⟩, _, h⟩ := bind_eq_ok h
  cases flag with
  | false => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
  | true =>
    obtain ⟨⟨flag, metadata⟩, _, h⟩ := bind_eq_ok h
    cases flag with
    | false => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
    | true =>
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨rfl, rfl, rfl, rfl⟩

/-- Committing storage preserves every scope cache's semantic meaning. -/
theorem ScopeCachesWF.freeze {t t' env locals} (hw : ScopeCachesWF t env locals)
    (h : term.Terms.freeze t = ok t') : ScopeCachesWF t' env locals := by
  obtain ⟨hn, hm, hu⟩ := terms_freeze_spec h
  have he : ReadingExtends t t' env env :=
    ⟨fun _ _ hi => by simpa only [hn] using hi,
      fun _ _ hi => by simpa only [hu] using hi, .refl _⟩
  apply hw.mono he
  unfold term.Terms.freeze at h
  obtain ⟨⟨flag, scope⟩, hs, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact scope_freeze_frame hs

/-- General syntax construction preserves all scope-operation cache records. -/
theorem node_scope_frame {t node result t'}
    (h : term.Terms.node t node = ok (result, t')) : ScopeFrame t.scope t'.scope := by
  cases node with
  | Free var => exact free_node_scope_frame h
  | _ =>
    unfold term.Terms.node scope_backend.Storage.construct at h
    obtain ⟨out, hc, h⟩ := bind_eq_ok h
    obtain ⟨leaf, _, hc⟩ := bind_eq_ok hc
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact storage_node_scope_frame (by intro i; simp) hc

/-- Syntax construction keeps every scope cache sound as readings extend. -/
theorem ScopeCachesWF.node {t t' env locals node x result}
    (hw : ScopeCachesWF t env locals) (hr : NodeReads t env locals node x)
    (h : term.Terms.node t node = ok (result, t')) : ScopeCachesWF t' env locals :=
  hw.mono (node_reading_extends h) (node_scope_frame h)

/-- Lifting preserves all persistent scope-operation caches. -/
theorem shift_scope_caches {t env locals amount e depth out x}
    (hw : TermsWF t env locals) (hc : ScopeCachesWF t env locals) (hr : ExprReads t env locals e x)
    (h : verified_scope_engine.shift scope_backend.Storage.Insts.Leap_kernelScope_storeStore
      t.scope e depth amount = ok out) : ScopeCachesWF {t with scope := out.2} env locals := by
  have hs := shift_spec t env locals amount t.scope e depth out x hw hr h
  exact hc.mono ⟨hs.extension, .refl _, .refl _⟩ (shift_scope_frame amount _ _ _ _ h)

private theorem cache_release_empty {cache cache'} (h : verified_cache.Cache.release cache = ok cache') :
    cache'.data.contents.entries = [] := by
  unfold verified_cache.Cache.release at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨map, hm, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    cases Result.ok_injective hm
    rfl
  · obtain ⟨map, hm, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    apply cache_default_empty
    simpa only [verified_cache.Cache.Insts.CoreDefaultDefault.default, hm, bind_ok]

private theorem rewind_loop_frame (length : Usize) :
    ∀ removed s s', scope_backend.Storage.rewind_loop removed s length = ok s' → ScopeFrame s s' := by
  partial_induct scope_backend.Storage.rewind_loop
  intro rec ih removed s s' h
  dsimp only at h
  obtain ⟨⟨o, rest⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact .refl _
  | some node =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨kept, _, h⟩ := bind_eq_ok h
    cases kept with
    | none =>
      obtain ⟨⟨_, hints⟩, _, h⟩ := bind_eq_ok h
      have hf := ih rest {s with hints := hints} s' h
      exact ⟨hf.subst, hf.abstract, hf.block, hf.values⟩
    | some bucket =>
      obtain ⟨hints, _, h⟩ := bind_eq_ok h
      have hf := ih rest {s with hints := hints} s' h
      exact ⟨hf.subst, hf.abstract, hf.block, hf.values⟩

private theorem scope_rewind_cache_data {s s' length}
    (h : scope_backend.Storage.rewind s length = ok (true, s')) :
    s'.subst_cache.data.contents.entries = [] ∧ s'.abstract_cache.data.contents.entries = [] ∧
      s'.block_cache.data.contents.entries = [] ∧ s'.values.val = [] := by
  unfold scope_backend.Storage.rewind at h
  obtain ⟨c, hs, h⟩ := bind_eq_ok h
  obtain ⟨c1, ha, h⟩ := bind_eq_ok h
  obtain ⟨c2, hb, h⟩ := bind_eq_ok h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  have hcs := cache_release_empty hs
  have hca := cache_release_empty ha
  have hcb := cache_release_empty hb
  have hcv : v.val = [] := by cases Result.ok_injective hv; rfl
  obtain ⟨choice, hc, h⟩ := bind_eq_ok h
  cases choice with
  | inl _ =>
    obtain ⟨⟨removed, nodes⟩, hn, h⟩ := bind_eq_ok h
    cases removed with
    | none => simp at h
    | some removed =>
      obtain ⟨⟨answer, metadata⟩, hm, h⟩ := bind_eq_ok h
      cases answer with
      | false => simp at h
      | true =>
        obtain ⟨out, ho, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have hf := rewind_loop_frame length _ _ _ ho
        exact ⟨by simpa only [hf.subst] using hcs,
          by simpa only [hf.abstract] using hca,
          by simpa only [hf.block] using hcb, by simpa only [hf.values] using hcv⟩
  | inr pair =>
    cases Result.ok_injective h
    split at hc <;> (try split at hc)
    all_goals try simp at hc
    obtain ⟨⟨answer, nodes⟩, hn, hc⟩ := bind_eq_ok hc
    cases answer with
    | false => simp at hc
    | true =>
      obtain ⟨⟨answer, metadata⟩, hm, hc⟩ := bind_eq_ok hc
      cases answer with
      | false => simp at hc
      | true =>
        obtain ⟨hints, _, hc⟩ := bind_eq_ok hc
        cases Result.ok_injective hc
        exact ⟨hcs, hca, hcb, hcv⟩

/-- Rewinding clears every scope-operation cache before reclaimed handles can be reused. -/
theorem terms_rewind_scope_caches {t t' env locals checkpoint}
    (h : term.Terms.rewind t checkpoint = ok t') : ScopeCachesWF t' env locals := by
  unfold term.Terms.rewind at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨answer, scope⟩, hs, h⟩ := bind_eq_ok h
  cases answer with
  | false => simp [massert] at h
  | true =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨hs, ha, hb, hv⟩ := scope_rewind_cache_data hs
    exact scope_caches_empty hs ha hb hv

end Kernel.Proof.Terms
