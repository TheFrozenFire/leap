import Proof.Terms.NodePrefix
import Proof.Terms.UniversePublic
import Proof.Terms.Rewind

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

private theorem default_memo_empty {memo : UniverseMemo}
    (h : std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default U32 U32
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = ok memo) : memo.contents.entries = [] := by
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

/-- Initial term storage has a valid empty universe-instantiation cache. -/
theorem terms_default_instance_cache {t env locals}
    (h : term.Terms.Insts.CoreDefaultDefault.default = ok t) : InstanceCacheWF t env locals := by
  unfold term.Terms.Insts.CoreDefaultDefault.default at h
  obtain ⟨scope, _, h⟩ := bind_eq_ok h
  obtain ⟨univs, _, h⟩ := bind_eq_ok h
  obtain ⟨memo, hm, h⟩ := bind_eq_ok h
  obtain ⟨values, hv, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  cases Result.ok_injective hv
  exact instance_cache_empty rfl rfl (default_memo_empty hm)

/-- Forked workers start with an empty private instance cache and context. -/
theorem terms_fork_instance_cache {t t' env locals} (h : term.Terms.fork t = ok t') :
    InstanceCacheWF t' env locals := by
  unfold term.Terms.fork at h
  obtain ⟨scope, _, h⟩ := bind_eq_ok h
  obtain ⟨univs, _, h⟩ := bind_eq_ok h
  obtain ⟨memo, hm, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact instance_cache_empty rfl rfl (default_memo_empty hm)

/-- Rewinding clears instances and their context before suffix handles can be reused. -/
theorem terms_rewind_instance_cache {t t' env locals checkpoint}
    (h : term.Terms.rewind t checkpoint = ok t') : InstanceCacheWF t' env locals := by
  unfold term.Terms.rewind at h
  obtain ⟨memo, hm, h⟩ := bind_eq_ok h
  obtain ⟨params, hp, h⟩ := bind_eq_ok h
  obtain ⟨levels, hl, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, scope⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨univs, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  cases Result.ok_injective hp
  cases Result.ok_injective hl
  cases Result.ok_injective hm
  exact instance_cache_empty rfl rfl rfl

/-- Committing preserves the readable universe-instantiation context and its cached answers. -/
theorem InstanceCacheWF.freeze {t t' env locals} (hw : InstanceCacheWF t env locals)
    (h : term.Terms.freeze t = ok t') : InstanceCacheWF t' env locals := by
  obtain ⟨hn, hm, hu⟩ := terms_freeze_spec h
  have he : ReadingExtends t t' env env :=
    ⟨fun _ _ hi => by simpa only [hn] using hi,
      fun _ _ hi => by simpa only [hu] using hi, .refl _⟩
  apply hw.mono he
  unfold term.Terms.freeze at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, rfl, rfl⟩

/-- Constructing syntax keeps every cached universe instance sound. -/
theorem node_instance_cache_wf {t t' env locals node x result}
    (hw : InstanceCacheWF t env locals) (hr : NodeReads t env locals node x)
    (h : term.Terms.node t node = ok (result, t')) : InstanceCacheWF t' env locals :=
  hw.mono (node_reading_extends h) (node_frame h)

/-- Substituting a universe keeps the persistent term-instance memo sound as its arena grows. -/
theorem subst_level_instance_cache_wf {t t' env locals index u ps args ks vs result}
    (hi : Kernel.Proof.Levels.NamesInjective env.name_keys) (hw : TermsWF t env locals)
    (hm : InstanceCacheWF t env locals) (hr : LevelReads env.name_keys t.u.levels index u)
    (hp : Kernel.Proof.Levels.ParamsRead env.name_keys ps.val ks)
    (ha : List.Forall₂ (LevelReads env.name_keys t.u.levels) args.val vs)
    (h : term.Terms.subst_level t index ps args = ok (result, t')) : InstanceCacheWF t' env locals :=
  hm.mono (terms_subst_level_wf hi hw hr hp ha h).2.1 (subst_level_frame h)

/-- Updating only scope storage retains the instance cache whenever expression readings extend. -/
theorem InstanceCacheWF.scope {t env locals scope'} (hw : InstanceCacheWF t env locals)
    (he : ArenaExtends t.scope.nodes scope'.nodes) :
    InstanceCacheWF {t with scope := scope'} env locals :=
  hw.mono ⟨he, .refl _, .refl _⟩ ⟨rfl, rfl, rfl⟩

end Kernel.Proof.Terms
