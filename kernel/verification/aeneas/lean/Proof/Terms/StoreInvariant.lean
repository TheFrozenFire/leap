import Proof.Terms.Apps
import Proof.Terms.PublicInvariants

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint
open Kernel.Proof.Levels (NamesInjective ParamsRead)

namespace Kernel.Proof.Terms

/-- The term store's syntax, canonical free locals, and persistent scope and universe caches agree with their readings. Imported compound handles need not be unique. -/
structure StoreInvariant (t : term.Terms) (env : env.Environment)
    (locals : U32 → Option ConLeche.Expr) : Prop where
  terms : TermsWF t env locals
  scopes : ScopeCachesWF t env locals
  frees : FreeNamesWF t.scope
  instances : InstanceCacheWF t env locals

/-- Initialization establishes all term-store invariants from empty caches. -/
theorem store_default {t env locals}
    (h : term.Terms.Insts.CoreDefaultDefault.default = ok t) : StoreInvariant t env locals :=
  ⟨terms_default_wf h, terms_default_scope_caches h, terms_default_free_names h,
    terms_default_instance_cache h⟩

/-- Canonical construction preserves syntax and all persistent cache meanings. -/
theorem StoreInvariant.node {t t' env locals node x result}
    (hw : StoreInvariant t env locals) (hi : NamesInjective env.name_keys)
    (hr : NodeReads t env locals node x)
    (h : term.Terms.node t node = ok (result, t')) : StoreInvariant t' env locals :=
  ⟨node_wf hi hw.terms hr h, hw.scopes.node hr h, hw.frees.node h,
    node_instance_cache_wf hw.instances hr h⟩

/-- Imported nodes preserve cache soundness while permitting compound duplicates. -/
theorem StoreInvariant.import_node {t t' env locals node x result}
    (hw : StoreInvariant t env locals) (hi : NamesInjective env.name_keys)
    (hr : NodeReads t env locals node x)
    (h : term.Terms.import_node t node = ok (result, t')) : StoreInvariant t' env locals := by
  obtain ⟨hw', he, _⟩ := import_node_spec hi hw.terms hr h
  exact ⟨hw', hw.scopes.mono he (import_node_scope_frame h), hw.frees.import_node h,
    hw.instances.mono he (import_node_instance_frame h)⟩

/-- Appending imported non-free syntax preserves canonical locals and all caches. -/
theorem StoreInvariant.append {t env locals node x metadata result next}
    (hw : StoreInvariant t env locals) (hr : NodeReads t env locals node x)
    (hfree : ∀ var, node ≠ expr_ast.Node.Free var)
    (htop : Earlier node (arenaData t.scope.nodes).length) (hm : MetaReads metadata x)
    (h : scope_backend.Storage.append t.scope node metadata = ok (result, next)) :
    StoreInvariant {t with scope := next} env locals := by
  have he := (append_reads hw.terms.nodes.base hr h).1
  exact ⟨hw.terms.append hr htop hm h, hw.scopes.mono he (append_scope_frame h), hw.frees.append hfree h,
    hw.instances.mono he ⟨rfl, rfl, rfl⟩⟩

/-- Lifting preserves every cache and the canonical free-name table. -/
theorem StoreInvariant.shift {t env locals amount e depth out x}
    (hw : StoreInvariant t env locals) (hr : ExprReads t env locals e x)
    (h : verified_scope_engine.shift scope_backend.Storage.Insts.Leap_kernelScope_storeStore
      t.scope e depth amount = ok out) : StoreInvariant {t with scope := out.2} env locals := by
  have hs := shift_spec t env locals amount t.scope e depth out x hw.terms hr h
  have he : ReadingExtends t {t with scope := out.2} env env := ⟨hs.extension, .refl _, .refl _⟩
  exact ⟨hs.wf, shift_scope_caches hw.terms hw.scopes hr h, hw.frees.shift h,
    hw.instances.mono he ⟨rfl, rfl, rfl⟩⟩

/-- Single substitution preserves all term-store invariants. -/
theorem StoreInvariant.subst {t env locals e x value v depth out}
    (hw : StoreInvariant t env locals) (hx : ExprReads t env locals e x)
    (hv : ExprReads t env locals value v)
    (h : verified_scope_engine.subst scope_backend.Storage.Insts.Leap_kernelScope_storeStore
      t.scope e value depth = ok out) : StoreInvariant {t with scope := out.2} env locals := by
  have hs := subst_spec t env locals value t.scope e depth out x v hw.terms hw.scopes.subst hx hv h
  have he : ReadingExtends t {t with scope := out.2} env env := ⟨hs.extension, .refl _, .refl _⟩
  exact ⟨hs.wf, hw.scopes.subst_preserves hw.terms hx hv h, hw.frees.subst h,
    hw.instances.mono he ⟨rfl, rfl, rfl⟩⟩

/-- Setting a block context preserves every invariant and clears precisely the context-dependent cache. -/
theorem StoreInvariant.set_arguments {t env locals values xs next}
    (hw : StoreInvariant t env locals)
    (ha : List.Forall₂ (ExprReads t env locals) values.val xs)
    (h : scope_backend.Storage.set_arguments t.scope values = ok next) :
    StoreInvariant {t with scope := next} env locals := by
  obtain ⟨hw', he, _, _⟩ := set_arguments_spec hw.terms hw.scopes.block ha h
  exact ⟨hw', hw.scopes.set_arguments hw.terms ha h, hw.frees.set_arguments h,
    hw.instances.mono he ⟨rfl, rfl, rfl⟩⟩

/-- Simultaneous substitution uses the context established by the reachable store itself. -/
theorem StoreInvariant.block {t env locals e x depth out xs}
    (hw : StoreInvariant t env locals) (hx : ExprReads t env locals e x)
    (ha : List.Forall₂ (ExprReads t env locals) t.scope.values.val xs)
    (h : verified_scope_engine.block scope_backend.Storage.Insts.Leap_kernelScope_storeStore
      t.scope e depth = ok out) : StoreInvariant {t with scope := out.2} env locals := by
  have hm := hw.scopes.block.for_context ha
  have hs := block_spec t env locals xs t.scope e depth out x hw.terms hm hx ha h
  have he : ReadingExtends t {t with scope := out.2} env env := ⟨hs.extension, .refl _, .refl _⟩
  exact ⟨hs.wf, hw.scopes.block_preserves hw.terms hx ha hm h, hw.frees.block h,
    hw.instances.mono he ⟨rfl, rfl, rfl⟩⟩

/-- The simultaneous-substitution wrapper preserves all invariants through its fast paths. -/
theorem StoreInvariant.many {t env locals e x values xs out}
    (hw : StoreInvariant t env locals) (hx : ExprReads t env locals e x)
    (ha : List.Forall₂ (ExprReads t env locals) values.val xs)
    (h : scope_backend.Storage.many t.scope e values = ok out) : StoreInvariant {t with scope := out.2} env locals := by
  have hs := many_spec hw.terms hw.scopes.block hw.scopes.subst hx ha h
  have he : ReadingExtends t {t with scope := out.2} env env := ⟨hs.extension, .refl _, .refl _⟩
  exact ⟨hs.wf, hw.scopes.many hw.terms hx ha h, hw.frees.many h,
    hw.instances.mono he ⟨rfl, rfl, rfl⟩⟩

/-- Single-local abstraction obtains target uniqueness from the stored free-name table. -/
theorem StoreInvariant.close {t env locals e x target ty depth out} {var : U32}
    (hw : StoreInvariant t env locals) (hx : ExprReads t env locals e x)
    (hv : ExprReads t env locals target (.fvar var.val ty))
    (h : verified_scope_engine.close_atom scope_backend.Storage.Insts.Leap_kernelScope_storeStore
      t.scope e target depth = ok out) : StoreInvariant {t with scope := out.2} env locals := by
  have ht := hw.frees.target hv
  have hs := close_atom_spec t env locals target var ty ht t.scope e depth out x
    hw.terms hw.scopes.abstract (.refl _) hx h
  have he : ReadingExtends t {t with scope := out.2} env env := ⟨hs.extension, .refl _, .refl _⟩
  exact ⟨hs.wf, hw.scopes.close hw.terms ht hx h, hw.frees.close h,
    hw.instances.mono he ⟨rfl, rfl, rfl⟩⟩

/-- Range abstraction preserves all persistent cache meanings. -/
theorem StoreInvariant.abstract_range {t t' env locals e x lo hi result}
    (hw : StoreInvariant t env locals) (hn : NamesInjective env.name_keys)
    (hx : ExprReads t env locals e x)
    (h : term.Terms.abstract_range t e lo hi = ok (result, t')) : StoreInvariant t' env locals := by
  obtain ⟨hw', he, _⟩ := abstract_range_spec hn hw.terms hx h
  exact ⟨hw', hw.scopes.mono he (abstract_range_effect (R := fun t t' => ScopeFrame t.scope t'.scope) h).holds,
    (abstract_range_effect (R := fun t t' => FreeNamesWF t.scope → FreeNamesWF t'.scope) h).holds hw.frees,
    hw.instances.mono he (abstract_range_effect (R := InstanceFrame) h).holds⟩

/-- Universe instantiation preserves scope caches even when their keys name imported duplicates. -/
theorem StoreInvariant.instantiate_levels {t t' env locals e x ps us ks vs result}
    (hw : StoreInvariant t env locals) (hi : NamesInjective env.name_keys)
    (hx : ExprReads t env locals e x) (hf : x.hasFvar = false)
    (hp : ParamsRead env.name_keys ps.val ks)
    (ha : List.Forall₂ (LevelReads env.name_keys t.u.levels) us.val vs)
    (h : term.Terms.instantiate_levels t e ps us = ok (result, t')) : StoreInvariant t' env locals := by
  obtain ⟨hw', he, hm, _⟩ := instantiate_levels_of_memo hi hw.terms hw.instances hx hf hp ha h
  exact ⟨hw', hw.scopes.mono he (instantiate_levels_scope_effect h),
    instantiate_levels_scope_effect (R := fun s s' => FreeNamesWF s → FreeNamesWF s') h hw.frees, hm⟩

/-- Application spines preserve every persistent store invariant. -/
theorem StoreInvariant.apps {t t' env locals f F args xs result}
    (hw : StoreInvariant t env locals) (hi : NamesInjective env.name_keys)
    (hf : ExprReads t env locals f F)
    (ha : List.Forall₂ (ExprReads t env locals) args.val xs)
    (h : term.Terms.apps t f args = ok (result, t')) : StoreInvariant t' env locals := by
  have he := (apps_spec hw.terms hf ha h).1
  exact ⟨apps_wf hi hw.terms hf ha h, hw.scopes.mono he (apps_effect (R := fun t t' => ScopeFrame t.scope t'.scope) h).holds,
    (apps_effect (R := fun t t' => FreeNamesWF t.scope → FreeNamesWF t'.scope) h).holds hw.frees,
    hw.instances.mono he (apps_effect (R := InstanceFrame) h).holds⟩

/-- Extending well-formed universe storage preserves all existing memo readings. -/
theorem StoreInvariant.levels {t env locals u'} (hw : StoreInvariant t env locals)
    (hu : Kernel.Proof.Levels.UniversesWF env.name_keys u')
    (he : ArenaExtends t.u.levels u'.levels) : StoreInvariant {t with u := u'} env locals := by
  have hg : ReadingExtends t {t with u := u'} env env := ⟨.refl _, he, .refl _⟩
  exact ⟨hw.terms.extend_universes hu he, hw.scopes.mono hg (.refl _), hw.frees,
    hw.instances.mono hg ⟨rfl, rfl, rfl⟩⟩

/-- Reservation preserves all logical store invariants. -/
theorem StoreInvariant.reserve {t t' env locals n} (hw : StoreInvariant t env locals)
    (h : term.Terms.reserve t n = ok t') : StoreInvariant t' env locals := by
  obtain ⟨hw', he⟩ := reserve_spec hw.terms h
  obtain ⟨hs, hi, hf⟩ := reserve_frames h
  exact ⟨hw', hw.scopes.mono he hs, hf hw.frees, hw.instances.mono he hi⟩

/-- Commit retains every logical store invariant. -/
theorem StoreInvariant.freeze {t t' env locals} (hw : StoreInvariant t env locals)
    (h : term.Terms.freeze t = ok t') : StoreInvariant t' env locals :=
  ⟨hw.terms.freeze h, hw.scopes.freeze h, hw.frees.terms_freeze h, hw.instances.freeze h⟩

/-- Fork keeps canonical representatives and initializes private operation caches. -/
theorem StoreInvariant.fork {t t' env locals} (hw : StoreInvariant t env locals)
    (h : term.Terms.fork t = ok t') : StoreInvariant t' env locals :=
  ⟨hw.terms.fork h, terms_fork_scope_caches h, hw.frees.terms_fork h, terms_fork_instance_cache h⟩

/-- Returning to a committed checkpoint preserves the prefix and resets caches before handle reuse. -/
theorem StoreInvariant.rewind {committed scratch result env locals nodes levels}
    (hw : StoreInvariant committed env locals) (hs : StoreInvariant scratch env locals)
    (hn : ArenaExtends committed.scope.nodes scratch.scope.nodes)
    (hm : ArenaExtends committed.scope.meta scratch.scope.meta)
    (hu : ArenaExtends committed.u.levels scratch.u.levels)
    (hc : term.Terms.checkpoint committed = ok (nodes, levels))
    (h : term.Terms.rewind scratch (nodes, levels) = ok result) : StoreInvariant result env locals :=
  ⟨hw.terms.rewind_to_committed hs.terms hn hm hu hc h, terms_rewind_scope_caches h,
    hs.frees.terms_rewind h, terms_rewind_instance_cache h⟩

/-- The public single-substitution adapter preserves the whole store invariant. -/
theorem StoreInvariant.subst_at {t t' env locals e x value v depth result}
    (hw : StoreInvariant t env locals) (hx : ExprReads t env locals e x)
    (hv : ExprReads t env locals value v)
    (h : term.Terms.subst_at t e value depth = ok (result, t')) : StoreInvariant t' env locals := by
  unfold term.Terms.subst_at term.scope_adapter.single scope_backend.Storage.single at h
  obtain ⟨⟨out, next⟩, hs, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact hw.subst hx hv hs

/-- Public abstraction creates its canonical local target and preserves all store invariants. -/
theorem StoreInvariant.abstract_free {t t' env locals e x var ty depth result}
    (hw : StoreInvariant t env locals) (hi : NamesInjective env.name_keys)
    (hl : locals var = some ty) (hx : ExprReads t env locals e x)
    (h : term.Terms.abstract_free t e var depth = ok (result, t')) : StoreInvariant t' env locals := by
  unfold term.Terms.abstract_free at h
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · cases Result.ok_injective h; exact hw
  · unfold term.scope_adapter.close at h
    obtain ⟨⟨target, next⟩, hn, h⟩ := bind_eq_ok h
    have hw' := hw.node hi (.free hl) hn
    obtain ⟨he, ht⟩ := node_spec (env := env) hw.terms.nodes (.free hl) hn
    obtain ⟨⟨out, final⟩, hclose, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact hw'.close (hx.mono he) ht hclose

/-- Public simultaneous substitution preserves the whole store invariant. -/
theorem StoreInvariant.subst_many {t env locals values xs e x result t'}
    (hw : StoreInvariant t env locals)
    (hr : ExprReads t env locals e x)
    (ha : List.Forall₂ (ExprReads t env locals) values.val xs)
    (h : term.Terms.subst_many t e values = ok (result, t')) :
    StoreInvariant t' env locals := by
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
      exact hw.subst_at hr hv h
  · obtain ⟨copied, hcopy, h⟩ := bind_eq_ok h
    obtain ⟨⟨out, next⟩, hmany, h⟩ := bind_eq_ok h
    obtain ⟨index, he, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact hw.many hr (by simpa only [handles_to_vec hcopy] using ha) hmany

end Kernel.Proof.Terms
