import Proof.Terms.HintPreservation

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- A store property preserved by constructors and updates that retain node contents and hint routing. -/
class RequestInvariant (P : scope_backend.Storage → Prop) : Prop where
  node : ∀ {s node leaf hints out}, P s → scope_backend.Storage.node s node leaf hints = ok out → P out.2
  frame : ∀ {s s'}, P s → HintFrame s s' → s'.nodes = s.nodes → P s'

instance canonicalRequestInvariant (node index) :
    RequestInvariant (fun s => CanonicalRepresentative s node index) where
  node := fun hc h => hc.storage_node h
  frame := fun hc hf nodes => hc.hint_frame hf (by simpa only [nodes] using hc.storage)

/-- Constructor requests and exact arena frames preserve physical syntax validity. -/
instance arenaRequestInvariant : RequestInvariant (fun s => ArenaWF s.nodes) where
  node := fun hw h => storage_node_arena_wf hw h
  frame := fun hw _ nodes => by simpa only [nodes] using hw

variable {P : scope_backend.Storage → Prop} [RequestInvariant P]

/-- Scope-shape requests preserve every constructor invariant. -/
theorem request_intern {s shape out} (hw : P s)
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape = ok out) : P out.2 := by
  cases shape with
  | Rigid key =>
    unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern at h
    simp only [lift, bind_ok] at h
    obtain ⟨old, _, h⟩ := bind_eq_ok h
    cases old with
    | none => cases Result.ok_injective h; exact hw
    | some node =>
      obtain ⟨rigid, _, h⟩ := bind_eq_ok h
      cases rigid <;> cases Result.ok_injective h <;> exact hw
  | Bound _ | App _ _ | Proj _ _ _ | Let _ _ _ =>
    simp only [scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern,
      scope_backend.make_node, bind_ok] at h
    exact RequestInvariant.node hw h
  | Bind kind _ _ =>
    cases kind <;>
      simp only [scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern,
        scope_backend.make_node, bind_ok, Bool.false_eq_true, ↓reduceIte] at h
    all_goals exact RequestInvariant.node hw h

instance requestEffects : EffectRules (fun s s' => P s → P s') where
  refl := fun _ hw => hw
  trans := fun h h' hw => h' (h hw)
  intern := fun h hw => request_intern hw h

private theorem save_subst_request {s e value depth result s'}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst s e value depth result = ok s') :
    Effect (fun s s' => P s → P s') s s' := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨fun hw => RequestInvariant.frame hw ⟨.refl _, rfl, rfl⟩ rfl⟩
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨fun hw => RequestInvariant.frame hw ⟨.refl _, rfl, rfl⟩ rfl⟩

private theorem save_abstract_request {s e target depth result s'}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract s e target depth result = ok s') :
    Effect (fun s s' => P s → P s') s s' := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨fun hw => RequestInvariant.frame hw ⟨.refl _, rfl, rfl⟩ rfl⟩

private theorem save_block_request {s e depth result s'}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block s e depth result = ok s') :
    Effect (fun s s' => P s → P s') s s' := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨fun hw => RequestInvariant.frame hw ⟨.refl _, rfl, rfl⟩ rfl⟩

/-- Lifting preserves constructor invariants. -/
theorem request_shift {s e depth amount out} (hw : P s)
    (h : verified_scope_engine.shift scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e depth amount = ok out) :
    P out.2 :=
  (shift_effect (R := fun s s' => P s → P s') amount s e depth out h).holds hw

/-- Single substitution preserves constructor invariants. -/
theorem request_subst {s e value depth out} (hw : P s)
    (h : verified_scope_engine.subst scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e value depth = ok out) :
    P out.2 :=
  (subst_effect save_subst_request value s e depth out h).holds hw

/-- Simultaneous substitution preserves constructor invariants. -/
theorem request_block {s e depth out} (hw : P s)
    (h : verified_scope_engine.block scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e depth = ok out) :
    P out.2 :=
  (block_effect save_block_request s e depth out h).holds hw

/-- Abstraction preserves constructor invariants. -/
theorem request_close {s e target depth out} (hw : P s)
    (h : verified_scope_engine.close_atom scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e target depth = ok out) :
    P out.2 :=
  (close_effect save_abstract_request target s e depth out h).holds hw

/-- Replacing simultaneous arguments preserves constructor invariants. -/
theorem request_set_arguments {s values s'} (hw : P s)
    (h : scope_backend.Storage.set_arguments s values = ok s') : P s' := by
  unfold scope_backend.Storage.set_arguments at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨same, _, h⟩ := bind_eq_ok h
  cases same with
  | true => cases Result.ok_injective h; exact hw
  | false =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact RequestInvariant.frame hw ⟨.refl _, rfl, rfl⟩ rfl

/-- All simultaneous-substitution fast paths preserve constructor invariants. -/
theorem request_many {s values e out} (hw : P s)
    (h : scope_backend.Storage.many s e values = ok out) : P out.2 := by
  unfold scope_backend.Storage.many at h
  obtain ⟨empty, _, h⟩ := bind_eq_ok h
  cases empty with
  | true => cases Result.ok_injective h; exact hw
  | false =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    split at h
    · cases Result.ok_injective h; exact hw
    · split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        exact request_subst hw h
      · obtain ⟨next, hs, h⟩ := bind_eq_ok h
        exact request_block (request_set_arguments hw hs) h


/-- Public node construction preserves every constructor invariant. -/
theorem request_node {t t' node index} (hw : P t.scope)
    (h : term.Terms.node t node = ok (index, t')) : P t'.scope := by
  unfold term.Terms.node scope_backend.Storage.construct at h
  obtain ⟨out, hc, h⟩ := bind_eq_ok h
  obtain ⟨leaf, _, hc⟩ := bind_eq_ok hc
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact RequestInvariant.node hw hc

/-- Public import construction preserves every constructor invariant. -/
theorem request_import_node {t t' node index} (hw : P t.scope)
    (h : term.Terms.import_node t node = ok (index, t')) : P t'.scope := by
  unfold term.Terms.import_node scope_backend.Storage.import at h
  obtain ⟨out, hc, h⟩ := bind_eq_ok h
  obtain ⟨leaf, _, hc⟩ := bind_eq_ok hc
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  cases node <;> exact RequestInvariant.node hw hc

instance requestTermEffects : TermEffectRules (fun t t' => P t.scope → P t'.scope) where
  refl := fun _ hw => hw
  trans := fun h h' hw => h' (h hw)
  node := fun h hw => request_node hw h
  level := fun h => by
    unfold term.Terms.subst_level at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact fun hw => hw

/-- Construction invariants survive the public substitution adapter. -/
theorem request_subst_at {t t' e value depth index} (hw : P t.scope)
    (h : term.Terms.subst_at t e value depth = ok (index, t')) : P t'.scope := by
  unfold term.Terms.subst_at term.scope_adapter.single scope_backend.Storage.single at h
  obtain ⟨⟨_, _⟩, hs, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact request_subst hw hs

/-- Public simultaneous substitution preserves constructor invariants in every fast path. -/
theorem request_subst_many {t t' e values index} (hw : P t.scope)
    (h : term.Terms.subst_many t e values = ok (index, t')) : P t'.scope := by
  unfold term.Terms.subst_many term.scope_adapter.many at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact request_subst_at hw h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, _⟩, hs, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact request_many hw hs

/-- Public local abstraction preserves constructor invariants through target creation and recursive closure. -/
theorem request_abstract_free {t t' e var depth index} (hw : P t.scope)
    (h : term.Terms.abstract_free t e var depth = ok (index, t')) : P t'.scope := by
  unfold term.Terms.abstract_free at h
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · cases Result.ok_injective h; exact hw
  · unfold term.scope_adapter.close at h
    obtain ⟨⟨_, _⟩, hn, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, _⟩, hs, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact request_close (request_node hw hn) hs

/-- Canonical sharing is a compositional scope effect. -/
instance canonicalScopeEffects (node index) : EffectRules
    (fun s s' => CanonicalRepresentative s node index → CanonicalRepresentative s' node index) :=
  requestEffects (P := fun s => CanonicalRepresentative s node index)

/-- Canonical sharing is a compositional term-construction effect. -/
instance canonicalTermEffects (node index) : TermEffectRules
    (fun t t' => CanonicalRepresentative t.scope node index → CanonicalRepresentative t'.scope node index) :=
  requestTermEffects (P := fun s => CanonicalRepresentative s node index)

/-- Physical syntax validity is a compositional scope effect. -/
instance arenaScopeEffects : EffectRules
    (fun s s' => ArenaWF s.nodes → ArenaWF s'.nodes) :=
  requestEffects (P := fun s => ArenaWF s.nodes)

/-- Physical syntax validity is a compositional term-construction effect. -/
instance arenaTermEffects : TermEffectRules
    (fun t t' => ArenaWF t.scope.nodes → ArenaWF t'.scope.nodes) :=
  requestTermEffects (P := fun s => ArenaWF s.nodes)

end Kernel.Proof.Terms
