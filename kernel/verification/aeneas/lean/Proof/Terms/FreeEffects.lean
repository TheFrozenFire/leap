import Proof.Terms.EngineEffects
import Proof.Terms.FreeCanonical

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- Scope-shape construction preserves canonical free locals. -/
theorem FreeNamesWF.scope_intern {s shape out} (hw : FreeNamesWF s)
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape = ok out) :
    FreeNamesWF out.2 := by
  cases shape with
  | Rigid key =>
    unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern at h
    simp only [lift, bind_ok] at h
    obtain ⟨old, _, h⟩ := bind_eq_ok h
    cases old with
    | none => cases Result.ok_injective h; exact ⟨hw.storage, hw.complete⟩
    | some node =>
      obtain ⟨rigid, _, h⟩ := bind_eq_ok h
      cases rigid <;> cases Result.ok_injective h <;> exact ⟨hw.storage, hw.complete⟩
  | Bound _ | App _ _ | Proj _ _ _ | Let _ _ _ =>
    simp only [scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern,
      scope_backend.make_node, bind_ok] at h
    exact hw.storage_node h
  | Bind kind _ _ =>
    cases kind <;>
      simp only [scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern,
        scope_backend.make_node, bind_ok, Bool.false_eq_true, ↓reduceIte] at h
    all_goals exact hw.storage_node h

instance freeNamesEffects : EffectRules (fun s s' => FreeNamesWF s → FreeNamesWF s') where
  refl := fun _ hw => hw
  trans := fun h h' hw => h' (h hw)
  intern := fun h hw => hw.scope_intern h

private theorem save_subst_free_names {s e value depth result s'}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst s e value depth result = ok s') :
    Effect (fun s s' => FreeNamesWF s → FreeNamesWF s') s s' := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨fun hw => ⟨hw.storage, hw.complete⟩⟩
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨fun hw => ⟨hw.storage, hw.complete⟩⟩

private theorem save_abstract_free_names {s e target depth result s'}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract s e target depth result = ok s') :
    Effect (fun s s' => FreeNamesWF s → FreeNamesWF s') s s' := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨fun hw => ⟨hw.storage, hw.complete⟩⟩

private theorem save_block_free_names {s e depth result s'}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block s e depth result = ok s') :
    Effect (fun s s' => FreeNamesWF s → FreeNamesWF s') s s' := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨fun hw => ⟨hw.storage, hw.complete⟩⟩

/-- Lifting preserves the complete free-local table. -/
theorem FreeNamesWF.shift {s e depth amount out} (hw : FreeNamesWF s)
    (h : verified_scope_engine.shift scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e depth amount = ok out) :
    FreeNamesWF out.2 :=
  (shift_effect (R := fun s s' => FreeNamesWF s → FreeNamesWF s') amount s e depth out h).holds hw

/-- Single substitution preserves canonical abstraction targets. -/
theorem FreeNamesWF.subst {s e value depth out} (hw : FreeNamesWF s)
    (h : verified_scope_engine.subst scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e value depth = ok out) :
    FreeNamesWF out.2 :=
  (subst_effect save_subst_free_names value s e depth out h).holds hw

/-- Simultaneous substitution preserves canonical abstraction targets. -/
theorem FreeNamesWF.block {s e depth out} (hw : FreeNamesWF s)
    (h : verified_scope_engine.block scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e depth = ok out) :
    FreeNamesWF out.2 :=
  (block_effect save_block_free_names s e depth out h).holds hw

/-- Abstraction preserves canonical targets for subsequent abstraction calls. -/
theorem FreeNamesWF.close {s e target depth out} (hw : FreeNamesWF s)
    (h : verified_scope_engine.close_atom scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e target depth = ok out) :
    FreeNamesWF out.2 :=
  (close_effect save_abstract_free_names target s e depth out h).holds hw

/-- Replacing simultaneous arguments does not alter free-local representatives. -/
theorem FreeNamesWF.set_arguments {s values s'} (hw : FreeNamesWF s)
    (h : scope_backend.Storage.set_arguments s values = ok s') : FreeNamesWF s' := by
  unfold scope_backend.Storage.set_arguments at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨same, _, h⟩ := bind_eq_ok h
  cases same with
  | true => cases Result.ok_injective h; exact ⟨hw.storage, hw.complete⟩
  | false =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨hw.storage, hw.complete⟩

/-- All simultaneous-substitution fast paths preserve canonical free locals. -/
theorem FreeNamesWF.many {s values e out} (hw : FreeNamesWF s)
    (h : scope_backend.Storage.many s e values = ok out) : FreeNamesWF out.2 := by
  unfold scope_backend.Storage.many at h
  obtain ⟨empty, _, h⟩ := bind_eq_ok h
  cases empty with
  | true => cases Result.ok_injective h; exact ⟨hw.storage, hw.complete⟩
  | false =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    split at h
    · cases Result.ok_injective h; exact ⟨hw.storage, hw.complete⟩
    · split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        exact hw.subst h
      · obtain ⟨next, hs, h⟩ := bind_eq_ok h
        exact (hw.set_arguments hs).block h

end Kernel.Proof.Terms
