import Proof.Terms.EngineEffects
import Proof.Terms.SubstFrame

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- The persistent cache updated by a scope traversal. -/
inductive CacheKind where
  | subst | abstract | block

/-- The other two caches and the argument vector remain unchanged during a traversal. -/
def otherCaches (kind : CacheKind) (s : scope_backend.Storage) :
    verified_cache.Cache × verified_cache.Cache × alloc.vec.Vec U32 :=
  match kind with
  | .subst => (s.abstract_cache, s.block_cache, s.values)
  | .abstract => (s.subst_cache, s.block_cache, s.values)
  | .block => (s.subst_cache, s.abstract_cache, s.values)

/-- Construction leaves every persistent cache and the argument vector unchanged. -/
instance otherCacheEffects (kind : CacheKind) :
    EffectRules (fun s s' => otherCaches kind s' = otherCaches kind s) where
  refl := fun _ => rfl
  trans := fun h h' => h'.trans h
  intern := fun h => by
    have hf := scope_intern_frame h
    cases kind <;> simp [otherCaches, hf.subst, hf.abstract, hf.block, hf.values]

private theorem save_abstract_others {s e target depth result s'}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract s e target depth result = ok s') :
    Effect (fun s s' => otherCaches .abstract s' = otherCaches .abstract s) s s' := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl⟩

private theorem save_block_others {s e depth result s'}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block s e depth result = ok s') :
    Effect (fun s s' => otherCaches .block s' = otherCaches .block s) s s' := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl⟩

/-- Single-local abstraction retains substitution caches and the block argument context. -/
theorem close_other_caches {s e target depth out}
    (h : verified_scope_engine.close_atom scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e target depth = ok out) :
    out.2.subst_cache = s.subst_cache ∧ out.2.block_cache = s.block_cache ∧ out.2.values = s.values := by
  have hf := (close_effect save_abstract_others target s e depth out h).holds
  simpa only [otherCaches, Prod.mk.injEq] using hf

/-- Simultaneous substitution retains single-substitution and abstraction caches. -/
theorem block_other_caches {s e depth out}
    (h : verified_scope_engine.block scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e depth = ok out) :
    out.2.subst_cache = s.subst_cache ∧ out.2.abstract_cache = s.abstract_cache ∧ out.2.values = s.values := by
  have hf := (block_effect save_block_others s e depth out h).holds
  simpa only [otherCaches, Prod.mk.injEq] using hf

end Kernel.Proof.Terms
