import Proof.Terms.Substitution

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- The simultaneous-substitution cache is paired with its unchanged argument vector. -/
structure BlockContextFrame (s s' : scope_backend.Storage) : Prop where
  cache : s'.block_cache = s.block_cache
  values : s'.values = s.values
  abstract : s'.abstract_cache = s.abstract_cache

theorem BlockContextFrame.refl (s) : BlockContextFrame s s := ⟨rfl, rfl, rfl⟩

theorem BlockContextFrame.trans {s s' s''} (h : BlockContextFrame s s')
    (h' : BlockContextFrame s' s'') : BlockContextFrame s s'' :=
  ⟨h'.cache.trans h.cache, h'.values.trans h.values, h'.abstract.trans h.abstract⟩

theorem ScopeFrame.blockContext {s s'} (h : ScopeFrame s s') : BlockContextFrame s s' :=
  ⟨h.block, h.values, h.abstract⟩

private theorem save_subst_block_context {s e value depth result s'}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst s e value depth result = ok s') :
    BlockContextFrame s s' := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨rfl, rfl, rfl⟩

private def blockChoiceStorage : Sum (scope_backend.Storage × scope_store.Shape)
    (Option U32 × scope_backend.Storage) → scope_backend.Storage
  | .inl p => p.1
  | .inr p => p.2

/-- Single substitution preserves the argument context and cached simultaneous substitutions. -/
theorem subst_block_context (value : U32) : ∀ s e depth out,
    verified_scope_engine.subst scope_backend.Storage.Insts.Leap_kernelScope_storeStore
      s e value depth = ok out → BlockContextFrame s out.2 := by
  partial_induct verified_scope_engine.subst
  intro rec ih s e depth out h
  dsimp only at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  simp only [lift, bind_ok] at h
  split at h
  · cases Result.ok_injective h; exact .refl _
  · obtain ⟨cached, _, h⟩ := bind_eq_ok h
    cases cached with
    | some _ => cases Result.ok_injective h; exact .refl _
    | none =>
      obtain ⟨shape, _, h⟩ := bind_eq_ok h
      obtain ⟨choice, hc, h⟩ := bind_eq_ok h
      have hf : BlockContextFrame s (blockChoiceStorage choice) := by
        cases shape with
        | Bound _ =>
          obtain ⟨⟨replace, index⟩, _, hc⟩ := bind_eq_ok hc
          cases replace with
          | false => cases Result.ok_injective hc; exact .refl _
          | true =>
            obtain ⟨⟨result, next⟩, hlift, hc⟩ := bind_eq_ok hc
            cases Result.ok_injective hc
            exact (shift_scope_frame depth s value 0#u32 (result, next) hlift).blockContext
        | Rigid _ => cases Result.ok_injective hc; exact .refl _
        | App a b =>
          obtain ⟨⟨ra, sa⟩, ha, hc⟩ := bind_eq_ok hc
          have hA := ih s a depth (ra, sa) ha
          cases ra with
          | none => cases Result.ok_injective hc; exact hA
          | some ia =>
            obtain ⟨⟨rb, sb⟩, hb, hc⟩ := bind_eq_ok hc
            have hB := ih sa b depth (rb, sb) hb
            cases rb <;> cases Result.ok_injective hc <;> exact hA.trans hB
        | Bind k a b =>
          simp only [lift, bind_ok] at hc
          cases hn : U32.checked_add depth 1#u32 with
          | none => rw [hn] at hc; cases Result.ok_injective hc; exact .refl _
          | some next =>
            rw [hn] at hc
            simp only [bind_ok] at hc
            obtain ⟨⟨ra, sa⟩, ha, hc⟩ := bind_eq_ok hc
            have hA := ih s a depth (ra, sa) ha
            cases ra with
            | none => cases Result.ok_injective hc; exact hA
            | some ia =>
              obtain ⟨⟨rb, sb⟩, hb, hc⟩ := bind_eq_ok hc
              have hB := ih sa b next (rb, sb) hb
              cases rb <;> cases Result.ok_injective hc <;> exact hA.trans hB
        | Let a v b =>
          simp only [lift, bind_ok] at hc
          cases hn : U32.checked_add depth 1#u32 with
          | none => rw [hn] at hc; cases Result.ok_injective hc; exact .refl _
          | some next =>
            rw [hn] at hc
            simp only [bind_ok] at hc
            obtain ⟨⟨ra, sa⟩, ha, hc⟩ := bind_eq_ok hc
            have hA := ih s a depth (ra, sa) ha
            cases ra with
            | none => cases Result.ok_injective hc; exact hA
            | some ia =>
              obtain ⟨⟨rv, sv⟩, hv, hc⟩ := bind_eq_ok hc
              have hV := ih sa v depth (rv, sv) hv
              cases rv with
              | none => cases Result.ok_injective hc; exact hA.trans hV
              | some iv =>
                obtain ⟨⟨rb, sb⟩, hb, hc⟩ := bind_eq_ok hc
                have hB := ih sv b next (rb, sb) hb
                cases rb <;> cases Result.ok_injective hc <;> exact (hA.trans hV).trans hB
        | Proj n i a =>
          obtain ⟨⟨ra, sa⟩, ha, hc⟩ := bind_eq_ok hc
          have hA := ih s a depth (ra, sa) ha
          cases ra <;> cases Result.ok_injective hc <;> exact hA
      cases choice with
      | inr p => cases p; cases Result.ok_injective h; exact hf
      | inl p =>
        obtain ⟨next, shape⟩ := p
        obtain ⟨⟨result, final⟩, hi, h⟩ := bind_eq_ok h
        have hf' := hf.trans (scope_intern_frame hi).blockContext
        cases result with
        | none => cases Result.ok_injective h; exact hf'
        | some index =>
          obtain ⟨saved, hs, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact hf'.trans (save_subst_block_context hs)

end Kernel.Proof.Terms
