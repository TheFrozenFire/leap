import Proof.Terms.ScopeFrame

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- A relation closed under identity, composition, and scope-shape construction. -/
class EffectRules (R : scope_backend.Storage → scope_backend.Storage → Prop) : Prop where
  refl : ∀ s, R s s
  trans : ∀ {s s' s''}, R s s' → R s' s'' → R s s''
  intern : ∀ {s shape out}, scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape = ok out → R s out.2

/-- A compositional storage effect established by a generated traversal. -/
structure Effect (R : scope_backend.Storage → scope_backend.Storage → Prop)
    (s s' : scope_backend.Storage) : Prop where
  holds : R s s'

theorem Effect.refl {R} [EffectRules R] (s) : Effect R s s := ⟨EffectRules.refl s⟩
theorem Effect.trans {R} [EffectRules R] {s s' s''} (h : Effect R s s')
    (h' : Effect R s' s'') : Effect R s s'' := ⟨EffectRules.trans h.holds h'.holds⟩
theorem Effect.intern {R} [EffectRules R] {s shape out}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape = ok out) :
    Effect R s out.2 := ⟨EffectRules.intern h⟩

private def choiceStorage : Sum (scope_backend.Storage × scope_store.Shape)
    (Option U32 × scope_backend.Storage) → scope_backend.Storage
  | .inl p => p.1
  | .inr p => p.2

/-- Lifting composes only the storage effects of scope-shape construction. -/
theorem shift_effect {R} [EffectRules R] (amount : U32) : ∀ s e cutoff out,
    verified_scope_engine.shift scope_backend.Storage.Insts.Leap_kernelScope_storeStore
      s e cutoff amount = ok out → Effect R s out.2 := by
  partial_induct verified_scope_engine.shift
  intro rec ih s e cutoff out h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; exact .refl _
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    split at h
    · cases Result.ok_injective h; exact .refl _
    · obtain ⟨shape, _, h⟩ := bind_eq_ok h
      obtain ⟨choice, hc, h⟩ := bind_eq_ok h
      have hf : Effect R s (choiceStorage choice) := by
        cases shape with
        | Bound _ =>
          obtain ⟨shifted, _, hc⟩ := bind_eq_ok hc
          cases shifted <;> cases Result.ok_injective hc <;> exact .refl _
        | Rigid _ => cases Result.ok_injective hc; exact .refl _
        | App a b =>
          obtain ⟨⟨ra, sa⟩, ha, hc⟩ := bind_eq_ok hc
          have hA := ih s a cutoff (ra, sa) ha
          cases ra with
          | none => cases Result.ok_injective hc; exact hA
          | some ia =>
            obtain ⟨⟨rb, sb⟩, hb, hc⟩ := bind_eq_ok hc
            have hB := ih sa b cutoff (rb, sb) hb
            cases rb <;> cases Result.ok_injective hc <;> exact hA.trans hB
        | Bind k a b =>
          simp only [lift, bind_ok] at hc
          cases hn : U32.checked_add cutoff 1#u32 with
          | none => rw [hn] at hc; cases Result.ok_injective hc; exact .refl _
          | some next =>
            rw [hn] at hc
            simp only [bind_ok] at hc
            obtain ⟨⟨ra, sa⟩, ha, hc⟩ := bind_eq_ok hc
            have hA := ih s a cutoff (ra, sa) ha
            cases ra with
            | none => cases Result.ok_injective hc; exact hA
            | some ia =>
              obtain ⟨⟨rb, sb⟩, hb, hc⟩ := bind_eq_ok hc
              have hB := ih sa b next (rb, sb) hb
              cases rb <;> cases Result.ok_injective hc <;> exact hA.trans hB
        | Let a v b =>
          simp only [lift, bind_ok] at hc
          cases hn : U32.checked_add cutoff 1#u32 with
          | none => rw [hn] at hc; cases Result.ok_injective hc; exact .refl _
          | some next =>
            rw [hn] at hc
            simp only [bind_ok] at hc
            obtain ⟨⟨ra, sa⟩, ha, hc⟩ := bind_eq_ok hc
            have hA := ih s a cutoff (ra, sa) ha
            cases ra with
            | none => cases Result.ok_injective hc; exact hA
            | some ia =>
              obtain ⟨⟨rv, sv⟩, hv, hc⟩ := bind_eq_ok hc
              have hV := ih sa v cutoff (rv, sv) hv
              cases rv with
              | none => cases Result.ok_injective hc; exact hA.trans hV
              | some iv =>
                obtain ⟨⟨rb, sb⟩, hb, hc⟩ := bind_eq_ok hc
                have hB := ih sv b next (rb, sb) hb
                cases rb <;> cases Result.ok_injective hc <;> exact (hA.trans hV).trans hB
        | Proj n i a =>
          obtain ⟨⟨ra, sa⟩, ha, hc⟩ := bind_eq_ok hc
          have hA := ih s a cutoff (ra, sa) ha
          cases ra <;> cases Result.ok_injective hc <;> exact hA
      cases choice with
      | inr p => cases p; cases Result.ok_injective h; exact hf
      | inl p =>
        obtain ⟨next, shape⟩ := p
        obtain ⟨⟨result, final⟩, hi, h⟩ := bind_eq_ok h
        have hf' := hf.trans (Effect.intern hi)
        cases result <;> cases Result.ok_injective h <;> exact hf'

/-- Single substitution composes construction, lifting, and substitution-cache effects. -/
theorem subst_effect {R} [EffectRules R]
    (save : ∀ {s e value depth result s'},
      scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst s e value depth result = ok s' → Effect R s s')
    (value : U32) : ∀ s e depth out,
    verified_scope_engine.subst scope_backend.Storage.Insts.Leap_kernelScope_storeStore
      s e value depth = ok out → Effect R s out.2 := by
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
      have hf : Effect R s (choiceStorage choice) := by
        cases shape with
        | Bound _ =>
          obtain ⟨⟨replace, index⟩, _, hc⟩ := bind_eq_ok hc
          cases replace with
          | false => cases Result.ok_injective hc; exact .refl _
          | true =>
            obtain ⟨⟨result, next⟩, hlift, hc⟩ := bind_eq_ok hc
            cases Result.ok_injective hc
            exact (shift_effect depth s value 0#u32 (result, next) hlift)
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
        have hf' := hf.trans (Effect.intern hi)
        cases result with
        | none => cases Result.ok_injective h; exact hf'
        | some index =>
          obtain ⟨saved, hs, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact hf'.trans (save hs)

/-- Single substitution composes construction, lifting, and abstraction-cache effects. -/
theorem close_effect {R} [EffectRules R]
    (save : ∀ {s e target depth result s'},
      scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract s e target depth result = ok s' → Effect R s s')
    (target : U32) : ∀ s e depth out,
    verified_scope_engine.close_atom scope_backend.Storage.Insts.Leap_kernelScope_storeStore
      s e target depth = ok out → Effect R s out.2 := by
  partial_induct verified_scope_engine.close_atom
  intro rec ih s e depth out h
  dsimp only at h
  obtain ⟨mayContain, _, h⟩ := bind_eq_ok h
  cases mayContain with
  | false => cases Result.ok_injective h; exact .refl _
  | true =>
    obtain ⟨cached, _, h⟩ := bind_eq_ok h
    cases cached with
    | some _ => cases Result.ok_injective h; exact .refl _
    | none =>
      obtain ⟨shape, _, h⟩ := bind_eq_ok h
      obtain ⟨choice, hc, h⟩ := bind_eq_ok h
      have hf : Effect R s (choiceStorage choice) := by
        cases shape with
        | Bound _ => cases Result.ok_injective hc; exact .refl _
        | Rigid key =>
          simp only at hc
          split at hc <;> cases Result.ok_injective hc <;> exact .refl _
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
        have hf' := hf.trans (Effect.intern hi)
        cases result with
        | none => cases Result.ok_injective h; exact hf'
        | some index =>
          obtain ⟨saved, hs, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact hf'.trans (save hs)

/-- Single substitution composes construction, lifting, and block-cache effects. -/
theorem block_effect {R} [EffectRules R]
    (save : ∀ {s e depth result s'},
      scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block s e depth result = ok s' → Effect R s s')
     : ∀ s e depth out,
    verified_scope_engine.block scope_backend.Storage.Insts.Leap_kernelScope_storeStore
      s e depth = ok out → Effect R s out.2 := by
  partial_induct verified_scope_engine.block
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
      have hf : Effect R s (choiceStorage choice) := by
        cases shape with
        | Bound _ =>
          obtain ⟨count, _, hc⟩ := bind_eq_ok hc
          split at hc
          · cases Result.ok_injective hc; exact .refl _
          · obtain ⟨⟨replace, index⟩, _, hc⟩ := bind_eq_ok hc
            cases replace with
            | false => cases Result.ok_injective hc; exact .refl _
            | true =>
              obtain ⟨value, _, hc⟩ := bind_eq_ok hc
              obtain ⟨⟨result, next⟩, hlift, hc⟩ := bind_eq_ok hc
              cases Result.ok_injective hc
              exact shift_effect depth s value 0#u32 (result, next) hlift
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
        have hf' := hf.trans (Effect.intern hi)
        cases result with
        | none => cases Result.ok_injective h; exact hf'
        | some index =>
          obtain ⟨saved, hs, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact hf'.trans (save hs)

end Kernel.Proof.Terms
