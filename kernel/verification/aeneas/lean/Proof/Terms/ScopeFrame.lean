import Proof.Terms.Shift

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- Syntax construction preserves scope caches and their simultaneous-substitution arguments. -/
structure ScopeFrame (s s' : scope_backend.Storage) : Prop where
  subst : s'.subst_cache = s.subst_cache
  abstract : s'.abstract_cache = s.abstract_cache
  block : s'.block_cache = s.block_cache
  values : s'.values = s.values

theorem ScopeFrame.refl (s) : ScopeFrame s s := ⟨rfl, rfl, rfl, rfl⟩

theorem ScopeFrame.trans {s s' s''} (h : ScopeFrame s s') (h' : ScopeFrame s' s'') : ScopeFrame s s'' :=
  ⟨h'.subst.trans h.subst, h'.abstract.trans h.abstract,
    h'.block.trans h.block, h'.values.trans h.values⟩

/-- Interning syntax does not alter the semantic scope caches. -/
theorem storage_node_scope_frame {s node leaf hints out}
    (hfree : ∀ i, node ≠ expr_ast.Node.Free i)
    (h : scope_backend.Storage.node s node leaf hints = ok out) : ScopeFrame s out.2 := by
  unfold scope_backend.Storage.node at h
  split at h
  · next var heq =>
    exact (hfree heq rfl).elim
  · obtain ⟨length, hlen, h⟩ := bind_eq_ok h
    obtain ⟨fits, hfits, h⟩ := bind_eq_ok h
    cases fits with
    | false => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
    | true =>
      obtain ⟨hash, _, h⟩ := bind_eq_ok h
      obtain ⟨choice, hc, h⟩ := bind_eq_ok h
      cases choice with
      | inr pair =>
        cases Result.ok_injective h
        cases hints with
        | false => simp at hc
        | true =>
          obtain ⟨includeBase, _, hc⟩ := bind_eq_ok hc
          obtain ⟨cachedLocal, hl, hc⟩ := bind_eq_ok hc
          cases cachedLocal with
          | some id =>
            cases Result.ok_injective hc
            exact ⟨rfl, rfl, rfl, rfl⟩
          | none =>
            cases includeBase with
            | false => simp at hc
            | true =>
              obtain ⟨base, hb, hc⟩ := bind_eq_ok hc
              cases base with
              | none => simp at hc
              | some id =>
                cases Result.ok_injective hc
                exact ⟨rfl, rfl, rfl, rfl⟩
      | inl _ =>
        obtain ⟨converted, hconv, h⟩ := bind_eq_ok h
        obtain ⟨index, hi, h⟩ := bind_eq_ok h
        cases converted with
        | Err err =>
          simp only [core.result.Result.ok] at hi
          cases Result.ok_injective hi
          cases Result.ok_injective h
          exact ⟨rfl, rfl, rfl, rfl⟩
        | Ok id =>
          simp only [core.result.Result.ok] at hi
          cases Result.ok_injective hi
          obtain ⟨metadata, hm, h⟩ := bind_eq_ok h
          cases metadata with
          | none => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
          | some metadata =>
            obtain ⟨hint, _, h⟩ := bind_eq_ok h
            obtain ⟨nodes, hn, h⟩ := bind_eq_ok h
            obtain ⟨metas, hmetas, h⟩ := bind_eq_ok h
            cases hint with
            | none =>
              cases Result.ok_injective h
              exact ⟨rfl, rfl, rfl, rfl⟩
            | some hint =>
              obtain ⟨interner, _, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              exact ⟨rfl, rfl, rfl, rfl⟩

/-- Scope-shape interning retains the semantic scope caches. -/
theorem scope_intern_frame {s shape out}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape = ok out) :
    ScopeFrame s out.2 := by
  cases shape with
  | Rigid key =>
    unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern at h
    simp only [lift, bind_ok] at h
    obtain ⟨old, _, h⟩ := bind_eq_ok h
    cases old with
    | none => cases Result.ok_injective h; exact .refl _
    | some node =>
      obtain ⟨rigid, _, h⟩ := bind_eq_ok h
      cases rigid <;> cases Result.ok_injective h <;> exact .refl _
  | Bound _ | App _ _ | Proj _ _ _ | Let _ _ _ =>
    simp only [scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern,
      scope_backend.make_node, bind_ok] at h
    exact storage_node_scope_frame (by intro i; simp) h
  | Bind kind _ _ =>
    cases kind <;>
      simp only [scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern,
        scope_backend.make_node, bind_ok, Bool.false_eq_true, ↓reduceIte] at h
    all_goals exact storage_node_scope_frame (by intro i; simp) h

private def choiceStorage : Sum (scope_backend.Storage × scope_store.Shape)
    (Option U32 × scope_backend.Storage) → scope_backend.Storage
  | .inl p => p.1
  | .inr p => p.2

/-- Lifting leaves all scope-operation caches and their argument vector unchanged. -/
theorem shift_scope_frame (amount : U32) : ∀ s e cutoff out,
    verified_scope_engine.shift scope_backend.Storage.Insts.Leap_kernelScope_storeStore
      s e cutoff amount = ok out → ScopeFrame s out.2 := by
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
      have hf : ScopeFrame s (choiceStorage choice) := by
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
        have hf' := hf.trans (scope_intern_frame hi)
        cases result <;> cases Result.ok_injective h <;> exact hf'

end Kernel.Proof.Terms
