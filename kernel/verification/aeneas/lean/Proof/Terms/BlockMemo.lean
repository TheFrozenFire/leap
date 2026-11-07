import Proof.Terms.SubstResult

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- A simultaneous-substitution cache is interpreted in its stored argument vector. -/
def BlockMemoWF (t : term.Terms) (env : env.Environment)
    (locals : U32 → Option ConLeche.Expr) (xs : List ConLeche.Expr) (memo : verified_cache.Cache) : Prop :=
  PackedMemoWF (fun key r => key.2.1 = 0#u32 ∧ ∃ x,
    ExprReads t env locals key.1 x ∧ ExprReads t env locals r (instantiateMany xs key.2.2.val x)) memo

theorem BlockMemoWF.mono {t t' env locals xs memo} (hw : BlockMemoWF t env locals xs memo)
    (he : ReadingExtends t t' env env) : BlockMemoWF t' env locals xs memo :=
  hw.imp fun _ _ ⟨hz, x, hx, hr⟩ => ⟨hz, x, hx.mono he, hr.mono he⟩

theorem BlockMemoWF.sound {t env locals xs memo e depth r x}
    (hw : BlockMemoWF t env locals xs memo) (hx : ExprReads t env locals e x)
    (h : verified_cache.Cache.get memo (e, 0#u32, depth) = ok (some r)) :
    ExprReads t env locals r (instantiateMany xs depth.val x) := by
  obtain ⟨_, x', hx', hr⟩ := hw.get h
  rw [hx.functional hx']
  exact hr

/-- Loose-variable bounds justify the simultaneous-substitution fast path. -/
theorem instantiateMany_closed {x : ConLeche.Expr} {depth : Nat}
    (h : x.bvarBound ≤ depth) (xs : List ConLeche.Expr) : instantiateMany xs depth x = x := by
  induction x generalizing depth <;> simp_all [ConLeche.Expr.bvarBound, instantiateMany]

theorem RigidExpr.instantiateMany {x : ConLeche.Expr} (h : RigidExpr x) (xs : List ConLeche.Expr) (depth : Nat) :
    instantiateMany xs depth x = x := by cases h <;> rfl

/-- The checked index classifier gives the reversed argument index or the remaining loose index. -/
theorem substitution_block_index_spec {i depth count replace index}
    (h : verified_scope.substitution_index i depth count = ok (replace, index)) :
    (replace = true ∧ depth.val ≤ i.val ∧ i.val - depth.val < count.val ∧
      index.val = count.val - 1 - (i.val - depth.val)) ∨
    (replace = false ∧ (i.val < depth.val ∨ count.val ≤ i.val - depth.val) ∧
      index.val = if i.val < depth.val then i.val else i.val - count.val) := by
  unfold verified_scope.substitution_index at h
  split at h
  · cases Result.ok_injective h
    right; refine ⟨rfl, Or.inl (by scalar_tac), ?_⟩
    rw [ite_eq_left (by scalar_tac)]
  · obtain ⟨relative, hr, h⟩ := bind_eq_ok h
    have hs := UScalar.sub_equiv i depth
    rw [hr] at hs
    simp only [Result.match.ok] at hs
    split at h
    · obtain ⟨before, hb, h⟩ := bind_eq_ok h
      obtain ⟨index', hi, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have hb' := UScalar.sub_equiv count 1#u32
      rw [hb] at hb'
      have hi' := UScalar.sub_equiv before relative
      rw [hi] at hi'
      simp only [Result.match.ok] at hb' hi'
      left; refine ⟨rfl, by scalar_tac, by scalar_tac, by scalar_tac⟩
    · obtain ⟨index', hi, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have hs' := UScalar.sub_equiv i count
      rw [hi] at hs'
      simp only [Result.match.ok] at hs'
      right; refine ⟨rfl, Or.inr (by scalar_tac), ?_⟩
      rw [ite_eq_right (by scalar_tac)]
      scalar_tac

/-- Saving a simultaneous-substitution result preserves its argument-indexed cache. -/
theorem save_block_spec {t env locals xs e depth r x s'}
    (hw : TermsWF t env locals) (hm : BlockMemoWF t env locals xs t.scope.block_cache)
    (hx : ExprReads t env locals e x)
    (hr : ExprReads t env locals r (instantiateMany xs depth.val x))
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block t.scope e depth r = ok s') :
    TermsWF {t with scope := s'} env locals ∧ ArenaExtends t.scope.nodes s'.nodes ∧
      BlockMemoWF {t with scope := s'} env locals xs s'.block_cache ∧
      ExprReads {t with scope := s'} env locals r (instantiateMany xs depth.val x) ∧ s'.values = t.scope.values := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block at h
  obtain ⟨memo, hi, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hin : BlockMemoWF t env locals xs memo := hm.insert ⟨rfl, x, hx, hr⟩ hi
  have he : ReadingExtends t {t with scope := {t.scope with block_cache := memo}} env env :=
    ⟨.refl _, .refl _, .refl _⟩
  exact ⟨hw.transport rfl rfl rfl, .refl _, hin.mono he, hr.mono he, rfl⟩

end Kernel.Proof.Terms
