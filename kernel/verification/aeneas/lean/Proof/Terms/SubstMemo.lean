import Proof.Terms.PackedMemo
import Proof.Terms.ScopeFrame

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- The persistent single-substitution memo records both the source and inserted-value readings. -/
def SubstMemoWF (t : term.Terms) (env : env.Environment)
    (locals : U32 → Option ConLeche.Expr) (memo : verified_cache.Cache) : Prop :=
  PackedMemoWF (fun key r => ∃ x v,
    ExprReads t env locals key.1 x ∧ ExprReads t env locals key.2.1 v ∧
    ExprReads t env locals r (x.instantiate1Lift v key.2.2.val)) memo

theorem SubstMemoWF.mono {t t' env locals memo} (hw : SubstMemoWF t env locals memo)
    (he : ReadingExtends t t' env env) : SubstMemoWF t' env locals memo :=
  hw.imp fun _ _ ⟨x, v, hx, hv, hr⟩ => ⟨x, v, hx.mono he, hv.mono he, hr.mono he⟩

theorem SubstMemoWF.sound {t env locals memo e value depth r x v}
    (hw : SubstMemoWF t env locals memo) (hx : ExprReads t env locals e x)
    (hv : ExprReads t env locals value v)
    (h : verified_cache.Cache.get memo (e, value, depth) = ok (some r)) :
    ExprReads t env locals r (x.instantiate1Lift v depth.val) := by
  obtain ⟨x', v', hx', hv', hr⟩ := hw.get h
  rw [hx.functional hx', hv.functional hv']
  exact hr

/-- Loose-variable metadata justifies the substitution fast path. -/
theorem instantiate1Lift_closed {x : ConLeche.Expr} {depth : Nat}
    (h : x.bvarBound ≤ depth) (v : ConLeche.Expr) : x.instantiate1Lift v depth = x :=
  ConLeche.Expr.instantiate1Lift_of_bvarBound_le x v depth h

theorem RigidExpr.instantiate {x : ConLeche.Expr} (h : RigidExpr x) (v : ConLeche.Expr) (depth : Nat) :
    x.instantiate1Lift v depth = x := by cases h <;> rfl

/-- The single-variable index classifier selects the traversal depth and decrements later indices. -/
theorem substitution_one_spec {i depth replace index}
    (h : verified_scope.substitution_index i depth 1#u32 = ok (replace, index)) :
    (replace = true ∧ i.val = depth.val) ∨
    (replace = false ∧ i.val ≠ depth.val ∧ index.val = if i.val < depth.val then i.val else i.val - 1) := by
  unfold verified_scope.substitution_index at h
  split at h
  · cases Result.ok_injective h
    right; refine ⟨rfl, by scalar_tac, ?_⟩
    rw [ite_eq_left (by scalar_tac)]
  · obtain ⟨relative, hr, h⟩ := bind_eq_ok h
    have hs := UScalar.sub_equiv i depth
    rw [hr] at hs
    simp only [Result.match.ok] at hs
    split at h
    · obtain ⟨count, hc, h⟩ := bind_eq_ok h
      obtain ⟨index', hi, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      left; exact ⟨rfl, by scalar_tac⟩
    · obtain ⟨index', hi, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have hs' := UScalar.sub_equiv i 1#u32
      rw [hi] at hs'
      simp only [Result.match.ok] at hs'
      right; refine ⟨rfl, by scalar_tac, ?_⟩
      rw [ite_eq_right (by scalar_tac)]
      scalar_tac

/-- Saving a substitution result preserves the memo, including the bounded-cache clearing branch. -/
theorem save_subst_spec {t env locals e value depth r x v s'}
    (hw : TermsWF t env locals) (hm : SubstMemoWF t env locals t.scope.subst_cache)
    (hx : ExprReads t env locals e x) (hv : ExprReads t env locals value v)
    (hr : ExprReads t env locals r (x.instantiate1Lift v depth.val))
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst t.scope e value depth r = ok s') :
    TermsWF {t with scope := s'} env locals ∧ ArenaExtends t.scope.nodes s'.nodes ∧
      SubstMemoWF {t with scope := s'} env locals s'.subst_cache ∧
      ExprReads {t with scope := s'} env locals r (x.instantiate1Lift v depth.val) := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst at h
  obtain ⟨length, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨empty, hc, h⟩ := bind_eq_ok h
    obtain ⟨memo, hi, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hm' : SubstMemoWF t env locals empty := packed_memo_clear hc
    have hin : SubstMemoWF t env locals memo := hm'.insert ⟨x, v, hx, hv, hr⟩ hi
    have he : ReadingExtends t {t with scope := {t.scope with subst_cache := memo}} env env :=
      ⟨.refl _, .refl _, .refl _⟩
    exact ⟨hw.transport rfl rfl rfl, .refl _, hin.mono he, hr.mono he⟩
  · obtain ⟨memo, hi, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hin : SubstMemoWF t env locals memo := hm.insert ⟨x, v, hx, hv, hr⟩ hi
    have he : ReadingExtends t {t with scope := {t.scope with subst_cache := memo}} env env :=
      ⟨.refl _, .refl _, .refl _⟩
    exact ⟨hw.transport rfl rfl rfl, .refl _, hin.mono he, hr.mono he⟩

end Kernel.Proof.Terms
