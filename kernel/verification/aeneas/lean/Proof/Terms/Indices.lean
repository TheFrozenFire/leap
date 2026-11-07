import Proof.Terms.ExprOps
import Proof.Fixpoint

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

theorem variable_bound_spec {index result}
    (h : verified_scope.variable_bound index = ok result) : result.val = index.val + 1 := by
  unfold verified_scope.variable_bound at h
  simp only [lift, bind_ok] at h
  have hs := UScalar.add_equiv (UScalar.cast .U64 index) 1#u64
  rw [h] at hs
  simpa using hs.2.1

theorem scope_join_spec {a b result}
    (h : verified_scope.scope_join a b = ok result) : result.val = max a.val b.val := by
  unfold verified_scope.scope_join at h
  split at h <;> cases Result.ok_injective h <;> scalar_tac

theorem max_free_spec {a b result}
    (h : verified_metadata.max_free a b = ok result) : result.val = max a.val b.val := by
  unfold verified_metadata.max_free at h
  split at h <;> cases Result.ok_injective h <;> scalar_tac

theorem binder_bound_spec {domain body result}
    (h : verified_scope.binder_bound domain body = ok result) :
    result.val = max domain.val (body.val - 1) := by
  unfold verified_scope.binder_bound at h
  split at h
  · next hz => subst body; simpa using scope_join_spec h
  · obtain ⟨outer, hs, h⟩ := bind_eq_ok h
    have he := UScalar.sub_equiv body 1#u64
    rw [hs] at he
    have hr := scope_join_spec h
    simp only [Result.match.ok] at he
    have ho : outer.val = body.val - 1 := by scalar_tac
    simpa [ho] using hr

theorem let_bound_spec {domain value body result}
    (h : verified_scope.let_bound domain value body = ok result) :
    result.val = max (max domain.val value.val) (body.val - 1) := by
  unfold verified_scope.let_bound at h
  obtain ⟨outer, ho, h⟩ := bind_eq_ok h
  rw [scope_join_spec h, binder_bound_spec ho, Nat.max_assoc]

/-- The replacement cursor selects from an oldest-to-newest argument vector. -/
theorem substitution_index_spec {index depth count result}
    (h : verified_scope.substitution_index index depth count = ok result) :
    (result.1 = true ↔ depth.val ≤ index.val ∧ index.val - depth.val < count.val) ∧
      result.2.val = if index.val < depth.val then index.val
        else if index.val - depth.val < count.val then count.val - 1 - (index.val - depth.val)
        else index.val - count.val := by
  unfold verified_scope.substitution_index at h
  split at h
  · cases Result.ok_injective h
    constructor <;> scalar_tac
  · obtain ⟨relative, hr, h⟩ := bind_eq_ok h
    have hs := UScalar.sub_equiv index depth
    rw [hr] at hs
    simp only [Result.match.ok] at hs
    split at h
    · obtain ⟨last, hl, h⟩ := bind_eq_ok h
      obtain ⟨selected, hi, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have hlast := UScalar.sub_equiv count 1#u32
      have hindex := UScalar.sub_equiv last relative
      rw [hl] at hlast
      rw [hi] at hindex
      simp only [Result.match.ok] at hlast hindex
      constructor
      · scalar_tac
      · split <;> (try split) <;> scalar_tac
    · obtain ⟨kept, hk, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have hkeep := UScalar.sub_equiv index count
      rw [hk] at hkeep
      simp only [Result.match.ok] at hkeep
      constructor
      · scalar_tac
      · split <;> (try split) <;> scalar_tac

end Kernel.Proof.Terms
