import Kernel.Funs
import Proof.Fixpoint

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

set_option maxHeartbeats 2000000

namespace Proof.Telescope

/-- A successful telescope traversal can only increase its starting binder count. -/
theorem sort_telescope_loop_count (nodes : verified_arena.Arena expr_ast.Node) :
    ∀ body count count' level,
      verified_structural.sort_telescope_loop nodes body count = ok (some (count', level)) →
      count.val ≤ count'.val := by
  partial_induct verified_structural.sort_telescope_loop
  intro rec ih body count count' level h
  simp only at h
  obtain ⟨i, _, h⟩ := bind_eq_ok h
  obtain ⟨len, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨i2, _, h⟩ := bind_eq_ok h
    obtain ⟨n, _, h⟩ := bind_eq_ok h
    cases n <;> simp only at h
    all_goals first
      | (obtain ⟨count1, hadd, hrec⟩ := bind_eq_ok h
         have hle := ih _ _ _ _ hrec
         have heq := UScalar.add_equiv count (1#usize)
         rw [hadd] at heq
         simp only [Result.match.ok] at heq
         scalar_tac)
      | (simp only [Result.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
         obtain ⟨rfl, rfl⟩ := h
         exact Nat.le_refl _)
      | (simp at h)
  · simp at h

end Proof.Telescope
