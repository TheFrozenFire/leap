import Proof.Terms.UniverseArgs
import Proof.Terms.SmallArgs

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- The universe-argument copy loop appends the remaining handles in order. -/
theorem universe_args_copy_loop (values : Slice U32) :
    ∀ copied i out, expr_ast.universe_args.UniverseArgs.from_slice_loop values copied i = ok out →
      out.val = copied.val ++ values.val.drop i.val := by
  partial_induct expr_ast.universe_args.UniverseArgs.from_slice_loop
  intro rec ih copied i out call
  dsimp only at call
  split at call
  · next hlt =>
    obtain ⟨value, indexed, call⟩ := bind_eq_ok call
    obtain ⟨copied', pushed, call⟩ := bind_eq_ok call
    obtain ⟨next, added, call⟩ := bind_eq_ok call
    have entry : values.val[i.val]? = some value := by
      unfold Slice.index_usize at indexed
      split at indexed <;> simp_all
    have sum := UScalar.add_equiv i 1#usize
    rw [added] at sum
    rw [ih copied' next out call, Levels.vec_push_val pushed, sum.2.1]
    rw [List.drop_eq_getElem_cons (List.getElem_of_getElem? entry).choose]
    simp only [List.getElem?_eq_some_iff] at entry
    simp [entry.2, List.append_assoc]
  · next hge =>
    cases Result.ok_injective call
    have endBound : values.val.length ≤ i.val := by simpa [Slice.len] using Nat.le_of_not_gt hge
    simp [List.drop_eq_nil_iff.mpr endBound]

/-- Constructing universe arguments from a slice preserves the exact handle sequence. -/
theorem universe_args_from_slice {values args}
    (call : expr_ast.universe_args.UniverseArgs.from_slice values = ok args) :
    universeIds args = values.val := by
  unfold expr_ast.universe_args.UniverseArgs.from_slice at call
  obtain ⟨copied, copiedFrom, call⟩ := bind_eq_ok call
  rw [universe_args_new call, universe_args_copy_loop values _ _ _ copiedFrom]
  rfl

end Kernel.Proof.Terms
