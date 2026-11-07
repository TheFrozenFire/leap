import Proof.Terms.PublicConstruction

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- A validated local hint causes hash-consing to return that exact existing handle without changing storage. Imported compound nodes disable this lookup. -/
theorem node_reuses_local_hint {s node leaf length hash index}
    (hfree : ∀ var, node ≠ expr_ast.Node.Free var)
    (hl : verified_arena.Arena.len s.nodes = ok length)
    (he : verified_node_eq.children_before node length = ok true)
    (hh : verified_node_eq.fingerprint node = ok hash)
    (hf : scope_backend.Storage.find_hinted s hash false node leaf = ok (some index)) :
    scope_backend.Storage.node s node leaf true = ok (some index, s) := by
  cases node <;> try exact (hfree _ rfl).elim
  all_goals
    unfold scope_backend.Storage.node
    rw [hl]
    simp only [bind_ok, he, ↓reduceIte, hh]
    by_cases hz : s.base_len = 0#usize
    · simp only [hz, ↓reduceIte, bind_ok, hf]
    · simp only [hz, ↓reduceIte, children_before_spec, bind_ok, hf]

/-- A validated committed hint supplies the same handle when the request fits wholly in the immutable prefix. -/
theorem node_reuses_base_hint {s node leaf length hash index}
    (hfree : ∀ var, node ≠ expr_ast.Node.Free var)
    (hl : verified_arena.Arena.len s.nodes = ok length)
    (he : verified_node_eq.children_before node length = ok true)
    (hb : verified_node_eq.children_before node s.base_len = ok true)
    (hh : verified_node_eq.fingerprint node = ok hash)
    (hlocal : scope_backend.Storage.find_hinted s hash false node leaf = ok none)
    (hbase : scope_backend.Storage.find_hinted s hash true node leaf = ok (some index)) :
    scope_backend.Storage.node s node leaf true = ok (some index, s) := by
  cases node <;> try exact (hfree _ rfl).elim
  all_goals
    unfold scope_backend.Storage.node
    rw [hl]
    simp only [bind_ok, he, ↓reduceIte, hh]
    by_cases hz : s.base_len = 0#usize
    · simp only [hz, ↓reduceIte, bind_ok, hlocal, hbase]
    · simp only [hz, ↓reduceIte, hb, bind_ok, hlocal, hbase]

end Kernel.Proof.Terms
