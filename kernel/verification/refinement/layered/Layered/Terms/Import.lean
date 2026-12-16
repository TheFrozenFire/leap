import Layered.Terms.Abstract
import Layered.Terms.Builders

/-!
# Importing Export Nodes (`term.rs`: `import_node_with_hints`)

The NDJSON reader builds expression nodes with `Terms::import_node_with_hints`, which is
`Storage::import`: `Storage::node` on a node whose universe levels lie in the level arena, sharing
leaves through the hint table when asked to. It keeps the store invariant and returns a handle
decoding to the node's raw term.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms

namespace Layered.Terms

/-- `Terms::import_node_with_hints` (`term.rs:202-206`) is `Storage::node` on a node whose levels lie in
the arena, with some sharing flag. -/
theorem import_node_core {t t' : term.Terms} {n : expr_ast.Node} {i : U32} {useHints : Bool}
    (hw : ArenaWF t.u.levels)
    (h : term.Terms.import_node_with_hints t n useHints = ok (i, t')) :
    t' = { t with scope := t'.scope } ∧ ∃ leaf uh,
      NodeLevelsOK (fun l => l.val < arenaLen t.u.levels) n ∧
      verified_leaf_scope.parameters n t.u.levels = ok leaf ∧
      scope_backend.Storage.node t.scope n leaf uh = ok (some i, t'.scope) := by
  unfold term.Terms.import_node_with_hints at h
  obtain ⟨⟨o, s⟩, hc, h⟩ := bind_eq_ok h
  obtain ⟨i', hi', h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  cases o with
  | none => simp [core.option.Option.expect] at hi'
  | some j =>
    simp only [core.option.Option.expect] at hi'
    cases Result.ok_injective hi'
    unfold scope_backend.Storage.import at hc
    obtain ⟨len, hlen, hc⟩ := bind_eq_ok hc
    obtain ⟨b, hb, hc⟩ := bind_eq_ok hc
    split at hc
    · rename_i hbt
      obtain ⟨leaf, hleaf, hc⟩ := bind_eq_ok hc
      have hin := levels_before_true (hbt ▸ hb)
      rw [arena_len_of_bounded hw.bounded hlen] at hin
      refine ⟨rfl, leaf, ?_⟩
      split at hc
      · split at hc <;> exact ⟨_, hin, hleaf, hc⟩
      · exact ⟨_, hin, hleaf, hc⟩
    · cases Result.ok_injective hc



end Layered.Terms
