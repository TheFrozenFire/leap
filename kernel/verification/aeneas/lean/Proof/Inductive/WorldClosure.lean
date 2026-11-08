import Proof.Inductive.TermsExtension

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

private theorem arena_get_complete {a : verified_arena.Arena α} {i : Usize} {x}
    (h : (arenaData a)[i.val]? = some x) : verified_arena.Arena.get a i = ok x := by
  unfold verified_arena.Arena.get
  simp only [lift, bind_ok]
  split
  · rename_i bound
    have lt : i.val < (alloc.sync.Arc.deref a.base).val.length := by scalar_tac
    have hx : (alloc.sync.Arc.deref a.base).val[i.val]? = some x := by
      simpa [arenaData, List.getElem?_append_left lt] using h
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, hx]
  · rename_i bound
    have le : (alloc.vec.Vec.len (alloc.sync.Arc.deref a.base)).val ≤ i.val := by scalar_tac
    have hs := UScalar.sub_spec le
    cases sub : i - alloc.vec.Vec.len (alloc.sync.Arc.deref a.base) using Result.cases with
    | vis effect continuation => simp only [sub, WP.spec_vis] at hs
    | div => simp only [sub, WP.spec_div] at hs
    | ret j =>
      simp only [sub, WP.spec_ok] at hs
      simp only [bind_ok]
      have eq : j.val = i.val - (alloc.sync.Arc.deref a.base).val.length := hs.1
      have hx : a.tail.val[j.val]? = some x := by
        simpa [arenaData, List.getElem?_append_right (by simpa using le), eq] using h
      simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, hx]

/-- Every occupied engine term identity is present in its world, including nodes beyond the frozen view. -/
theorem stored_node_in_world {W names en id node}
    (matching : StructuralWorldMatches W names en)
    (stored : (arenaData en.t.scope.nodes)[id.val]? = some node) : (W.node id).isSome := by
  let view : nbe.View := ⟨en.t, en.s, en.nodes, en.meta, en.env, en.locals.deref, en.known⟩
  have available : ∃ n, nbe.View.node view id = ok n := by
    unfold nbe.View.node
    simp only [lift, bind_ok, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, U32.cast_Usize_val_eq]
    cases hn : en.nodes.val[id.val]? with
    | none =>
      simp only [view, bind_ok, term.Terms.Insts.CoreOpsDerefDerefStorage.deref]
      exact ⟨node, arena_get_complete (i := UScalar.cast .Usize id) (by simpa [U32.cast_Usize_val_eq] using stored)⟩
    | some n =>
      exact ⟨n, by simp⟩
  obtain ⟨n, hn⟩ := available
  rw [matching.terms view id n rfl hn]
  rfl

/-- The immediate expression children of a readable stored node are occupied. -/
private theorem readable_children {t environment locals id node expr}
    (stored : (arenaData t.scope.nodes)[id.val]? = some node)
    (read : ExprReads t environment locals id expr) :
    ∀ child ∈ nodeChildren node, (arenaData t.scope.nodes)[child.val]?.isSome := by
  obtain ⟨actual, entry, shape⟩ := Terms.exprReads_node read
  cases Option.some.inj (entry.symm.trans stored)
  cases shape <;> simp only [nodeChildren, List.mem_cons, List.not_mem_nil]
  all_goals intros child member
  all_goals repeat' first
    | (rcases member with rfl | member)
    | (obtain ⟨_, h, _⟩ := Terms.exprReads_node ‹ExprReads _ _ _ child _›; rw [h]; rfl)

/-- Appended terms preserve closure of the mathematical world. Every new node has readable children, and the evaluator's final world contains each occupied term identity. -/
theorem _root_.Kernel.Proof.Nbe.TermsWorldExtends.closed {W W' names locals} {before after : nbe.Engine}
    (extension : TermsWorldExtends W W' before.t after.t before.env)
    (closed : W.Closed)
    (wellFormed : Terms.TermsWF after.t after.env locals)
    (matching : StructuralWorldMatches W' names after) : W'.Closed := by
  intro id node entry child member
  rcases extension.newNodes id node entry with old | fresh
  · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (closed id node old child member)
    rw [extension.node child n hn]
    rfl
  · obtain ⟨expr, read⟩ := wellFormed.reads id node fresh.2
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (readable_children fresh.2 read child member)
    exact stored_node_in_world matching hn

/-- The world of an engine satisfying the invariant is closed: the children of its nodes are its nodes. -/
theorem inv_closed {W G Δ names en} (inv : Inv W G Δ names en) : W.Closed := by
  intro id node entry child member
  obtain ⟨locals, wf, _, _, sub, _⟩ := inv.termStore
  have stored := sub id node entry
  obtain ⟨expr, read⟩ := wf.reads id node stored
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (readable_children stored read child member)
  exact stored_node_in_world inv.world hn

end Kernel.Proof.Inductive
