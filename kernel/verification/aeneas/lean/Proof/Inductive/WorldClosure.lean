import Proof.Inductive.TermsExtension

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

private theorem arena_get_complete {α : Type} {a : verified_arena.Arena α} {i : Usize} {x}
    (storage : ArenaWF a) (h : (arenaData a)[i.val]? = some x) : verified_arena.Arena.get a i = ok x := by
  unfold verified_arena.Arena.get
  simp only [lift, bind_ok]
  rw [Levels.base_get_with_tail storage.base _ _
    (by simpa [arenaData, alloc.vec.Vec.deref, Slice.from_val] using storage.bounded)]
  have stored : (baseData (alloc.sync.Arc.deref a.base) ++ a.tail.val)[i.val]? = some x := h
  simp only [alloc.vec.Vec.deref, Slice.from_val, stored, bind_ok,
    core.option.Option.expect, Result.ofOption]

/-- Every occupied engine term identity is present in its world, including nodes beyond the frozen view. -/
theorem stored_node_in_world {W names en id node}
    (matching : StructuralWorldMatches W names en)
    (storage : ArenaWF en.t.scope.nodes)
    (stored : (arenaData en.t.scope.nodes)[id.val]? = some node) : (W.node id).isSome := by
  let view : nbe.View := ⟨en.t, en.s, en.nodes, en.meta, en.env, en.locals.deref, en.known⟩
  have available : ∃ n, nbe.View.node view id = ok n := by
    unfold nbe.View.node
    simp only [lift, bind_ok, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, U32.cast_Usize_val_eq]
    cases hn : en.nodes.val[id.val]? with
    | none =>
      simp only [view, bind_ok, term.Terms.Insts.CoreOpsDerefDerefStorage.deref]
      exact ⟨node, arena_get_complete (i := UScalar.cast .Usize id) storage (by simpa [U32.cast_Usize_val_eq] using stored)⟩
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
    exact stored_node_in_world matching wellFormed.nodes hn

/-- The world of an engine satisfying the invariant is closed: the children of its nodes are its nodes. -/
theorem inv_closed {W G Δ names en} (inv : Inv W G Δ names en) : W.Closed := by
  intro id node entry child member
  obtain ⟨locals, wf, _, _, sub, _⟩ := inv.termStore
  have stored := sub id node entry
  obtain ⟨expr, read⟩ := wf.reads id node stored
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (readable_children stored read child member)
  exact stored_node_in_world inv.world wf.nodes hn

end Kernel.Proof.Inductive
