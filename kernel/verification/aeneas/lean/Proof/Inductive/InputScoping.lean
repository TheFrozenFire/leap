import Proof.Inductive.Needs

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

open Nbe

private theorem freeIn_of_extension {W W' : World} (world : WorldExtends W W')
    (closed : W.Closed) {e i} (free : FreeIn W' e i) :
    (W.node e).isSome → FreeIn W e i := by
  induction free with
  | here node =>
    intro present
    obtain ⟨stored, entry⟩ := Option.isSome_iff_exists.mp present
    have equal := Option.some.inj ((world.node _ _ entry).symm.trans node)
    exact .here (equal ▸ entry)
  | sub node child free ih =>
    intro present
    obtain ⟨stored, entry⟩ := Option.isSome_iff_exists.mp present
    have equal := Option.some.inj ((world.node _ _ entry).symm.trans node)
    subst stored
    exact .sub entry child (ih (closed _ _ entry _ child))

/-- Existing scoped inputs retain their bound when a closed world extends and the evaluator frame grows without changing term-level locals. -/
theorem Needs.TermScoping.transport {W W' Δ Δ' e}
    (input : Needs.TermScoping W Δ e) (world : WorldExtends W W')
    (closed : W.Closed) (frame : FrameGrows Δ Δ') : Needs.TermScoping W' Δ' e := by
  constructor
  · obtain ⟨node, entry⟩ := Option.isSome_iff_exists.mp input.present
    rw [world.node _ _ entry]
    rfl
  · rw [frame.termLocals]
    intro i free
    exact input.bound i (freeIn_of_extension world closed free input.present)

/-- Arena readings establish the evaluator's term-scoping premise when the world agrees with stored nodes and the explicit local assignment is bounded by the frame. -/
theorem Needs.TermScoping.of_read {W Δ terms environment locals handle expr}
    (nodes : ∀ id node, (arenaData terms.scope.nodes)[id.val]? = some node → W.node id = some node)
    (bounded : ∀ i ty, locals i = some ty → i.val < Δ.termLocals.length)
    (read : ExprReads terms environment locals handle expr) : Needs.TermScoping W Δ handle := by
  constructor
  · obtain ⟨node, entry, _⟩ := Terms.exprReads_node read
    rw [nodes _ _ entry]
    rfl
  · induction read
    all_goals apply TermScoped.node (nodes _ _ (by assumption))
    all_goals first
      | (intro i equal; cases equal; exact bounded _ _ (by assumption))
      | simp_all [nodeChildren]

/-- A term read in the checker's own local telescope satisfies the evaluator input bound whenever stored nodes agree with the world. -/
theorem checker_input_scoping {W names Δ engine context handle expr}
    (frame : FrameMatches W names Δ engine)
    (nodes : ∀ id node, (arenaData engine.t.scope.nodes)[id.val]? = some node → W.node id = some node)
    (telescope : LocalContextReads engine.t engine.env engine.locals.val context)
    (read : ExprReads engine.t engine.env (localTypes context) handle expr) :
    Needs.TermScoping W Δ handle := by
  apply Needs.TermScoping.of_read nodes _ read
  intro i ty typed
  obtain ⟨decl, entry, _⟩ := Option.map_eq_some_iff.mp typed
  have bound := (List.getElem?_eq_some_iff.mp entry).1
  simpa only [frame.termLocals, telescope.1] using bound

end Kernel.Proof.Inductive
