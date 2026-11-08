import Proof.Inductive.CheckerCreation
import Proof.Terms.StoreInvariant

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- Global term-store well-formedness assigns a type to every free-variable node in the arena, including nodes unreachable from the current checking roots. -/
theorem stored_free_assigned {terms : term.Terms} {environment : env.Environment}
    {locals : U32 → Option ConLeche.Expr} {handle var : U32}
    (wf : Terms.TermsWF terms environment locals)
    (stored : (arenaData terms.scope.nodes)[handle.val]? = some (.Free var)) :
    ∃ type, locals var = some type := by
  obtain ⟨expr, reading⟩ := wf.reads handle _ stored
  obtain ⟨node, entry, shape⟩ := Terms.exprReads_node reading
  have equal := Option.some.inj (entry.symm.trans stored)
  subst node
  cases shape with
  | free assignment => exact ⟨_, assignment⟩

/-- An arena with an unassigned free-variable node cannot satisfy the global term-store invariant, even when every current checking root is closed. -/
theorem stored_free_precludes_termsWF {terms : term.Terms} {environment : env.Environment}
    {locals : U32 → Option ConLeche.Expr} {handle var : U32}
    (stored : (arenaData terms.scope.nodes)[handle.val]? = some (.Free var))
    (absent : locals var = none) : ¬ Terms.TermsWF terms environment locals := by
  intro wf
  obtain ⟨type, assigned⟩ := stored_free_assigned wf stored
  rw [absent] at assigned
  contradiction

/-- Readable arena growth retains free-variable nodes after their binders have been closed. It cannot establish global well-formedness under the empty assignment. -/
theorem retained_free_precludes_closed_termsWF {before after : term.Terms}
    {environment environment' : env.Environment} {handle var : U32}
    (stored : (arenaData before.scope.nodes)[handle.val]? = some (.Free var))
    (growth : ReadingExtends before after environment environment') :
    ¬ Terms.TermsWF after environment' noLocals :=
  stored_free_precludes_termsWF (growth.nodes _ _ stored) rfl

/-- Creating a fresh checker retains the whole term arena and clears its local telescope. Any retained free-variable node prevents global well-formedness under that telescope's local assignment. -/
theorem checker_new_local_reset_obstruction {terms environment store params checker} {handle var : U32}
    (created : check.Checker.new terms environment store params = ok checker)
    (stored : (arenaData terms.scope.nodes)[handle.val]? = some (.Free var)) :
    checker.en.locals.val = [] ∧
    ¬ Terms.StoreInvariant checker.en.t checker.en.env (localTypes []) := by
  obtain ⟨termFrame, envFrame, _, empty, _, _⟩ := checker_new_shape created
  refine ⟨empty, ?_⟩
  intro invariant
  have wf := invariant.terms
  rw [termFrame, envFrame] at wf
  exact stored_free_precludes_termsWF stored (by simp [localTypes]) wf

end Kernel.Proof.Inductive
